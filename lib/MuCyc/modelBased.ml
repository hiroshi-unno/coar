(* The model-based generalisations MuCyc's property-directed procedures share:
   projection, term selection and implicants, each taken at a model of the
   formula it generalises.

   - [Project]: model-based projection (Komuravelli, Gurfinkel and Chaki,
     "SMT-Based Model Checking for Recursive Programs", CAV 2014), through
     [Interpolation.MbpProject] with the choices MuCyc's configuration makes.
   - [Select]: model-based term selection (Farzan and Kincaid, "Linear
     Arithmetic Satisfiability via Strategy Improvement", IJCAI 2016), through
     [StratSynth.Old.select_terms].
   - [Implicant]: the literals of a formula true at a model whose conjunction
     implies it (the implicant Spacer takes of a rule's body before projecting
     it; Z3's [compute_implicant_literals]).

   Every function here asks the solver only what the code it was moved from
   asked, in the same order; a caller-specific fallback (another projection,
   finite candidate terms, a fresh variable) stays with the caller, because
   the fallbacks have different contracts.

   Where a function must evaluate a formula at a model, the caller passes its
   own [holds]: a model [m] and a formula [phi] whose free variables [m]
   values, and [true] only when [phi] holds at [m].  An exception [holds]
   raises (an undecided question) propagates unchanged. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

module type IMPLICANT = sig
  (* [of_env ?lift_ite ?absent ~lets env phi]: [Interpolation.SpacerBlocking.implicant].
     Pre: [phi] is in negation normal form and true at [env].  Post: literals
     of [phi], each true at [env] (extended with [lets]), whose conjunction
     implies [phi]; the value of every [let] variable a literal names is added
     to [lets].  Raises on a quantifier. *)
  val of_env :
    ?lift_ite:bool ->
    ?absent:Ident.tvar Set.Poly.t ->
    lets:(Ident.tvar, Value.t) Map.Poly.t ref ->
    (Ident.tvar, Value.t) Map.Poly.t ->
    Formula.t ->
    Formula.t list

  (* [at ~holds model phi]: every conjunct's and one true disjunct's literals
     of the negation-normal-form [phi], the left disjunct when [holds] says it
     holds at [model], else the right one.  Pre: [phi] holds at [model], which
     values its free variables.  Post: each literal is true at [model] and
     their conjunction implies [phi].  The only questions asked are [holds]'s,
     one per disjunction met, left to right. *)
  val at :
    holds:(TermSubst.t -> Formula.t -> bool) ->
    TermSubst.t ->
    Formula.t ->
    Formula.t list
end

module Implicant : IMPLICANT = struct
  let of_env = Interpolation.SpacerBlocking.implicant

  let rec at ~holds model phi =
    match phi with
    | Formula.BinaryOp (Formula.And, a, b, _) ->
        at ~holds model a @ at ~holds model b
    | Formula.BinaryOp (Formula.Or, a, b, _) ->
        if holds model a then at ~holds model a else at ~holds model b
    | _ -> [ phi ]
end

module type PROJECT = sig
  (* [get_mbp ~config ~print model elim phi]: model-based projection of
     [phi] at [model] eliminating [elim], with the configuration's choices
     for conditionals, [let]-bound definitions and bit-vectors.  Pre: [model]
     satisfies [phi].  Post: a quantifier-free formula over the free
     variables of [phi] outside [elim] that implies [exists elim. phi] and is
     meant to hold at [model] (the projection does not check it; [project]
     does).  [phi] itself when [elim] is empty.  Raises where the projection
     has no case. *)
  val get_mbp :
    config:Config.t ->
    print:(string lazy_t -> unit) ->
    TermSubst.t ->
    sort_env_set ->
    Formula.t ->
    Formula.t

  (* [mbp_input ?absent ~config ~print ~eliminated model senv phi]: what the
     frame search projects at [model]; see the comment at the definition.
     Post: [(model', senv', phi')] with [model'] extending [model], [senv']
     extending [senv], [phi'] true at [model'] and implying [phi]. *)
  val mbp_input :
    ?absent:Ident.tvar Set.Poly.t ->
    config:Config.t ->
    print:(string lazy_t -> unit) ->
    eliminated:(Ident.tvar -> bool) ->
    TermSubst.t ->
    sort_env_set ->
    Formula.t ->
    TermSubst.t * sort_env_set * Formula.t

  (* [project ~config ~print ~holds model ~elim phi]: [get_mbp]'s result [g]
     when [holds model g].  Post: [Some g] with [g] true at [model], [g]
     implying [exists elim. phi], no variable of [elim] free in [g].  [None]
     when the projection raised (other than asynchronously) or its result
     does not hold at [model]; the fallback is the caller's.  Asks the
     projection's questions, then [holds]'s. *)
  val project :
    config:Config.t ->
    print:(string lazy_t -> unit) ->
    holds:(TermSubst.t -> Formula.t -> bool) ->
    TermSubst.t ->
    elim:sort_env_list ->
    Formula.t ->
    Formula.t option
end

module Project : PROJECT = struct
  let implicant = Implicant.of_env
  let bit2bool = Interpolation.SpacerBlocking.bit2bool

  let get_mbp ~config ~print model senv phi =
    Common.PhaseTime.with_phase "mbp" @@ fun () ->
    Interpolation.MbpProject.get_mbp_with
      ~conditionals:config.Config.projection_conditionals
      ~lets:config.Config.projection_lets
      ~bv_reuse_unchanged_prepass:config.Config.bv_reuse_unchanged_prepass
      ~bv_normalize_once:config.Config.bv_normalize_once
      ~bv_joint_alias_in_projection:config.Config.bv_joint_alias_in_projection
      ~check_validity:config.Config.check_validity ~print model senv phi

  (* What the [MBP] counterexample strategy projects at [model] (over [senv]):
     [phi] itself, or with [mbp_implicant] an implicant of [phi] at [model]
     ([implicant] after [bit2bool], every conjunct and one true disjunct, the
     way Spacer takes the implicant of a rule's body before projecting it).  An
     implicant implies [phi] and is true at [model], so a projection of it
     (true at the model, implying its existential closure over the eliminated
     variables) is a projection of [phi] too.  The [let] variables the
     implicant names come back in the returned model and environment, to be
     eliminated with the rest: each comes with its defining equality, so
     closing over it changes nothing.  With [mbp_implicant_lift_ite] the
     implicant also lifts conditional terms by the model (see [implicant]),
     still an implicant; with [mbp_implicant_partial] it prefers the
     disjuncts forced by the variables outside [absent] (those to which the
     solver's model gives no value; [model] fills them with defaults).  When
     no implicant can be taken (a quantifier, a variable the model leaves
     out) [phi] is returned whole. *)
  let mbp_input ?(absent = Set.Poly.empty) ~config ~print ~eliminated model senv
      phi =
    if not config.Config.mbp_implicant then (model, senv, phi)
    else
      (* With COAR_MUCYC_PHASE_TIME set, a census of where the implicant and its
         two sub-switches act: [imp-call] counts the bodies reaching it,
         [imp-fallback] those projected whole because no implicant was found,
         [imp-opened] those whose literals the one-bit opening changes,
         [imp-sliced] those losing a definition to [slice_defs], and
         [imp-folded] those in which [fold_lets] finds a [let] variable fixed to
         a numeral.  Observation only. *)
      try
        Common.PhaseTime.event "imp-call";
        let lets = ref Map.Poly.empty in
        let env = Map.Poly.map model ~f:Evaluator.eval_term in
        let dtenv = get_dtenv () in
        let absent =
          if config.Config.mbp_implicant_partial then absent else Set.Poly.empty
        in
        let lift_late =
          config.Config.mbp_implicant_lift_ite
          && config.Config.mbp_implicant_lift_after_slice
          && config.Config.mbp_implicant_slice_defs
        in
        let lift_ite = config.Config.mbp_implicant_lift_ite && not lift_late in
        let one_bit t =
          (not (T_bv.is_bvnum t))
          &&
          match Term.sort_of t with
          | T_bv.SBV size -> T_bv.bits_of size = 1
          | _ -> false
        in
        let opened t1 t2 ~equal =
          let env = Map.force_merge env !lets in
          match Term.of_value dtenv @@ Evaluator.eval_term ~env t1 with
          | Term.FunApp (T_bv.BVNum (_, k), [], _) ->
              let num k = T_bv.mk_bvnum ~size:(Some 1) k in
              Some
                ( env,
                  Formula.nnf_of @@ bit2bool
                  @@ Formula.mk_and
                       (Formula.eq t1 (num k))
                       (Formula.eq t2 (num (if equal then k else Z.(one - k))))
                )
          | _ -> None
        in
        (* a one-bit equality [t1 = t2] of two non-numerals, true at the model
           with [t1] at [k], is replaced by the implicant of [t1 = k /\ t2 = k]
           after [bit2bool] (a disequality likewise, by [t2 = 1-k]): stronger,
           true at the model, and it opens a circuit defining a variable, which
           [bit2bool] alone leaves inside its equality *)
        let rec open_defs lits =
          List.concat_map lits ~f:(fun l ->
              let split t1 t2 ~equal =
                if one_bit t1 && one_bit t2 then
                  match opened t1 t2 ~equal with
                  | Some (env, phi) ->
                      open_defs @@ implicant ~lift_ite ~absent ~lets env phi
                  | None -> [ l ]
                else [ l ]
              in
              match l with
              | Formula.Atom
                  (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _) ->
                  split t1 t2 ~equal:true
              | Formula.Atom
                  (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _)
              | Formula.UnaryOp
                  ( Formula.Not,
                    Formula.Atom
                      (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _),
                    _ ) ->
                  split t1 t2 ~equal:false
              | _ -> [ l ])
        in
        let lits =
          implicant ~lift_ite ~absent ~lets env
          @@ Formula.nnf_of @@ bit2bool phi
        in
        (* with [mbp_implicant_slice_defs]: drop each unused definition
           [y = t] of an eliminated variable (see the field's comment); a
           [let] variable is always eliminated.  Dropping one may leave the
           variables of [t] unused in turn, so a variable whose count of
           mentioning literals falls to one is looked at again *)
        let slice ~what lits =
          if not config.Config.mbp_implicant_slice_defs then lits
          else
            let lits = Array.of_list lits in
            let alive = Array.map lits ~f:(fun _ -> true) in
            let fvs = Array.map lits ~f:Formula.tvs_of in
            let occ = Hashtbl.Poly.create () in
            Array.iteri fvs ~f:(fun i xs ->
                Set.iter xs ~f:(fun x -> Hashtbl.add_multi occ ~key:x ~data:i));
            let count = Hashtbl.Poly.create () in
            Hashtbl.iteri occ ~f:(fun ~key ~data ->
                Hashtbl.set count ~key ~data:(List.length data));
            let elim x = Map.Poly.mem !lets x || eliminated x in
            let once x =
              match Hashtbl.find count x with Some 1 -> true | _ -> false
            in
            let definition i =
              match lits.(i) with
              | Formula.Atom
                  ( Atom.App
                      ( Predicate.Psym T_bool.Eq,
                        [ (Term.Var (y, _, _) as v); t ],
                        _ ),
                    _ ) -> (
                  let def y t =
                    elim y && once y && not (Set.mem (Term.tvs_of t) y)
                  in
                  def y t
                  || match t with Term.Var (z, _, _) -> def z v | _ -> false)
              | Formula.Atom
                  ( Atom.App
                      (Predicate.Psym T_bool.Eq, [ t; Term.Var (y, _, _) ], _),
                    _ ) ->
                  elim y && once y && not (Set.mem (Term.tvs_of t) y)
              | _ -> false
            in
            let rec visit = function
              | [] -> ()
              | x :: rest ->
                  let todo =
                    match Hashtbl.find occ x with
                    | None -> []
                    | Some is -> (
                        match List.filter is ~f:(fun i -> alive.(i)) with
                        | [ i ] when definition i ->
                            alive.(i) <- false;
                            Set.to_list fvs.(i)
                            |> List.filter ~f:(fun z ->
                                Hashtbl.change count z
                                  ~f:(Option.map ~f:(fun n -> n - 1));
                                once z)
                        | _ -> [])
                  in
                  visit (todo @ rest)
            in
            visit
            @@ Hashtbl.fold count ~init:[] ~f:(fun ~key ~data acc ->
                if data = 1 then key :: acc else acc);
            let kept =
              List.filteri (Array.to_list lits) ~f:(fun i _ -> alive.(i))
            in
            print
            @@ lazy
                 (sprintf "      sliced %d of %d %s literals"
                    (Array.length lits - List.length kept)
                    (Array.length lits) what);
            if List.length kept < Array.length lits then
              Common.PhaseTime.event "imp-sliced";
            kept
        in
        let lits = slice ~what:"implicant" lits in
        let lits =
          let opened = open_defs lits in
          (* [open_defs] returns a literal it does not split as the same
             physical value, so a physical comparison tells whether any was
             split.  Comparing the printed lists instead costs seconds on large
             bodies, and only in the runs that measure where time goes *)
          if !Common.PhaseTime.on && not (List.equal phys_equal opened lits)
          then Common.PhaseTime.event "imp-opened";
          opened
        in
        (* with [mbp_implicant_lift_after_slice]: the conditional terms of the
           literals the slice kept, with their one-bit definitions opened, are
           lifted now; each literal is true at the model, so its lifted
           literals are an implicant of it.  Lifting a one-bit circuit before
           it is opened would lift the conditional terms of every operand of
           its [or1], not only of the operand the opening takes.  Lifting drops
           the untaken branches, whose variables may then be read by nothing,
           hence the second slice *)
        let lits =
          if not lift_late then lits
          else
            let env = Map.force_merge env !lets in
            slice ~what:"lifted"
            @@ List.concat_map lits
                 ~f:(implicant ~lift_ite:true ~absent ~lets env)
        in
        (* with [mbp_implicant_fold_lets]: a [let] variable that a literal
           fixes to a bit-vector numeral ([x = k], typically left by opening a
           one-bit definition [x = ite (c, 1, 0)] above) is replaced by [k] in
           every other literal, which is then simplified and dropped when it
           becomes [true].  [x = k /\ A[x]] is [x = k /\ A[k]], so the
           conjunction is unchanged.  The [let] variables are removed by the
           projection, and every compound subterm over one of them becomes a
           definition the projection has to remove, each by its own
           substitution and pass over all literals: a [let] variable repeated
           by [concat] into a mask of width [w] makes [w] of them *)
        let lits =
          if not config.Config.mbp_implicant_fold_lets then lits
          else
            let fixed x t =
              if Map.Poly.mem !lets x && T_bv.is_bvnum t then Some (x, t)
              else None
            in
            let fixing = function
              | Formula.Atom
                  ( Atom.App
                      (Predicate.Psym T_bool.Eq, [ Term.Var (x, _, _); t ], _),
                    _ ) ->
                  fixed x t
              | Formula.Atom
                  ( Atom.App
                      (Predicate.Psym T_bool.Eq, [ t; Term.Var (x, _, _) ], _),
                    _ ) ->
                  fixed x t
              | _ -> None
            in
            let sub =
              Map.Poly.of_alist_reduce (List.filter_map lits ~f:fixing)
                ~f:(fun t _ -> t)
            in
            if Map.Poly.is_empty sub then lits
            else (
              Common.PhaseTime.event "imp-folded";
              List.filter_map lits ~f:(fun l ->
                  if Option.is_some (fixing l) then Some l
                  else
                    let l' = Evaluator.simplify @@ Formula.subst sub l in
                    if Formula.is_true l' then None else Some l'))
        in
        let imp = Formula.and_of lits in
        ( Map.force_merge model @@ Map.Poly.map !lets ~f:(Term.of_value dtenv),
          Set.union senv @@ Formula.term_sort_env_of imp,
          imp )
      with e when not (Common.Timer.is_async e) ->
        Common.PhaseTime.event "imp-fallback";
        print
        @@ lazy (sprintf "      no implicant to project (%s)" (Exn.to_string e));
        (model, senv, phi)

  let project ~config ~print ~holds model ~elim phi =
    match get_mbp ~config ~print model (Set.Poly.of_list elim) phi with
    | g when holds model g -> Some g
    | _ -> None
    | exception e when not (Common.Timer.is_async e) -> None
end

module type SELECT = sig
  (* [share ()]: a store for the parts of [select]'s reading of a formula
     that do not depend on the model, for a caller that selects in one
     formula at several models.  Pre: every [select ~share] given one store
     is given the same [phi] (physically) and the same [vars].  The results
     are those of [select] without it. *)
  type share

  val share : unit -> share

  (* [select ~print ~holds model ~vars phi]: terms for [vars] over the other
     free variables of the quantifier-free [phi] by model-based term
     selection on the literals of [phi] that [model] (given the sort's
     default value at each of [vars] it leaves out) makes true.  Pre: [model]
     satisfies [phi] and values its free variables other than [vars]; a
     variable of [vars] [model] leaves out does not occur in [phi].  Post:
     [Some t] with [dom t = vars], every term over [fv(phi) \ vars] (and the
     selection's own fresh variables, which none of the returned terms
     mentions: they are restricted to [vars]), and [holds model' phi[t]] for
     [model'] the completed model; [Some] of the empty substitution when
     [vars] is empty, with no question asked.  The selection has finite image
     over [phi]'s atoms.  [None]: declined, by shape (an integer divisor
     above 64, decided before any call), by the selection, or because its
     result does not hold; the fallback is the caller's. *)
  val select :
    ?share:share ->
    print:(string lazy_t -> unit) ->
    holds:(TermSubst.t -> Formula.t -> bool) ->
    TermSubst.t ->
    vars:sort_env_list ->
    Formula.t ->
    TermSubst.t option

  (* [with_defaults model vars]: [model] with the sort's default value at
     every variable of [vars] it leaves out. *)
  val with_defaults : TermSubst.t -> sort_env_list -> TermSubst.t
end

module Select : SELECT = struct
  (* [large]: [large_divisor phi]; [pure]: the formula whose atoms are read,
     [nnf_of] of the purified [nnf_of phi], kept only when the purification
     found no quotient (so it drew no fresh name and read nothing of the
     model) *)
  type share = { mutable large : bool option; mutable pure : Formula.t option }

  let share () = { large = None; pure = None }

  let restrict_to sub vars =
    Map.Poly.filter_keys sub ~f:(fun x ->
        List.Assoc.mem vars ~equal:Ident.tvar_equal x)

  let with_defaults model vars =
    List.fold vars ~init:model ~f:(fun m (x, s) ->
        if Map.Poly.mem m x then m
        else Map.Poly.set m ~key:x ~data:(Term.mk_dummy s))

  (* [purify_quotients model phi]: [phi] with every integer quotient [t div k]
     (Euclidean or flooring, [k] a positive numeral) replaced by a fresh
     variable [q], the conjunction of the defining bounds [k q <= t <= k q + k - 1],
     the fresh variables, and [model] extended with their values.  [phi] holds
     exactly when the result and the bounds do with the [q] read existentially,
     since the bounds determine [q].  For the term selection, whose reader has no
     case for a quotient.  Pre: [phi] is quantifier-free and [model] values its
     free variables. *)
  let purify_quotients model phi =
    let defs = (* global-ok: local to one call *) ref [] in
    let phi =
      Formula.map_term phi ~f:(function
        | Term.FunApp
            ( T_int.Div (Value.Euclidean | Value.Flooring),
              [ t; Term.FunApp (T_int.Int k, [], _) ],
              _ )
          when Z.(gt k zero) ->
            let q = Ident.mk_fresh_tvar () in
            defs := (q, t, k) :: !defs;
            Term.mk_var q T_int.SInt
        | t -> t)
    in
    let defs = List.rev !defs in
    let model =
      List.fold defs ~init:model ~f:(fun m (q, t, k) ->
          Map.Poly.set m ~key:q
            ~data:
              (Evaluator.simplify_term
                 (T_int.mk_div Value.Euclidean (Term.subst m t) (T_int.mk_int k))))
    in
    let bounds =
      List.concat_map defs ~f:(fun (q, t, k) ->
          let kq = T_int.mk_mul (T_int.mk_int k) (Term.mk_var q T_int.SInt) in
          [
            Formula.leq kq t;
            Formula.leq t (T_int.mk_add kq (T_int.mk_int Z.(k - one)));
          ])
    in
    ( Formula.and_of (phi :: bounds),
      List.map defs ~f:(fun (q, _, _) -> (q, T_int.SInt)),
      model )

  (* the selection splits on the residues of a divisor, and with a divisor
     in the thousands (a C program's [x % 1000], the [2^31] bounds of a
     wrapping check) one call ran past 20 s without returning; such a
     formula is declined, decided by its shape before any call *)
  let large_divisor phi =
    let big t =
      match t with
      | Term.FunApp (T_int.Int k, [], _) -> Z.(gt (abs k) (of_int 64))
      | _ -> false
    in
    (not
       (Set.is_empty
          (Formula.filtered_terms_of phi ~f:(function
            | Term.FunApp ((T_int.Div _ | T_int.Rem _), [ _; k ], _) -> big k
            | _ -> false))))
    || Set.exists
         (Formula.atoms_of phi |> fun (p, n) -> Set.union p n)
         ~f:(function
           | Atom.App (Predicate.Psym (T_int.PDiv | T_int.NotPDiv), k :: _, _)
             ->
               big k
           | _ -> false)

  (* With [share], [large_divisor phi] and, where the purification finds no
     quotient, the formula whose atoms are read are computed at the first
     call and read at the later ones: both are functions of [phi] alone
     ([purify_quotients] draws fresh names and reads the model only for a
     quotient it replaces), so each later call reads the values it would
     compute.  Why: the lose-region generalisation of the U-CHC refinement
     selects in one formula at up to four models, and these two walks over
     the formula were about a quarter of the selection's time on a
     termination input. *)
  let select ?share ~print ~holds model ~vars phi =
    let model = with_defaults model vars in
    if List.is_empty vars then Some Map.Poly.empty
    else
      let large () =
        match share with
        | None -> large_divisor phi
        | Some sh -> (
            match sh.large with
            | Some b -> b
            | None ->
                let b = large_divisor phi in
                sh.large <- Some b;
                b)
      in
      let selected =
        if large () then None
        else
          match
            let pure, qs, model' =
              match Option.bind share ~f:(fun sh -> sh.pure) with
              | Some pure -> (pure, [], model)
              | None ->
                  let phi', qs, model' =
                    purify_quotients model (Formula.nnf_of phi)
                  in
                  let pure = Formula.nnf_of phi' in
                  (match share with
                  | Some sh when List.is_empty qs -> sh.pure <- Some pure
                  | _ -> ());
                  (pure, qs, model')
            in
            ( Set.concat_map ~f:(Mbp.normalize_mbp model')
              @@ Mbp.atoms_of model' pure,
              qs,
              model' )
          with
          | atoms, qs, model' ->
              Option.map
                (StratSynth.Old.select_terms model' (vars @ qs) atoms)
                ~f:(fun sub -> restrict_to sub vars)
          | exception e when not (Common.Timer.is_async e) -> None
      in
      match selected with
      | Some sub
        when List.for_all vars ~f:(fun (x, _) -> Map.Poly.mem sub x)
             && holds model (Formula.subst sub phi) ->
          Some sub
      | None -> None
      | Some sub ->
          print
          @@ lazy
               (sprintf
                  "[select] the terms selected for %s in %s do not hold: %s"
                  (str_of_sort_env_list Term.str_of_sort vars)
                  (Formula.str_of phi) (TermSubst.str_of sub));
          None
end
