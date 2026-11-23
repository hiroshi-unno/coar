(* A LASSO of a termination problem found by a LINEAR (bounded-model-checking)
   encoding of a path of the received problem, for the cases the unfolding
   search of [Violation.search_lasso] cannot reach: that search unfolds every
   application of every body, so the question it asks grows with the number
   of paths of the given depth (exponentially in the depth for a loop body
   with two exits), and a lasso whose stem or round is a hundred steps long
   is out of its reach.

   The question asked here has one copy of the program side's bodies per
   STEP: step [i] holds a configuration [(P_i, a_i)] of a SPINE predicate
   (one from which a least fixpoint can be reached in the application graph,
   and itself no greatest fixpoint), and [P_i]'s body at [a_i] must be false
   when exactly one spine application of it, the one at [(P_{i+1}, a_{i+1})],
   is read as false, any applications of non-spine predicates (return
   summaries: none of them reaches a least fixpoint) are read as false or
   true as the solver chooses, and every other application as true; it must
   also be TRUE with every spine application read true (so the step does not
   end the execution by its own atoms).  The last step's chosen application
   equals the configuration of some earlier step [j] (the back edge), and
   steps [j..k-1] visit a least fixpoint.  The question has size linear in
   the number of steps.  A model is a lasso candidate in which every
   return-summary application read as false is an OBLIGATION: the summary
   must be refuted by a finite tree (the callee returns those values), which
   is found by [Violation.search] on the summary alone; when one cannot be
   found, that application is excluded and the question asked again.

   Nothing found here is trusted: the candidate (the spine, with each step's
   obligations' trees as further children) is handed out only after
   [Violation.replay_lasso] has checked it by ground evaluation on the received
   problem, which accepts it only with exactly one back edge on a chain with
   a least fixpoint and no greatest one (the lasso theorem of the caller). *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld
module V = Violation

exception Unreadable of string

(* the spine predicates: no greatest fixpoint, and a least fixpoint reachable
   (itself included) through applications in bodies *)
let spine (received : MuCLP.Problem.t) =
  let apps (q : MuCLP.Pred.t) = Set.to_list (Formula.pvs_of q.body) in
  let is_nu (q : MuCLP.Pred.t) = Stdlib.( = ) q.kind Predicate.Nu in
  let s = Hash_set.Poly.create () in
  List.iter received.preds ~f:(fun q ->
      if Stdlib.( = ) q.kind Predicate.Mu then Hash_set.add s q.name);
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter received.preds ~f:(fun q ->
        if
          (not (is_nu q))
          && (not (Hash_set.mem s q.name))
          && List.exists (apps q) ~f:(Hash_set.mem s)
        then (
          Hash_set.add s q.name;
          changed := true))
  done;
  s

(* an application occurrence of an encoded body: its predicate, its argument
   terms, and how it was read: [`Spine o] (false iff the step's choice is
   [o]) or [`Summary d] (false iff the Boolean [d]) *)
type occ = {
  opred : Ident.pvar;
  osorts : Sort.t list;
  oargs : Term.t list;
  oread : [ `Spine of int | `Summary of Ident.tvar ];
}

(* [encode received spine ~ch sub phi]: [phi] under [sub] with its universal
   binders renamed apart and each application replaced by the literal that
   reads it ([not (ch = o)] for the [o]th spine occurrence, [not d] for a
   summary one, [true] for one of a predicate that is neither or not
   received); returns the binders (received name, fresh name, sort), the
   occurrences, the formula (applications read as above) and the same
   formula with every spine application read as true *)
let encode (received : MuCLP.Problem.t) spine ~ch sub phi =
  let binders = ref [] in
  let occs = ref [] in
  let next = ref 0 in
  let rec go sub = function
    | Formula.Atom (Atom.App (Predicate.Var (q, sorts), args, _), _) -> (
        let args = List.map args ~f:(Term.subst sub) in
        match V.find_pred received q with
        | None -> (Formula.mk_true (), Formula.mk_true ())
        | Some (qd : MuCLP.Pred.t) ->
            if Hash_set.mem spine q then (
              let o = !next in
              incr next;
              occs := { opred = q; osorts = sorts; oargs = args; oread = `Spine o } :: !occs;
              ( Formula.mk_neg (Formula.eq ch (T_int.from_int o)),
                Formula.mk_true () ))
            else (
              ignore qd;
              (* a predicate that reaches no least fixpoint: a return summary
                 (or a block of one); the solver may read it false, which is an
                 obligation on the candidate *)
              let d = Ident.mk_fresh_tvar () in
              occs := { opred = q; osorts = sorts; oargs = args; oread = `Summary d } :: !occs;
              let lit = Formula.mk_neg (Formula.of_bool_var d) in
              (lit, lit)))
    | Formula.Atom (_, _) as a ->
        let a = Formula.subst sub a in
        if V.has_pvar a then raise (Unreadable "an application inside an atom")
        else (a, a)
    | Formula.UnaryOp (Not, a, _) ->
        let a' = Formula.subst sub a in
        if V.has_pvar a' then raise (Unreadable "an application under a negation")
        else (Formula.mk_neg a', Formula.mk_neg a')
    | Formula.BinaryOp (((And | Or) as op), a, b, info) ->
        let a1, a2 = go sub a and b1, b2 = go sub b in
        (Formula.mk_binop ~info op a1 b1, Formula.mk_binop ~info op a2 b2)
    | Formula.BinaryOp (Imply, a, b, info) ->
        let a' = Formula.subst sub a in
        if V.has_pvar a' then raise (Unreadable "an application in a premise")
        else
          let b1, b2 = go sub b in
          ( Formula.mk_binop ~info Imply a' b1,
            Formula.mk_binop ~info Imply a' b2 )
    | Formula.BinaryOp (((Iff | Xor) as op), a, b, info) ->
        let a' = Formula.subst sub a and b' = Formula.subst sub b in
        if V.has_pvar a' || V.has_pvar b' then
          raise (Unreadable "an application under an equivalence")
        else
          let f = Formula.mk_binop ~info op a' b' in
          (f, f)
    | Formula.Bind (Forall, xs, body, _) ->
        let sub =
          List.fold xs ~init:sub ~f:(fun sub (x, s) ->
              let x' = Ident.mk_fresh_tvar () in
              binders := (x, x', s) :: !binders;
              Map.Poly.set sub ~key:x ~data:(Term.mk_var x' s))
        in
        go sub body
    | Formula.LetFormula (x, _, def, body, _) ->
        go (Map.Poly.set sub ~key:x ~data:(Term.subst sub def)) body
    | _ -> raise (Unreadable "an existential or a recursive definition")
  in
  let phi, phi_true = go sub phi in
  (List.rev !binders, List.rev !occs, phi, phi_true)

(* one step's encoding of one predicate *)
type step_pred = {
  pred : MuCLP.Pred.t;
  args : Term.t list; (* the step's argument variables of [pred] *)
  sbinders : (Ident.tvar * Ident.tvar * Sort.t) list;
  soccs : occ list;
}

let query_timeout_ms = 30_000

(* the depths asked, and the budget of the whole search: the certificate is
   written before the verdict line, so the search must stay well inside the
   time a competition run leaves after the verdict; past the budget no new
   question or obligation is started, so it is exceeded by one Z3 question at
   most *)
(* Doubling is enough: if a lasso has a stem of [s] steps and a round of
   [p], then for every [k >= s + p] the question of depth [k] is satisfiable
   too (unroll the round and close the back edge on the step [p] earlier,
   whose configuration is the same), so a depth between two asked ones is
   never the only one that has a lasso. *)
let depths = [ 1; 2; 4; 8; 16; 32; 64; 128; 256; 512 ]
let budget_s = 60.
let subtree_max_depth = 16
let max_refinements = 12
let max_formula_nodes = 4_000_000

let any_value =
  let rec go = function
    | T_int.SInt -> Some (Value.Int Z.zero)
    | T_bool.SBool -> Some (Value.Bool false)
    | T_bv.SBV (Some n) -> Some (Value.BV (Some n, Z.zero))
    | T_array.SArray (si, se) -> (
        match (go si, go se) with
        | Some i, Some e -> Some (Value.Arr (i, e, Map.Poly.empty))
        | _ -> None)
    | _ -> None
  in
  go

(* [search ?from ~id ~print received]: a replayed lasso, or the reason none
   was found within the depths and the budget.

   With [~from:(p, vals, wrap)] the path starts at the configuration
   [(p, vals)] instead of at the query: step 0 is that configuration, and the
   candidate handed to the replay is [wrap nodes], where [nodes] is the
   path's tree from that configuration on; [wrap] must put a stem in front of
   it that leads from the query to [(p, vals)] (the caller's: a deterministic
   simulation reaches a configuration cheaply where this search, starting at
   the query, needs one copy of every reachable body per step of the stem).
   The replay checks the whole candidate, stem included, so a wrong stem is
   rejected and never trusted.  [p] must be a spine predicate.

   [?budget_s] (default [budget_s], the certificate step's) bounds the
   search's wall time as described at [budget_s]; [Float.infinity] leaves it
   bounded by the depths and [max_formula_nodes] only (a search raced beside
   the solver, which ends with the race).  [?max_depth] asks only the
   depths up to it (all of [depths] when absent). *)
let search ?from ?(budget_s = budget_s) ?max_depth ~id ~print
    (received : MuCLP.Problem.t) =
  let depths =
    match max_depth with
    | None -> depths
    | Some m -> List.filter depths ~f:(fun k -> k <= m)
  in
  let start = Core_unix.gettimeofday () in
  let spine = spine received in
  let bad_start =
    match from with
    | Some (p, _, _) when not (Hash_set.mem spine p) -> Some p
    | _ -> None
  in
  let spine_preds =
    List.filter received.preds ~f:(fun (q : MuCLP.Pred.t) -> Hash_set.mem spine q.name)
  in
  let ids =
    List.mapi spine_preds ~f:(fun i (q : MuCLP.Pred.t) -> (q.name, i))
    |> Map.Poly.of_alist_exn
  in
  let id_of q = Map.Poly.find_exn ids q in
  let fenv = LogicOld.get_fenv () in
  let ask phis =
    let phi = Formula.and_of phis in
    if Z3Smt.Z3interface.may_not_return phi then `Unknown "may not return"
    else
      try
        match
          Z3Smt.Z3interface.check_sat ~id ~timeout:(Some query_timeout_ms) fenv
            [ phi ]
        with
        | `Sat model -> `Sat model
        | `Unsat -> `Unsat
        | `Timeout -> `Unknown "timeout"
        | `Unknown r -> `Unknown r
      with exn_ when not (Common.Timer.is_async exn_) ->
        `Unknown (Exn.to_string exn_)
  in
  (* the step variables: location, choice, and per predicate its arguments *)
  let loc i = Term.mk_var (Ident.Tvar (sprintf "lp_loc_%d" i)) T_int.SInt in
  let ch i = Term.mk_var (Ident.Tvar (sprintf "lp_ch_%d" i)) T_int.SInt in
  let arg_vars i (q : MuCLP.Pred.t) =
    List.mapi q.args ~f:(fun m (_, s) ->
        Term.mk_var
          (Ident.Tvar (sprintf "lp_a_%d_%d_%d" i (id_of q.name) m))
          s)
  in
  let at i q = Formula.eq (loc i) (T_int.from_int (id_of q)) in
  let args_eq ts us = Formula.and_of (List.map2_exn ts us ~f:Formula.eq) in
  (* the query: its binders, occurrences and its reading *)
  let qch = Term.mk_var (Ident.Tvar "lp_qch") T_int.SInt in
  let qbinders, qoccs, qphi, qphi_true =
    match from with
    | Some _ -> ([], [], Formula.mk_false (), Formula.mk_true ())
    | None -> encode received spine ~ch:qch Map.Poly.empty received.query
  in
  let qspine =
    List.filter_map qoccs ~f:(fun o ->
        match o.oread with `Spine n -> Some (n, o) | `Summary _ -> None)
  in
  (* the predicates a step can be at: forward reachability from the query *)
  let succs =
    List.map spine_preds ~f:(fun (q : MuCLP.Pred.t) ->
        ( q.name,
          List.filter (Set.to_list (Formula.pvs_of q.body)) ~f:(Hash_set.mem spine) ))
    |> Map.Poly.of_alist_exn
  in
  (* the predicates reachable at step [i], memoised (the sets grow) *)
  let reach = Hashtbl.Poly.create () in
  let rec reach_list i =
    match Hashtbl.Poly.find reach i with
    | Some r -> r
    | None ->
        let r =
          if i = 0 then
            match from with
            | Some (p, _, _) -> [ p ]
            | None ->
                List.dedup_and_sort ~compare:Ident.pvar_compare
                  (List.map qspine ~f:(fun (_, o) -> o.opred))
          else
            let prev = reach_list (i - 1) in
            List.dedup_and_sort ~compare:Ident.pvar_compare
              (prev @ List.concat_map prev ~f:(Map.Poly.find_exn succs))
        in
        Hashtbl.Poly.set reach ~key:i ~data:r;
        r
  in
  let reachable i q = List.mem (reach_list i) q ~equal:Ident.pvar_equal in
  (* step [i]'s encoding, cached: every predicate reachable at step [i] *)
  let cache = Hashtbl.Poly.create () in
  let step i =
    match Hashtbl.Poly.find cache i with
    | Some s -> s
    | None ->
        let ps = reach_list i in
        let s =
          List.map ps ~f:(fun qn ->
              let q = Option.value_exn (V.find_pred received qn) in
              let args = arg_vars i q in
              let sub =
                Map.Poly.of_alist_exn
                @@ List.map2_exn q.args args ~f:(fun (x, _) t -> (x, t))
              in
              let binders, occs, phi, phi_true =
                encode received spine ~ch:(ch i) sub q.body
              in
              ({ pred = q; args; sbinders = binders; soccs = occs }, phi, phi_true))
        in
        Hashtbl.Poly.set cache ~key:i ~data:s;
        s
  in
  (* the transition of step [i] into the configuration [next q ts] *)
  let transition i ~next =
    let s = step i in
    Formula.and_of
      [
        Formula.or_of (List.map s ~f:(fun (sp, _, _) -> at i sp.pred.name));
        Formula.and_of
        @@ List.map s ~f:(fun (sp, phi, phi_true) ->
            let spines =
              List.filter_map sp.soccs ~f:(fun o ->
                  match o.oread with `Spine n -> Some (n, o) | `Summary _ -> None)
            in
            Formula.mk_imply (at i sp.pred.name)
              (Formula.and_of
                 [
                   Formula.mk_neg phi;
                   phi_true;
                   Formula.or_of
                     (List.map spines ~f:(fun (n, _) ->
                          Formula.eq (ch i) (T_int.from_int n)));
                   Formula.and_of
                     (List.map spines ~f:(fun (n, o) ->
                          Formula.mk_imply
                            (Formula.eq (ch i) (T_int.from_int n))
                            (next o.opred o.oargs)));
                 ]));
      ]
  in
  let next_at j q ts =
    match V.find_pred received q with
    | Some qd when reachable j q ->
        Formula.and_of [ at j q; args_eq (arg_vars j qd) ts ]
    | _ -> Formula.mk_false ()
  in
  (* [mu i]: a least fixpoint is visited at one of the steps [i..k-1]
     (a Boolean of its own per step, defined by a chain of equivalences, so
     the back edge's condition stays linear in the depth) *)
  let mu i = Formula.of_bool_var (Ident.Tvar (sprintf "lp_mu_%d" i)) in
  let is_mu i =
    Formula.or_of
      (List.filter_map (reach_list i) ~f:(fun p ->
           match V.find_pred received p with
           | Some pd when Stdlib.( = ) pd.kind Predicate.Mu -> Some (at i p)
           | _ -> None))
  in
  (* the question of depth [k]: steps 0..k-1 each falsified into the next,
     and the configuration [k] the last one reaches equal to that of some
     step [j] with a least fixpoint among the steps [j..k-1] *)
  let question k =
    let query_part =
      match from with
      | Some (p, vals, _) ->
          next_at 0 p (List.map vals ~f:V.term_of_value)
      | None ->
      Formula.and_of
        [
          Formula.mk_neg qphi;
          qphi_true;
          Formula.or_of
            (List.map qspine ~f:(fun (n, _) -> Formula.eq qch (T_int.from_int n)));
          Formula.and_of
            (List.map qspine ~f:(fun (n, o) ->
                 Formula.mk_imply
                   (Formula.eq qch (T_int.from_int n))
                   (next_at 0 o.opred o.oargs)));
        ]
    in
    let steps = List.init k ~f:(fun i -> transition i ~next:(next_at (i + 1))) in
    let mus =
      Formula.mk_iff (mu (k - 1)) (is_mu (k - 1))
      :: List.init (k - 1) ~f:(fun i ->
          Formula.mk_iff (mu i) (Formula.mk_or (is_mu i) (mu (i + 1))))
    in
    let back =
      Formula.or_of
        (List.init k ~f:(fun j ->
             Formula.and_of
               (mu j :: Formula.eq (loc k) (loc j)
               :: List.filter_map (reach_list j) ~f:(fun p ->
                   match V.find_pred received p with
                   | Some pd when reachable k p ->
                       Some
                         (Formula.mk_imply (at j p)
                            (args_eq (arg_vars k pd) (arg_vars j pd)))
                   | _ -> None))))
    in
    (query_part :: steps) @ mus @ [ back ]
  in
  (* reading a model *)
  let read model k =
    let tbl = Hashtbl.Poly.create () in
    List.iter model ~f:(fun ((x, _), t) ->
        Option.iter t ~f:(fun t -> Hashtbl.Poly.set tbl ~key:(Ident.name_of_tvar x) ~data:t));
    let value_of x s =
      match Hashtbl.Poly.find tbl (Ident.name_of_tvar x) with
      | Some t -> (
          try Some (Evaluator.eval_term t)
          with exn_ when not (Common.Timer.is_async exn_) -> any_value s)
      | None -> any_value s
    in
    let ivalue_of t =
      match t with
      | Term.Var (x, s, _) -> (
          match value_of x s with Some (Value.Int n) -> Some (Z.to_int n) | _ -> None)
      | _ -> None
    in
    let bmap bs =
      Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
      @@ List.filter_map bs ~f:(fun (x, x', s) ->
          Option.map (value_of x' s) ~f:(fun v -> (x, v)))
    in
    let env_of bs =
      Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
      @@ List.filter_map bs ~f:(fun (_, x', s) ->
          Option.map (value_of x' s) ~f:(fun v -> (x', v)))
    in
    (* the obligations of an occurrence list: summary applications read false *)
    let obligations env occs =
      List.filter_map occs ~f:(fun o ->
          match o.oread with
          | `Summary d -> (
              match value_of d T_bool.SBool with
              | Some (Value.Bool true) -> (
                  try Some (o, List.map o.oargs ~f:(Evaluator.eval_term ~env))
                  with exn_ when not (Common.Timer.is_async exn_) -> None)
              | _ -> None)
          | `Spine _ -> None)
    in
    let steps =
      List.init k ~f:(fun i ->
          match ivalue_of (loc i) with
          | None -> raise (Unreadable (sprintf "step %d has no location" i))
          | Some l ->
              let sp, _, _ =
                List.find_exn (step i) ~f:(fun (sp, _, _) -> id_of sp.pred.name = l)
              in
              let vals =
                List.map2_exn sp.args sp.pred.args ~f:(fun t (_, s) ->
                    match t with
                    | Term.Var (x, _, _) -> (
                        match value_of x s with
                        | Some v -> v
                        | None -> raise (Unreadable "an argument without a value"))
                    | _ -> raise (Unreadable "an argument term"))
              in
              let env =
                Map.Poly.merge_skewed (env_of sp.sbinders)
                  (Map.Poly.of_alist_exn
                  @@ List.map2_exn sp.args vals ~f:(fun t v ->
                      match t with Term.Var (x, _, _) -> (x, v) | _ -> assert false))
                  ~combine:(fun ~key:_ a _ -> a)
              in
              (sp, vals, bmap sp.sbinders, obligations env sp.soccs))
    in
    let qenv = env_of qbinders in
    (steps, bmap qbinders, obligations qenv qoccs)
  in
  (* a finite refutation tree of one summary application at ground values *)
  let subtree_cache = Hashtbl.Poly.create () in
  let elapsed () = Core_unix.gettimeofday () -. start in
  let subtree (o : occ) vals =
    let key = (Ident.name_of_pvar o.opred, List.map vals ~f:Value.str_of) in
    match Hashtbl.Poly.find subtree_cache key with
    | Some r -> r
    | None when Float.(elapsed () > budget_s) -> None
    | None ->
        let q =
          Formula.mk_atom
            (Atom.mk_app
               (Predicate.Var (o.opred, o.osorts))
               (List.map vals ~f:V.term_of_value))
        in
        let sub = MuCLP.Problem.make received.preds q in
        let r =
          match
            V.search ~id ~print ~max_depth:subtree_max_depth sub (Hashtbl.Poly.create ())
          with
          | Some { roots = [ c ]; _ } when Ident.pvar_equal c.cpred o.opred -> Some c
          | _ -> None
        in
        Hashtbl.Poly.set subtree_cache ~key ~data:r;
        r
  in
  let build (steps, qb, qobl) =
    (* returns the candidate or the first obligation that failed *)
    let failed = ref None in
    let kids obl =
      List.filter_map obl ~f:(fun (o, vals) ->
          match subtree o vals with
          | Some c -> Some c
          | None ->
              if Option.is_none !failed then failed := Some (o, vals);
              None)
    in
    let rec node = function
      | [] -> []
      | (sp, vals, binders, obl) :: rest ->
          let ks = kids obl in
          [ V.{ cpred = sp.pred.name; cvals = vals; binders; children = ks @ node rest } ]
    in
    match from with
    | Some (_, _, wrap) ->
        (* no query part: [qobl] is empty *)
        let nodes = node steps in
        (wrap nodes, !failed)
    | None ->
        let roots = kids qobl @ node steps in
        (V.{ qbinders = qb; roots }, !failed)
  in
  let rec deepen last_why = function
    | [] -> Error last_why
    | k :: rest ->
        if Float.(elapsed () > budget_s) then
          Error (sprintf "%s; the budget of %.0f s ran out before depth %d" last_why budget_s k)
        else
          let base = question k in
          let size = List.sum (module Int) base ~f:Formula.ast_size in
          if size > max_formula_nodes then
            Error (sprintf "%s; depth %d: the question is too large (%d nodes)" last_why k size)
          else
            let rec refine blocked n =
              if Float.(elapsed () > budget_s) then `Undecided "the budget ran out"
              else
              match ask (base @ blocked) with
              | `Unsat -> `None
              | `Unknown r -> `Undecided r
              | `Sat model -> (
                  match read model k with
                  | exception Unreadable why -> `Bad why
                  | r -> (
                      let cand, failed = build r in
                      let source =
                        match from with
                        | Some _ -> "walk-lasso-path"
                        | None -> "lasso-path"
                      in
                      match V.replay_lasso ~source received cand with
                      | Ok v -> `Found v
                      | Error why -> (
                          print @@ lazy (sprintf "lasso path: depth %d: not replayed: %s" k why);
                          match failed with
                          | Some (o, vals) when n < max_refinements -> (
                              (* exclude this summary application at these
                                 values anywhere in the question *)
                              let excl =
                                Formula.and_of
                                @@ List.concat_map (List.init k ~f:Fn.id) ~f:(fun i ->
                                    List.concat_map (step i) ~f:(fun (sp, _, _) ->
                                        List.filter_map sp.soccs ~f:(fun o' ->
                                            match o'.oread with
                                            | `Summary d when Ident.pvar_equal o'.opred o.opred ->
                                                Some
                                                  (Formula.mk_imply
                                                     (Formula.and_of
                                                        [
                                                          at i sp.pred.name;
                                                          Formula.of_bool_var d;
                                                        ])
                                                     (Formula.mk_neg
                                                        (args_eq o'.oargs
                                                           (List.map vals ~f:V.term_of_value))))
                                            | _ -> None)))
                              in
                              refine (excl :: blocked) (n + 1))
                          | _ -> `Bad why)))
            in
            let r = refine [] 0 in
            print
            @@ lazy
                 (sprintf "lasso path: depth %d (%d nodes, %.1f s): %s" k size (elapsed ())
                    (match r with
                    | `Found _ -> "found"
                    | `None -> "none"
                    | `Undecided r -> "undecided: " ^ r
                    | `Bad why -> "candidate rejected: " ^ why));
            match r with
            | `Found v ->
                Common.PhaseTime.event (sprintf "lasso-path-found-depth-%d" k);
                Ok v
            | `None -> deepen (sprintf "none up to depth %d" k) rest
            | `Undecided r -> deepen (sprintf "depth %d undecided (%s)" k r) rest
            | `Bad why -> deepen (sprintf "depth %d: %s" k why) rest
  in
  match bad_start with
  | Some p ->
      Error
        (sprintf "the start %s is not a spine predicate" (Ident.name_of_pvar p))
  | None -> (
      try deepen "no depth asked" depths
      with Unreadable why -> Error ("the problem's shape: " ^ why))
