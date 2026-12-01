(* MuCyc's solver for prenex quantified formulas over one theory (QBF, linear
   real or integer arithmetic, or bit-vectors, each beside Booleans, with arrays
   and datatypes projected ahead of the arithmetic), by the game-based QSAT
   algorithm of Nikolaj Bjorner and Mikolas Janota, "Playing with Quantified
   Satisfaction" (LPAR-20, 2015): the two players alternate proposing models for
   their quantifier blocks, and a refuted move is generalised by model-based
   projection into a formula that strengthens the frame of the level it came
   from, until the outermost player wins or loses.

   [decide_theory] picks the projection module from the prefix's sorts (a prefix
   with a probabilistic quantifier is classified here and solved by a separate
   solver) and refuses, as an input the solver does not support, a prefix that
   mixes integers, reals and bit-vectors or quantifies over a sort no projection
   module covers.  [QSAT (A)].[solve] runs the search with projection module
   [A]; its options choose the backtracking strategy, which frames and atom sets
   a refutation updates, a substituted lemma (the refuted player's winning move
   replaced by witness terms chosen as in Farzan and Kincaid's strategy
   improvement, IJCAI 2016) in place of the projection at the innermost level,
   and a forward variant that refines candidates for the outermost block by
   instances of the matrix.  The answer is [SAT] when the formula is true and
   [UNSAT] when it is false. *)
open Core
open Common.Ext
open Common.Combinator
open Ast
open Ast.LogicOld

type theory = QBF | LRA | LIA | BV | PLRA | PLIA
type player = SAT | UNSAT

(* The background solver answered [unknown] to a check the search needs
   decided (a nonlinear subproblem, say): the search can neither go on nor
   conclude, so the answer is [unknown], and the payload is the solver's
   reason.  An answer, not an internal error, so it is not a [Failure], which a
   caller cannot tell from a crash; not asynchronous either, so a caller that
   hands any non-asynchronous exception to a fallback solver treats it as the
   search declining. *)
exception Undecided of string

(* A census line on stderr each time [frames.model_after_lemma =
   Keep_outer_levels] or [TermSelection]'s [instantiate_fresh] changes what the
   search does (a resumption that keeps moves, an atom set that grows), and
   each time [TermSelection] takes
   virtual points (where [virtual_end] acts) or substitutes selected terms (with
   how deep they nest integer [div]), only when the environment variable
   [COAR_QSAT_CENSUS] is set: a measurement instrument that tells on which inputs
   each switch acts, without the verbose trace whose printing changes a run's
   timing.  A run where a switch never prints searches exactly as without it.
   Nothing is printed otherwise. *)
let census_enabled = lazy (Option.is_some (Sys.getenv "COAR_QSAT_CENSUS"))

let census msg =
  if Lazy.force census_enabled then (
    Out_channel.output_string stderr ("QSATCENSUS " ^ msg ^ "\n");
    Out_channel.flush stderr)

(* A census line per refutation, only with [COAR_QSAT_CENSUS] set: does
   [model], the model the refuted check at level [refuted] read its strategy
   from, satisfy the lemmas already in the frame of the level [ret] the new
   [lemma] returns to, and the lemma itself?  When the model a level resumes
   with is the one it was entered with, no free variable of the lemma is
   deeper than [ret], and every strategy atom has a value in the model, each
   frame lemma is true there (the strategies of the levels between [ret] and
   [refuted] fix every atom of the frame to the value it had when the frame's
   model was found), so the new lemma excludes a point the frame still
   allowed and the frame strictly shrinks.  A frame lemma false at [model]
   marks a lemma that need not shrink its frame; with the model erased on a
   return this can happen.  The frame's lemmas are its conjuncts minus those
   of the frame the level started with, [matrix] or its negation by the
   level's parity: a lemma equal to one of those conjuncts is not counted.
   [lemma] is the condition the frame now excludes.  An empty [model] (a
   check right after an erasing return) is reported as such.  Observation
   only: nothing computed here reaches the search, and with the census off
   nothing is computed. *)
let census_frame_kept model ~refuted ~ret ~matrix frames lemma =
  if Lazy.force census_enabled then
    let initial = if Z.is_odd ret then matrix else Formula.negate matrix in
    let frame = Map.Poly.find_exn frames ret in
    let lemma = Lazy.force lemma in
    let value phi =
      match Evaluator.eval (Formula.subst model phi) with
      | b -> `B b
      | exception exn_ when not (Common.Timer.is_async exn_) -> `Undet
    in
    let lemmas =
      Set.diff (Formula.conjuncts_of frame) (Formula.conjuncts_of initial)
    in
    let falses, undet =
      Set.fold lemmas ~init:(0, 0) ~f:(fun (n, u) l ->
          match value l with
          | `B true -> (n, u)
          | `B false -> (n + 1, u)
          | `Undet -> (n, u + 1))
    in
    census
      (sprintf
         "frame-kept refuted=%s return=%s model=%s lemmas=%d false=%d \
          undetermined=%d lemma_at_model=%s"
         (Z.to_string refuted) (Z.to_string ret)
         (if Map.Poly.is_empty model then "empty" else "some")
         (Set.length lemmas) falses undet
         (match value lemma with
         | `B true -> "true"
         | `B false -> "false"
         | `Undet -> "undetermined"))

(* The deepest nesting of integer [div] (any rounding mode) in [t], 0 when
   there is none, and its number of [div] nodes counted as a tree: a subterm
   occurring twice counts twice, so the count tracks the printed size.  [mod]
   is not counted, and terms under an embedded formula are not looked at, so
   both numbers are lower bounds there.  Read only by the census. *)
let rec int_div_nesting = function
  | Term.Var _ -> (0, 0)
  | Term.FunApp (sym, args, _) -> (
      let d, n =
        List.fold args ~init:(0, 0) ~f:(fun (d, n) a ->
            let d', n' = int_div_nesting a in
            (Int.max d d', n + n'))
      in
      match sym with T_int.Div _ -> (d + 1, n + 1) | _ -> (d, n))
  | Term.LetTerm (_, _, def, body, _) ->
      let d1, n1 = int_div_nesting def in
      let d2, n2 = int_div_nesting body in
      (Int.max d1 d2, n1 + n2)

(* [free]: the constants the input declared and the caller closed with an
   outermost existential before splitting the prefix, with their sorts; [] when
   the caller closed none.  Read only to word a refusal: a declared constant
   is solved as a variable of the outermost existential block, so a sort or a
   mix the solver refuses can come from a declaration alone, and a refusal
   that said only "quantifies over" would point at a quantifier the input does
   not have. *)
let decide_theory ?(free = []) quantifiers =
  let sortlist =
    List.fold quantifiers ~init:[] ~f:(fun l (_binder, sortenv) ->
        let _, sort = List.unzip sortenv in
        l @ sort)
  in
  (* Pick the one theory whose model-based projection will eliminate every
     quantified variable.  The projection loop sends Bool variables to the
     Boolean module and *all* the others to a single theory module, so a Bool
     prefix combines with any one of Int, Real or bit-vector, but those three
     never combine with each other: a prefix mixing them would hand, say, a
     real-arithmetic atom to the integer projection.  Arrays and datatypes
     are projected by modules of their own ahead of the arithmetic one; every
     other sort (string, tuple, ...) has no projection module wired in here
     at all.  Both refusals used to be a bare [assert false], which told the
     caller neither which sort was at fault nor which of the two reasons
     applied; say it, and say it as a refusal of the input rather than as a
     [Failure], which the command line cannot tell from an internal error and
     prints as a backtrace. *)
  let unsupported what =
    Common.Refusal.refuse
      "MuCyc's QSAT solver handles quantifiers over Bool, Int, Real or \
       bit-vectors (QBF/LIA/LRA/BV) and does not mix Int, Real and \
       bit-vectors with each other; %s"
      what
  in
  (* sorts are compared by their printed form: [Sort.t] is an extensible
     variant, and polymorphic equality on it is not to be relied on *)
  let declared_of pred =
    List.filter_map free ~f:(fun (x, s) ->
        if pred s then
          Some (sprintf "%s : %s" (Ident.name_of_tvar x) (Term.str_of_sort s))
        else None)
  in
  let closed_note = function
    | [] -> ""
    | decls ->
        sprintf
          " (counting the declared constant%s %s, which %s solved as \
           existentially quantified in the outermost block)"
          (if List.length decls > 1 then "s" else "")
          (String.concat ~sep:", " decls)
          (if List.length decls > 1 then "are" else "is")
  in
  let mixed =
    "this prefix quantifies over more than one of Int, Real and bit-vectors"
    ^ closed_note
        (declared_of (function
          | T_int.SInt | T_real.SReal | T_bv.SBV _ -> true
          | _ -> false))
  in
  let rec loop theory = function
    | [] -> theory
    | T_bool.SBool :: tl -> loop theory tl
    | T_int.SInt :: tl -> (
        match theory with QBF | LIA -> loop LIA tl | _ -> unsupported mixed)
    | T_real.SReal :: tl -> (
        match theory with QBF | LRA -> loop LRA tl | _ -> unsupported mixed)
    (* widths need not agree: the bit-vector projection reads each variable's
       width off the atoms that mention it, so one BV theory covers them all *)
    | T_bv.SBV _ :: tl -> (
        match theory with QBF | BV -> loop BV tl | _ -> unsupported mixed)
    (* arrays and datatypes are projected by their own modules ([Mbp.ARR],
       [Mbp.ADT]) before the arithmetic one, so they do not choose it *)
    | (T_array.SArray _ | T_dt.SDT _ | Sort.SVar _ | T_dt.SUS _) :: tl ->
        loop theory tl
    | sort :: _ -> (
        let name = Term.str_of_sort sort in
        match
          declared_of (fun s -> String.equal (Term.str_of_sort s) name)
        with
        | [] -> unsupported @@ sprintf "this one quantifies over %s" name
        | decls ->
            unsupported
            @@ sprintf
                 "this one quantifies over %s through the declared \
                  constant%s %s, since a declared constant is solved as \
                  existentially quantified in the outermost block"
                 name
                 (if List.length decls > 1 then "s" else "")
                 (String.concat ~sep:", " decls))
  in
  let theory = loop QBF sortlist in
  (* a prefix over arrays or datatypes and Bool alone still needs an
     arithmetic module for the indices and elements the projections expose *)
  let theory =
    match theory with
    | QBF
      when List.exists sortlist ~f:(function
             | T_array.SArray _ | T_dt.SDT _ | Sort.SVar _ | T_dt.SUS _ -> true
             | _ -> false) ->
        LIA
    | t -> t
  in
  if List.exists quantifiers ~f:(fst >> Formula.is_random) then
    match theory with
    | LRA -> PLRA
    | LIA -> PLIA
    (* the probabilistic solvers are instantiated with the Int and Real
       projections only; there is no bit-vector sampler *)
    | _ ->
        unsupported
          "a probabilistic (random) quantifier needs an Int or Real prefix"
  else theory

let level_exists atom vlevel =
  Set.fold ~init:Z.zero (Atom.fvs_of atom) ~f:(fun level tvar ->
      match Map.Poly.find vlevel tvar with
      | Some (l, _) -> if Z.is_odd l then Z.max level l else level
      | None -> level)

let level_forall atom vlevel =
  Set.fold ~init:Z.zero (Atom.fvs_of atom) ~f:(fun level tvar ->
      match Map.Poly.find vlevel tvar with
      | Some (l, _) -> if Z.is_even l then Z.max level l else level
      | None -> level)

let level_j j = if Z.is_odd j then level_exists else level_forall

let rec level_j_atom j vlevel = function
  | Formula.Atom (a, _) -> level_j j a vlevel
  | UnaryOp (Not, phi, _) -> level_j_atom j vlevel phi
  | _ -> assert false

(* The truth value [model] gives the equation or disequation [atom] when the
   evaluator stops at an element of an uninterpreted sort, or [None].  A model
   names such an element by a constant [<sort>!val!<k>], distinct names denoting
   distinct elements of that model; the simplifier reads the constants as
   variables and reduces an equation between constructor terms over them to
   equations between the constants, which are decided here by name.  Correct for
   [model] only, which is all a strategy asks: the atom it returns mentions the
   variables, not the constants. *)
let eval_by_element_names model atom =
  match atom with
  | Atom.App (Predicate.Psym (T_bool.Eq | T_bool.Neq), [ _; _ ], _) -> (
      let element = function
        | Term.Var (Ident.Tvar n, _, _)
          when String.is_substring n ~substring:"!val!" ->
            Some n
        | _ -> None
      in
      let phi =
        Evaluator.simplify
        @@ Formula.map_atom ~f:(fun atm ->
               match atm with
               | Atom.App
                   ( Predicate.Psym ((T_bool.Eq | T_bool.Neq) as op),
                     [ t1; t2 ],
                     _ ) -> (
                   match (element t1, element t2) with
                   | Some n1, Some n2 ->
                       Formula.mk_bool
                         (Bool.equal (String.equal n1 n2)
                            (match op with T_bool.Eq -> true | _ -> false))
                   | _ -> Formula.mk_atom atm)
               | _ -> Formula.mk_atom atm)
        @@ Evaluator.simplify @@ Formula.mk_atom @@ Atom.subst model atom
      in
      if Formula.is_true phi then Some true
      else if Formula.is_false phi then Some false
      else None)
  | _ -> None

let real_midpoint config =
  match config.Config.innermost_projection with
  | Config.TermSelection { real_midpoint; _ } -> real_midpoint
  | Config.Resolve -> false

let strategy ~print model j atoms vlevel =
  if Map.Poly.is_empty model then Set.Poly.singleton @@ Formula.mk_true ()
  else
    Set.filter atoms ~f:(fun a ->
        Z.Compare.(level_j j a vlevel <= Z.(j - Z.of_int 2)))
    (* An atom the model cannot evaluate -- a selector applied under a
       constructor the model does not give its argument, whose value the
       theory leaves open -- is left out of the strategy.  The strategy only
       steers which counter-move is found next: the verdict is read at levels
       one and two, whose strategies hold ground atoms only, and assuming fewer
       atoms leaves every unsat core a valid reason.  It costs termination,
       though: the next level is then free to undo the move the atom fixed, and
       the lemma refuting that counter-move can be one the frame already holds,
       so the search cycles.  An equation between elements of an uninterpreted
       sort, which the evaluator does not decide, is therefore decided by the
       elements' names first. *)
    |> Set.Poly.filter_map ~f:(fun atm ->
           try Some (Mbp.sign ~print model atm)
           with exn_ when not (Common.Timer.is_async exn_) -> (
             match eval_by_element_names model atm with
             | Some true ->
                 print @@ lazy (sprintf "[sign] pos (by element names): %s" (Atom.str_of atm));
                 Some (Formula.mk_atom @@ Normalizer.normalize_atom atm)
             | Some false ->
                 print @@ lazy (sprintf "[sign] neg (by element names): %s" (Atom.str_of atm));
                 Option.map (Atom.negate atm) ~f:(fun neg ->
                     Formula.mk_atom @@ Normalizer.normalize_atom neg)
             | None -> None))

module type MBP_TYPE = sig
  val let_sort : string Set.Poly.t -> TermSubst.t -> TermSubst.t

  val model_based_projection :
    print:(string lazy_t -> unit) ->
    TermSubst.t ->
    Ident.tvar ->
    Atom.t Set.Poly.t ->
    Atom.t Set.Poly.t
end

let rec bool_var_atom = function
  | Formula.UnaryOp (Not, UnaryOp (Not, phi, _), _) -> bool_var_atom phi
  | Atom (App (Predicate.Var (x, _), [], _), _) ->
      First (Atom.of_bool_var (Ident.pvar_to_tvar x))
  | UnaryOp (Not, Atom (App (Predicate.Var (x, _), [], _), _), _) ->
      First (Atom.of_neg_bool_var (Ident.pvar_to_tvar x))
  | Atom ((App (Predicate.Psym T_bool.(Eq | Neq), [ t1; _t2 ], _) as atm), _)
    when T_bool.is_sbool t1 ->
      First atm
  | Atom (atm, _) -> Second atm
  | UnaryOp (Not, Atom (atm, _), _) ->
      Second
        (match Atom.negate atm with
        | None -> failwith "[bool_var_atom]"
        | Some neg_atm -> neg_atm)
  | _ -> assert false

(* [purify_int_quotients ~vars model atoms]: each quotient [t div k]
   (Euclidean or flooring, [k] a positive numeral, [t] valued by [model]) whose
   dividend mentions a variable of [vars], or a fresh variable made earlier in
   the same call, becomes a fresh integer variable [q] valued by its definition
   in the model, with the bounds [k q <= t <= k q + k - 1] added.  Quotients are
   replaced innermost first, so a nested one's dividend mentions the inner [q].
   Binders are not entered: a quotient under one may mention its bound
   variable.
   Returns [None] when nothing was replaced, else the rewritten atoms with the
   bounds, the fresh variables (outermost first), the extended model, and
   whether the quotients were nested (some replaced dividend mentions a fresh
   variable of this call).
   Guarantees: the bounds determine each [q], so the existential closure of the
   result over [vars] and the fresh variables equals that of [atoms] over
   [vars], and the extended model satisfies the result wherever [model]
   satisfies [atoms].  Where the variables then occur only linearly, the
   arithmetic projection eliminates them instead of falling back to a model
   value. *)
(* [replace_int_quotients ~fresh ~vars model atoms] is the replacement step of
   [purify_int_quotients] alone: the rewritten atoms, the definitions [(q, t,
   k)] (outermost first), the extended model and the nesting flag, each [q]
   drawn by [fresh]; no bounds, no normalization. *)
let replace_int_quotients ~fresh ~vars model atoms =
  let defs = (* global-ok: local to one call *) ref [] in
  let model_r = (* global-ok: local to one call *) ref model in
  let purified = (* global-ok: local to one call *) ref vars in
  let nested = (* global-ok: local to one call *) ref false in
  let purify = function
    | Term.FunApp
        ( T_int.Div (Value.Euclidean | Value.Flooring),
          [ t; Term.FunApp (T_int.Int k, [], _) ],
          _ ) as tm
      when Z.(gt k zero)
           && not (Set.is_empty (Set.inter (Term.fvs_of t) !purified)) -> (
        match
          Evaluator.simplify_term
            (T_int.mk_div Value.Euclidean (Term.subst !model_r t)
               (T_int.mk_int k))
        with
        | Term.FunApp (T_int.Int _, [], _) as v ->
            let q = fresh () in
            if
              List.exists !defs ~f:(fun (q', _, _) ->
                  Set.mem (Term.fvs_of t) q')
            then nested := true;
            defs := (q, t, k) :: !defs;
            purified := Set.add !purified q;
            model_r := Map.Poly.set !model_r ~key:q ~data:v;
            Term.mk_var q T_int.SInt
        | _ -> tm
        | exception exn_ when not (Common.Timer.is_async exn_) -> tm)
    | tm -> tm
  in
  let atms = Set.Poly.map atoms ~f:(Atom.map_term_no_binders ~f:purify) in
  (atms, !defs, !model_r, !nested)

let purify_int_quotients ~vars model atoms =
  let atms, defs, model', nested =
    replace_int_quotients
      ~fresh:(fun () -> Ident.mk_fresh_tvar ())
      ~vars model atoms
  in
  if List.is_empty defs then None
  else
    let bounds =
      List.concat_map defs ~f:(fun (q, t, k) ->
          let kq = T_int.mk_mul (T_int.mk_int k) (Term.mk_var q T_int.SInt) in
          [
            T_int.mk_leq kq t;
            T_int.mk_leq t (T_int.mk_add kq (T_int.mk_int Z.(k - one)));
          ])
    in
    Some
      ( Set.Poly.map ~f:Normalizer.normalize_atom
        @@ Set.union atms (Set.Poly.of_list bounds),
        List.map defs ~f:(fun (q, _, _) -> q),
        model',
        nested )

(* [probe_int_quotients ~vars model atoms] is the number of quotients
   [purify_int_quotients ~vars model atoms] would replace and whether they would
   be nested ([None] when it would replace nothing), drawing no fresh name.
   A step that declines on these answers then leaves the fresh-name counter, and
   with it every later name of the run, exactly as if the step had not been
   tried.  The stand-in names are distinct from each other and from every
   variable of [vars] and [atoms], so the replacement and the nesting test see
   what the real call sees: each test only compares names for equality.  The
   bounds and the normalization are skipped: the answers do not depend on them,
   and the normalizer may draw fresh names of its own. *)
let probe_int_quotients ~vars model atoms =
  let taken =
    Set.union vars (Set.concat_map atoms ~f:(fun atm -> Atom.fvs_of atm))
  in
  let n = (* global-ok: local to one call *) ref 0 in
  let rec fresh () =
    let v = Ident.Tvar (sprintf "#quotient_probe%d" !n) in
    incr n;
    if Set.mem taken v then fresh () else v
  in
  match replace_int_quotients ~fresh ~vars model atoms with
  | _, [], _, _ -> None
  | _, defs, _, nested -> Some (List.length defs, nested)

(* The theory is a parameter: [A] eliminates every non-Bool variable and the Boolean
   projection every Bool one, so this solver covers whichever theories [A] can be
   instantiated with -- today Int, Real and bit-vectors. *)
module QSAT (A : MBP_TYPE) = struct
  let rec level_of level = function
    | [] -> Map.Poly.empty
    | (Formula.Exists, sortenv) :: tl ->
        let level = if Z.is_odd level then level else Z.succ level in
        let map =
          Map.Poly.map (Map.Poly.of_alist_exn sortenv) ~f:(fun s -> (level, s))
        in
        Map.force_merge map (level_of level tl)
    | (Forall, sortenv) :: tl ->
        let level = if Z.is_even level then level else Z.succ level in
        let map =
          Map.Poly.map (Map.Poly.of_alist_exn sortenv) ~f:(fun s -> (level, s))
        in
        Map.force_merge map (level_of level tl)
    | (Random _, _) :: _ ->
        (* the non-probabilistic solver: a probabilistic quantifier has no
           alternation level here, and reaching this means the theory
           classification sent the problem to the wrong solver *)
        failwith
          "this QSAT solver decides universal/existential prefixes and was \
           given a probabilistic quantifier; the probabilistic solver takes \
           those"


  let rec mbp ?(aux_depth = Map.Poly.empty) ~print ~config model j vlevel fmls =
    let mbp_main vs fmls =
      let non_bool_atms, bool_atms =
        Set.fold fmls ~init:(Set.Poly.empty, Set.Poly.empty)
          ~f:(fun (c, bc) phi ->
            match bool_var_atom phi with
            | First bool_atm -> (c, Set.add bc bool_atm)
            | Second non_bool_atm -> (Set.add c non_bool_atm, bc))
      in
      print
      @@ lazy
           (sprintf "[mbp_main] vs: %s"
           @@ String.concat_map_list ~sep:", " ~f:Ident.name_of_tvar
           @@ Map.Poly.keys vs);
      print @@ lazy (sprintf "[mbp_main] j: %s" (Z.to_string j));
      print
      @@ lazy
           (sprintf "[mbp_main] non_bool_atms: %s"
           @@ String.concat_map_set ~sep:", " ~f:Atom.str_of non_bool_atms);
      print
      @@ lazy
           (sprintf "[mbp_main] bool_atms: %s"
           @@ String.concat_map_set ~sep:", " ~f:Atom.str_of bool_atms);
      print @@ lazy "";
      (* Each variable goes to the projection of its sort: a datatype first,
         then an array, whose projections leave terms over the fields,
         indices and elements, then the arithmetic theory [A], then Bool. *)
      let rank (_, (_, sort)) =
        match sort with
        | T_dt.SDT _ -> 0
        | T_array.SArray _ -> 1
        | T_bool.SBool -> 3
        | _ -> 2
      in
      (* Within a rank, a variable goes before the quotient and remainder
         variables of the operations whose operands mention it ([aux_depth]:
         0 for a variable no operation introduced, one more than the deepest
         operand variable for one that was; empty unless the caller passed
         the definitions).  Eliminating the dividend first substitutes it by
         [k * q + r] through the definition's unit coefficient, so the
         quotient then occurs only where the dividend did (and is dropped
         when those occurrences bound it from one side only); eliminating the
         remainder first can bound the quotient from both sides through
         [0 <= r < k], and the integer projection of a quotient bounded from
         both sides with coefficient [k] keeps a divisibility by [k] fixed by
         the model, one residue class per lemma.  Any order gives a correct
         projection; only the lemma's generality changes. *)
      let depth (tvar, _) =
        Option.value ~default:0 (Map.Poly.find aux_depth tvar)
      in
      let ordered =
        List.stable_sort (Map.Poly.to_alist vs) ~compare:(fun a b ->
            match Int.compare (rank a) (rank b) with
            | 0 -> Int.compare (depth a) (depth b)
            | c -> c)
      in
      (* Where a theory's projection cannot eliminate a variable -- an index
         under a read of an array the block does not bind, a variable under a
         constructor, an element of an uninterpreted sort -- the fallbacks
         below are tried in the order the configuration lists them
         ([qsat_projections]; by default model-guided read-over-write, then
         extensionality, then a term of the formula, and only then the
         variable's value in the model).  Each result holds in the model and
         implies the existential, which is all a projection must guarantee.
         The first three are determined by the formula (the model only picks
         among finitely many cases), so they keep the projections of a formula
         a finite set; the model value does not, and a loop that keeps falling
         back to it enumerates points: that costs termination, never the
         soundness of an answer. *)
      let block = Map.Poly.key_set vs in
      let holds_in_model atom =
        try Evaluator.eval_atom @@ Atom.subst model atom
        with exn_ when not (Common.Timer.is_async exn_) -> false
      in
      let free_of_block t = Set.is_empty (Set.inter (Term.fvs_of t) block) in
      let model_int t =
        try
          match Evaluator.eval_term (Term.subst model t) with
          | Value.Int n -> Some n
          | _ -> None
        with exn_ when not (Common.Timer.is_async exn_) -> None
      in
      let model_str t =
        try Some (Term.str_of @@ Evaluator.simplify_term @@ Term.subst model t)
        with exn_ when not (Common.Timer.is_async exn_) -> None
      in
      (* Model-guided read-over-write.  A read [store(a, j, v)[i]] whose index
         mentions the variable is resolved by the model: where the model gives
         [i] and [j] the same value it becomes [v] with the literal [i = j],
         otherwise [a[i]] with [i != j], and a read of a constant array is its
         value.  The literals hold in the model by construction and the atoms
         keep their value in the model, and under the literals each rewritten
         read equals the original one, so the rewritten atoms with the
         literals imply the original atoms: an existential projection of the
         former is one of the latter.  Where the array was the value the block
         had already been projected to (a store chain over a constant), what is
         left is arithmetic the theory projection can eliminate. *)
      let row_rewrite tvar atoms =
        let lits = ref [] in
        let rec rw t =
          match t with
          | Term.FunApp (T_array.ASelect (s1, s2), [ arr; idx ], info) ->
              let arr = rw arr and idx = rw idx in
              if Set.mem (Term.fvs_of idx) tvar then read s1 s2 info arr idx
              else Term.mk_fsym_app ~info (T_array.ASelect (s1, s2)) [ arr; idx ]
          | Term.FunApp (sym, args, info) ->
              Term.mk_fsym_app ~info sym (List.map args ~f:rw)
          | t -> t
        and read s1 s2 info arr idx =
          match arr with
          | Term.FunApp (T_array.AConst _, [ c ], _) -> c
          | Term.FunApp (T_array.AStore _, [ a; j; v ], _) -> (
              match (model_int idx, model_int j) with
              | Some mi, Some mj ->
                  if Z.equal mi mj then (
                    lits := T_bool.mk_eq idx j :: !lits;
                    v)
                  else (
                    lits := T_bool.mk_neq idx j :: !lits;
                    read s1 s2 info a idx)
              | _ -> Term.mk_fsym_app ~info (T_array.ASelect (s1, s2)) [ arr; idx ])
          | _ -> Term.mk_fsym_app ~info (T_array.ASelect (s1, s2)) [ arr; idx ]
        in
        let atoms' =
          Set.Poly.map atoms ~f:(function
            | Atom.App (pred, args, info) ->
                Atom.mk_app ~info pred (List.map args ~f:rw)
            | atm -> atm)
        in
        if List.is_empty !lits then None
        else
          Some
            (Set.Poly.map ~f:Normalizer.normalize_atom
            @@ Set.union atoms' (Set.Poly.of_list !lits))
      in
      (* A variable of the block that the theory projection cannot eliminate
         (an index of an array the block does not bind, an element of an
         uninterpreted sort) is replaced, before falling back to its model
         value, by a term of the formula itself: a subterm of its sort
         mentioning no variable of the block, under which every atom still
         holds in the model.  Any such term is a projection -- the substituted
         atoms hold in the model by that check, and they imply the existential
         since the term is a witness for it -- and the candidates are finitely
         many, so where one exists the projections of a formula stay a finite
         set.  Candidates the model gives the variable's own value come first.
         Where an atom equates a term [u] free of the block with a constructor
         application in which the variable is an argument, the selector of that
         argument applied to [u] is a candidate too, whatever the variable's
         sort; the substituted equation then says [u] is built by that
         constructor, which the model confirms. *)
      let by_formula_term tvar sort atoms =
        let same_sort t =
          match (sort, Term.sort_of t) with
          | T_int.SInt, T_int.SInt -> true
          | (Sort.SVar _ | T_dt.SUS _), s2 ->
              String.equal (Term.str_of_sort sort) (Term.str_of_sort s2)
          | _ -> false
        in
        let rec sel_cands u = function
          | Term.FunApp (T_dt.DTCons (cname, _, dt), args, _) ->
              List.concat_mapi args ~f:(fun i arg ->
                  match arg with
                  | Term.Var (x, _, _) when Ident.tvar_equal x tvar ->
                      [ T_dt.mk_sel_by_cons dt cname i u ]
                  | Term.FunApp (T_dt.DTCons _, _, _) ->
                      sel_cands (T_dt.mk_sel_by_cons dt cname i u) arg
                  | _ -> [])
          | _ -> []
        in
        let cands =
          (Set.to_list atoms
          |> List.concat_map ~f:(function
               | Atom.App (Predicate.Psym T_bool.(Eq | Neq), [ l; r ], _) ->
                   (if free_of_block l then sel_cands l r else [])
                   @ if free_of_block r then sel_cands r l else []
               | _ -> []))
          @ Set.to_list
              (Set.concat_map atoms
                 ~f:
                   (Atom.filtered_terms_of ~f:(fun t ->
                        same_sort t && free_of_block t)))
        in
        let same_value, others =
          match Map.Poly.find model tvar with
          | None -> ([], cands)
          | Some v -> (
              match sort with
              | T_int.SInt ->
                  let mv = model_int v in
                  List.partition_tf cands ~f:(fun t ->
                      match (model_int t, mv) with
                      | Some n1, Some n2 -> Z.equal n1 n2
                      | _ -> false)
              | _ ->
                  (* an element of an uninterpreted sort has no value but its
                     name in the model: only a candidate the model names the
                     same is known to hold, so the others are not tried *)
                  let mv = model_str v in
                  ( List.filter cands ~f:(fun t ->
                        match (model_str t, mv) with
                        | Some s1, Some s2 -> String.equal s1 s2
                        | _ -> false),
                    [] ))
        in
        List.find_map (same_value @ others) ~f:(fun t ->
            let sub = Map.Poly.singleton tvar t in
            let touched, untouched =
              Set.partition_tf atoms ~f:(fun atm ->
                  Set.mem (Atom.fvs_of atm) tvar)
            in
            let touched' = Set.Poly.map touched ~f:(Atom.subst sub) in
            let atoms' = Set.union untouched touched' in
            (* only the atoms the substitution changed need checking *)
            match sort with
            | Sort.SVar _ | T_dt.SUS _ -> Some atoms'
            | _ ->
                if Set.for_all touched' ~f:holds_in_model then Some atoms'
                else None)
      in
      (* The arithmetic projection is exact only where the variable occurs in
         arithmetic positions: it substitutes a bound or a default into the
         atoms it does not recognise, and where the variable sits under an
         array read or a constructor there that substitute need neither keep
         the atom's value in the model nor lie within the bounds it resolved
         away.  Such a variable goes to the fallbacks below instead. *)
      let rec arith_only tvar t =
        match t with
        | Term.Var _ -> true
        | Term.FunApp (T_int.(Int _ | Neg | Add | Sub | Mul), args, _) ->
            List.for_all args ~f:(arith_only tvar)
        | t -> not (Set.mem (Term.fvs_of t) tvar)
      in
      let arith_atoms tvar atoms =
        Set.for_all atoms ~f:(function
          | Atom.App (_, args, _) as atm ->
              (not (Set.mem (Atom.fvs_of atm) tvar))
              || List.for_all args ~f:(arith_only tvar)
          | _ -> true)
      in
      (* Extensionality.  Where the variable occurs in exactly one atom, that
         atom is a disequality [c * a[i] + r != 0] with [c] one or minus one,
         [a] an array term mentioning no variable of the block, and [r] not
         mentioning [i], then [exists i. a[i] != e] with [e = -r / c] is
         equivalent to [a != K(e)] for the constant array [K(e)]: arrays are
         extensional, so an array differs from a constant one exactly where
         some read differs from the constant.  The projection is exact, holds
         in the model because the atom does, and is determined by the formula
         rather than by a point of the model.
         The same argument gives [exists i. G(i) /\ a[i] != e(i)] as
         [a != lambda j. ite(G(j), e(j), a[j])] for any guard [G], which is
         exact too, but it hands the other player a frame the SMT solver
         answers "incomplete (theory array)" on -- the quantifier is back, as a
         lambda -- so only the constant case is used. *)
      let by_extensionality tvar atoms =
        let with_tvar, without =
          Set.partition_tf atoms ~f:(fun atm -> Set.mem (Atom.fvs_of atm) tvar)
        in
        match Set.to_list with_tvar with
        | [ Atom.App (Predicate.Psym T_bool.Neq, [ l; r ], _) ]
          when Term.is_int_sort (Term.sort_of l) -> (
            let diff = T_int.mk_sub l r in
            let reads =
              Set.to_list
              @@ Term.filtered_terms_of diff ~f:(function
                   | Term.FunApp
                       (T_array.ASelect _, [ arr; Term.Var (x, _, _) ], _) ->
                       Ident.tvar_equal x tvar && free_of_block arr
                   | _ -> false)
            in
            match reads with
            | [ (Term.FunApp (T_array.ASelect (s1, s2), [ arr; _ ], _) as rd) ]
              -> (
                match
                  AffineTerm.find_var_monomial rd
                  @@ Normalizer.linear_int_monomials_of (Value.Int Z.one) diff
                with
                | Some (Value.Int c, rest)
                  when Z.equal c Z.one || Z.equal c Z.minus_one ->
                    let rest_t = AffineTerm.mk_int_term rest in
                    if not (free_of_block rest_t) then None
                    else
                      (* c * a[i] + rest != 0, i.e. a[i] != -rest / c *)
                      let e =
                        if Z.equal c Z.one then T_int.mk_neg rest_t else rest_t
                      in
                      Some
                        (Set.add without
                           (T_bool.mk_neq arr (T_array.mk_const_array s1 s2 e)))
                | _ -> None)
            | _ -> None)
        | _ -> None
      in
      (* A model names an element of an uninterpreted sort by a constant
         [<sort>!val!<k>], which is not a term of the problem: a projection
         holding one (the datatype projection substitutes a field's model value
         where nothing else eliminates it) hands the next solver call an unbound
         constant it is free to re-interpret, so the lemma blocks nothing and
         the search repeats it for ever.  Such a projection is treated as a
         failed one. *)
      let mentions_element atoms =
        Set.exists atoms ~f:(fun atm ->
            Set.exists (Atom.fvs_of atm) ~f:(fun (Ident.Tvar n) ->
                String.is_substring n ~substring:"!val!"))
      in
      (* [project_with_fallbacks tvar sort project atoms]: [atoms] with the
         non-Boolean variable [tvar] of sort [sort] eliminated, by the steps of
         the configuration's [qsat_projections] in order; [project] is the
         projection module of [sort] at the current model.
         Assumes: [model] satisfies [atoms] and binds [tvar] unless the model
         left it out.
         Guarantees: the result holds in [model] and implies the existential
         closure of [atoms] over [tvar], since every step's result does and a
         step that declines hands on atoms that hold in [model] and imply the
         ones it received.  When every step declined, the theory projection's
         failure is raised (or, if it was not listed or did not fail, a failure
         naming the variable); [Model_value] on an uninterpreted sort fails
         with its own message; an exception from any other step propagates.
         A timeout is never taken for a declined step. *)
      let project_with_fallbacks tvar sort project atoms =
        (* [Some atoms']: the step projected; [None]: it declined *)
        let step (atoms, failure) = function
          | Config.Theory_mbp -> (
              try
                (match sort with
                | T_int.SInt when not (arith_atoms tvar atoms) ->
                    raise Mbp.NotNormalized
                | _ -> ());
                let res = project atoms in
                if mentions_element res && not (mentions_element atoms) then
                  raise Mbp.NotNormalized
                else (Some res, atoms, failure)
              with exn_ when not (Common.Timer.is_async exn_) ->
                (None, atoms, Some (Option.value failure ~default:exn_)))
          | Config.Read_over_write -> (
              match sort with
              | T_int.SInt -> (
                  match row_rewrite tvar atoms with
                  | Some atoms' ->
                      ( (if arith_atoms tvar atoms' then
                           try Some (project atoms')
                           with exn_ when not (Common.Timer.is_async exn_) ->
                             None
                         else None),
                        atoms',
                        failure )
                  | None -> (None, atoms, failure))
              | _ -> (None, atoms, failure))
          | Config.Extensionality -> (
              match sort with
              | T_int.SInt -> (by_extensionality tvar atoms, atoms, failure)
              | _ -> (None, atoms, failure))
          | Config.Formula_term ->
              (by_formula_term tvar sort atoms, atoms, failure)
          | ( Config.Quotient_purify | Config.Quotient_purify_upto _
            | Config.Quotient_purify_flat ) as s -> (
              let max_fresh =
                match s with
                | Config.Quotient_purify_upto n -> Some n
                | _ -> None
              in
              let flat_only =
                match s with Config.Quotient_purify_flat -> true | _ -> false
              in
              let vars = Set.Poly.singleton tvar in
              (* the declining variants decide on a probe that draws no fresh
                 name, so that declining leaves the run's later names as if
                 the step had not been tried *)
              let declined () =
                if Option.is_none max_fresh && not flat_only then None
                else
                  match probe_int_quotients ~vars model atoms with
                  | Some (n_qs, _)
                    when Option.exists max_fresh ~f:(fun n -> n_qs > n) ->
                      Some (sprintf "quotient-purify declined=%d" n_qs)
                  | Some (_, true) when flat_only ->
                      Some "quotient-purify declined nested"
                  | _ -> None
              in
              match sort with
              | T_int.SInt -> (
                  match declined () with
                  | Some line ->
                      census line;
                      (None, atoms, failure)
                  | None -> (
                      match purify_int_quotients ~vars model atoms with
                      | None -> (None, atoms, failure)
                      | Some (atms, qs, model', _) -> (
                          (* [tvar] first, then the fresh variables; any of
                             them left in a non-arithmetic position declines
                             the step *)
                          try
                            let res =
                              List.fold (tvar :: qs) ~init:atms
                                ~f:(fun atms x ->
                                  if not (arith_atoms x atms) then
                                    raise Mbp.NotNormalized
                                  else
                                    A.model_based_projection ~print model' x
                                      atms)
                            in
                            census
                              (sprintf "quotient-purify projections=%d"
                                 (List.length qs));
                            (Some res, atoms, failure)
                          with exn_ when not (Common.Timer.is_async exn_) ->
                            (None, atoms, failure))))
              | _ -> (None, atoms, failure))
          | Config.Model_value -> (
              match (sort, Map.Poly.find model tvar) with
              | (Sort.SVar _ | T_dt.SUS _), _ ->
                  (* the model's name for an element is not a term of the
                     problem; a point value would hand the solver an
                     unbound constant *)
                  failwith
                  @@ sprintf
                       "MuCyc's QSAT solver has no projection for %s, a \
                        variable of the uninterpreted sort %s that no term \
                        of the formula equals in the model"
                       (Ident.name_of_tvar tvar) (Term.str_of_sort sort)
              | _, Some v
                when Set.exists (Term.fvs_of v) ~f:(fun (Ident.Tvar n) ->
                         String.is_substring n ~substring:"!val!") ->
                  failwith
                  @@ sprintf
                       "MuCyc's QSAT solver has no projection for %s: its \
                        model value %s names an element of an uninterpreted \
                        sort, which is not a term of the problem"
                       (Ident.name_of_tvar tvar) (Term.str_of v)
              | _, Some v ->
                  census "model-value projection";
                  let sub = Map.Poly.singleton tvar v in
                  (Some (Set.Poly.map atoms ~f:(Atom.subst sub)), atoms, failure)
              | _, None -> (None, atoms, failure))
        in
        let rec go atoms failure = function
          | [] -> (
              match failure with
              | Some exn_ -> raise exn_
              | None ->
                  failwith
                  @@ sprintf
                       "MuCyc's QSAT solver: no step of the projection list \
                        eliminated %s"
                       (Ident.name_of_tvar tvar))
          | s :: rest -> (
              match step (atoms, failure) s with
              | Some atoms', _, _ -> atoms'
              | None, atoms, failure -> go atoms failure rest)
        in
        go atoms None config.Config.qsat_projections
      in
      let non_bool_atms, bool_atms =
        List.fold ordered ~init:(non_bool_atms, bool_atms)
          ~f:(fun (non_bool_atms, bool_atms) (tvar, (_, sort)) ->
            if Term.is_bool_sort sort then
              ( non_bool_atms,
                Mbp.Boolean.model_based_projection ~print model tvar bool_atms
              )
            else
              match sort with
              | T_dt.SDT _ ->
                  ( project_with_fallbacks tvar sort
                      (Mbp.ADT.model_based_projection ~print model tvar)
                      non_bool_atms,
                    bool_atms )
              | T_array.SArray _ ->
                  ( project_with_fallbacks tvar sort
                      (Mbp.ARR.model_based_projection ~print model tvar)
                      non_bool_atms,
                    bool_atms )
              | Sort.SVar _ | T_dt.SUS _ ->
                  ( project_with_fallbacks tvar sort (fun _ -> failwith "no projection")
                      non_bool_atms,
                    bool_atms )
              | _ ->
                  ( project_with_fallbacks tvar sort
                      (A.model_based_projection ~print model tvar)
                      non_bool_atms,
                    bool_atms ))
      in
      Set.Poly.map ~f:Evaluator.simplify_atom
      @@ Set.union non_bool_atms bool_atms
    in
    let jformulas =
      let vs_tail =
        Map.Poly.filter vlevel ~f:(fun (level, _) ->
            Z.Compare.(level >= Z.(j - Z.one)))
      in
      mbp_main vs_tail fmls
    in
    let index =
      Set.fold jformulas
        ~init:(if Z.is_odd j then Z.one else Z.of_int 2)
        ~f:(fun i jformula -> Z.max i (level_j_atom j vlevel jformula))
    in
    let jformula = Formula.and_of @@ Set.to_list jformulas in
    (* the deepest level of any free variable of the lemma, of either parity; the
       projection above leaves none deeper than [j - 2], so the level returned to
       is at most [j - 2] *)
    let any_variable_level () =
      let deepest =
        Set.fold jformulas ~init:Z.zero ~f:(fun l jformula ->
            Set.fold (Formula.fvs_of jformula) ~init:l ~f:(fun l x ->
                match Map.Poly.find vlevel x with
                | Some (l', _) -> Z.max l l'
                | None -> l))
      in
      let lowest = if Z.is_odd j then Z.one else Z.of_int 2 in
      if Z.Compare.(deepest <= lowest) then lowest
      else if Z.(is_odd (deepest - j)) then Z.succ deepest
      else deepest
    in
    (* act census (instrument only, nothing computed here is used): under
       [Deepest_own_variable] (Bjorner and Janota's return), report the
       first lemma at which another return would act -- the projected variants
       project again exactly when [index] is below [j - 2], and
       [Deepest_any_variable] acts when its level differs from [index] *)
    (if
       Common.ActCensus.on ()
       &&
       match config.Config.backtrack_strategy with
       | Deepest_own_variable -> true
       | _ -> false
     then (
       if Z.Compare.(index <> Z.(j - Z.of_int 2)) then
         Common.ActCensus.note "mucyc_qsat.backtrack.projected_repeatedly";
       if Z.Compare.(any_variable_level () <> index) then
         Common.ActCensus.note "mucyc_qsat.backtrack.deepest_any_variable"));
    match config.Config.backtrack_strategy with
    | Deepest_own_variable -> (jformula, index)
    | Chronological -> (jformula, Z.(j - Z.of_int 2))
    | Deepest_own_variable_projected ->
        if Z.Compare.(index = Z.(j - Z.of_int 2)) then (jformula, index)
        else
          let vs =
            Map.Poly.filter vlevel ~f:(fun (level, _) ->
                Z.Compare.(level >= Z.(index + Z.one)))
          in
          (Formula.and_of @@ Set.to_list @@ mbp_main vs jformulas, index)
    | Deepest_own_variable_projected_repeatedly ->
        if Z.Compare.(index = Z.(j - Z.of_int 2)) then (jformula, index)
        else
          mbp ~aux_depth ~print ~config model Z.(index + Z.of_int 2) vlevel
            jformulas
    | Deepest_any_variable -> (jformula, any_variable_level ())

  let add_atoms atoms1 atoms2 =
    let neg_atoms1 =
      Set.Poly.filter_map atoms1 ~f:(fun atm ->
          Option.(Atom.negate atm >>= (Normalizer.normalize_atom >> return)))
    in
    Set.union atoms1
    @@ Set.filter ~f:(Set.mem neg_atoms1 >> not)
    @@ Set.Poly.map ~f:Normalizer.normalize_atom atoms2

  let update_frames ~config frames atoms j jformula =
    let newframes =
      if config.Config.frames.update_all_frames_j_and_after then
        Map.Poly.mapi frames ~f:(fun ~key ~data ->
            if Z.Compare.(key < j) then data
            else if Z.(is_even (key - j)) then
              Formula.(mk_and data (negate jformula))
            else data)
      else
        Map.Poly.update frames j ~f:(function
          | Some frame -> Formula.(mk_and frame (negate jformula))
          | None -> assert false)
    in
    let newatoms =
      let jatoms =
        let pos, neg = Formula.atoms_of jformula in
        Set.union pos neg
      in
      Map.Poly.mapi atoms ~f:(fun ~key ~data ->
          if
            (not config.Config.frames.update_only_atoms_j_and_before)
            || Z.Compare.(key <= j)
          then add_atoms data jatoms
          else data)
    in
    (newframes, newatoms)

  (* [pins] fixes variables an outer block has already moved on; they are conjoined to
     every query and never negated.  [on_refute] and [on_subst_lemma] report a refutation
     and a substituted lemma to a caller that drives this search per candidate. *)
  (* [collect]: before each question, [Z3interface.full_major_if_resident_grew]
     (a full major collection when the native part of the resident set has
     grown by its threshold since the last one).  Every question below is
     asked in a context of its own ([Z3interface.check_sat_unsat_core] makes
     one with [Z3.mk_context]), dropped once answered, and released only when
     the collector finalises its handles; the OCaml heap of a solve is small,
     so natural major cycles are rare and the dropped contexts pile up -- the
     closure queries of the U-CHC refinement took a 9 s game to 1.0-1.7 GB
     resident with an OCaml heap of under 10 MB, most of the growth after
     closure questions.  The questions asked are the
     same; only the collector's timing changes. *)
  let solve_qsat ?(collect = false) ?(pins = []) ?(on_refute = fun _ _ _ -> ())
      ?(on_subst_lemma = fun _ _ -> ()) ?(aux_depth = Map.Poly.empty) ~print
      ~config quantifiers f =
    print
    @@ lazy
         (String.concat_map_list ~sep:" " quantifiers ~f:(fun (binder, senv) ->
              Formula.str_of_binder binder
              ^ str_of_sort_env_list Term.str_of_sort senv));
    print @@ lazy "";
    print @@ lazy (Formula.str_of f);
    let vlevel = level_of Z.one quantifiers in
    let names = Set.Poly.singleton "main" in
    let frames =
      Map.Poly.add_exn ~key:(Z.of_int 2) ~data:(Formula.negate f)
        (Map.Poly.singleton Z.one f)
    in
    let atoms0 =
      let pos, neg = Formula.atoms_of f in
      add_atoms Set.Poly.empty (Set.union pos neg)
    in
    let atoms =
      Map.Poly.add_exn ~key:(Z.of_int 2) ~data:atoms0
        (Map.Poly.singleton Z.one atoms0)
    in
    let fenv = (*TODO: generate fenv*) Map.Poly.empty in
    (* At level [max + 2] every atom is fixed by the strategy, so its check
       is unsatisfiable and the search backtracks; a level beyond that means
       the strategy lost atoms it could not evaluate in the model (one neither
       [Mbp.sign] nor the element names decide, e.g. a selector under a
       constructor the model leaves open), and the search would climb for ever
       instead of deciding. *)
    let max_level =
      Map.Poly.fold vlevel ~init:Z.zero ~f:(fun ~key:_ ~data:(l, _) m ->
          Z.max l m)
    in
    (* The lemma the [TermSelection] projection builds, or [None] where it does not
       apply and the caller projects by resolution instead.  When the refuted level is
       the innermost one, every variable left belongs to the refuted player, so that
       player's winning move can be replaced by terms and the whole matrix instantiated
       with them: the instance stays quantifier-free and is implied by the win at level
       [j - 2].  Negating the projected core instead loses the disjunctions of the
       matrix, and where the core carries a divisibility constraint it describes one
       congruence class per refutation. *)
    (* The selection lemmas added so far, by the level of the frame holding them, each
       with its fresh variables; read only with [instantiate_fresh]. *)
    let fresh_lemmas = ref Map.Poly.empty in
    let term_selection_lemma ~print model j core =
      let opp =
        Map.Poly.filter vlevel ~f:(fun (l, _) -> Z.Compare.(l = Z.(j - one)))
      in
      if
        match config.Config.innermost_projection with
        | Config.Resolve -> true
        | Config.TermSelection _ -> false
      then None
      else if Z.Compare.(max_level > j) then None
      else if
        Map.Poly.exists opp ~f:(fun (_, s) ->
            not (Term.is_int_sort s || Term.is_real_sort s))
      then None
        (* A level holding a quotient or remainder variable ([aux_depth], only
           with universally bound quotients) is projected instead.  Such a level
           also holds the dividend, and the selection replaces the quotient by
           [t ediv k] of the dividend's term [t]: the instance then fixes the
           dividend at one point of the model's residue class (for
           [mod v 299993] beside [v <> x], the terms [x + 1], [x + 2], ... one
           per refutation), where the projection in the depth order of
           [aux_depth] eliminates the dividend through the definition and keeps
           no divisibility.  Without the option [aux_depth] is empty and this
           branch is never taken. *)
      else if
        Map.Poly.existsi opp ~f:(fun ~key ~data:_ -> Map.Poly.mem aux_depth key)
      then None
      else
        match
          Option.all
          @@ List.map core ~f:(function
               | Formula.Atom (a, _) -> Some a
               | UnaryOp (Not, Atom (a, _), _) -> Atom.negate a
               | _ -> None)
        with
        | None -> None
        | Some atoms -> (
            let atoms = Set.Poly.of_list atoms in
            (* A witness term for each of the refuted player's variables, chosen
               under the model by the selection of the strategy improvement
               procedure (Farzan and Kincaid, "Linear Arithmetic Satisfiability
               via Strategy Improvement", IJCAI 2016).

               All or nothing: a variable left without a term would stay free in
               the instance below, so where the selection does not apply to every
               one of them the caller projects instead.  That covers a level whose
               variables are not all of one arithmetic sort, and one carrying a
               sort the selection has no case for. *)
            let xs = Map.Poly.to_alist @@ Map.Poly.map opp ~f:snd in
            (* A point [u - eps] or [+oo] is put into the matrix with the refuted
               level's variables left free (fresh below), so the lemma says that
               one value of them wins for every small [eps] at once; the win at
               level [j - 2] only gives a value for each [eps] (for [x = y],
               [forall x. exists y. x = y] holds while no [y] equals [u - eps] for
               every small [eps]).  The two agree when no atom of the matrix
               mentions both a variable the points replace and a variable of the
               refuted level: the atoms over the former are constant near the
               point, so a value winning at one such [eps] wins at all of them.
               Elsewhere, and where a [let] hides which atoms mention what, a
               real term is selected instead. *)
            let points_sound () =
              Formula.is_let_free f
              &&
              let pos, neg = Formula.atoms_of f in
              Set.for_all (Set.union pos neg) ~f:(fun atm ->
                  let fvs = Atom.fvs_of atm in
                  not
                    (List.exists xs ~f:(fun (x, _) -> Set.mem fvs x)
                    && Set.exists fvs ~f:(fun v ->
                           match Map.Poly.find vlevel v with
                           | Some (l, _) -> Z.Compare.(l = j)
                           | None -> false)))
            in
            (* the ends of the cell the points are taken at, one instance per end *)
            let lowers =
              match config.Config.innermost_projection with
              | Config.TermSelection { virtual_end = Config.Lower; _ } -> [ true ]
              | Config.TermSelection { virtual_end = Config.Both; _ } ->
                  [ false; true ]
              | Config.TermSelection { virtual_end = Config.Upper; _ }
              | Config.Resolve ->
                  [ false ]
            in
            match
              if
                List.for_all xs ~f:(fun (_, s) -> Term.is_real_sort s)
                && points_sound ()
              then
                Option.map
                  (Option.all
                  @@ List.map lowers ~f:(fun lower ->
                         StratSynth.Old.select_points ~lower model xs atoms))
                  ~f:(fun ptss -> `Points ptss)
              else
                Option.map
                  (StratSynth.Old.select_terms ~midpoint:(real_midpoint config) model xs atoms) ~f:(fun sub ->
                    `Terms sub)
            with
            | None ->
                print
                @@ lazy
                     "[solve] no witness term for the refuted level; projecting \
                      instead";
                None
            | Some sel -> (
                (match sel with
                | `Terms sub ->
                    if Lazy.force census_enabled then (
                      let depth, divs =
                        Map.Poly.fold sub ~init:(0, 0)
                          ~f:(fun ~key:_ ~data:t (d, n) ->
                            let d', n' = int_div_nesting t in
                            (Int.max d d', n + n'))
                      in
                      census
                        (sprintf "select-terms level=%s vars=%d div_depth=%d divs=%d"
                           (Z.to_string j) (Map.Poly.length sub) depth divs));
                    Map.Poly.iteri sub ~f:(fun ~key:x ~data:t ->
                        print
                        @@ lazy
                             (sprintf "[solve] %s := %s" (Ident.name_of_tvar x)
                                (Term.str_of t)))
                | `Points ptss ->
                    census
                      (sprintf "points level=%s ends=%d" (Z.to_string j)
                         (List.length ptss));
                    List.iter ptss ~f:(fun pts ->
                        List.iter pts ~f:(fun (x, p) ->
                            print
                            @@ lazy
                                 (sprintf "[solve] %s := %s"
                                    (Ident.name_of_tvar x)
                                    (StratSynth.Old.str_of_point p)))));
            (* the level being refuted keeps its own variables, fresh so that the instance
               constrains no earlier choice *)
            let mk_fresh () =
              Map.Poly.filter_mapi vlevel ~f:(fun ~key:_ ~data:(l, s) ->
                  if Z.Compare.(l = j) then
                    Some (Term.mk_var (Ident.mk_fresh_tvar ()) s)
                  else None)
            in
            let base = if Z.is_odd j then f else Formula.negate f in
            match
              match sel with
              | `Terms sub ->
                  let fresh = mk_fresh () in
                  Some
                    ( Formula.subst (Map.force_merge sub fresh) base,
                      Map.Poly.data fresh )
              | `Points ptss ->
                  (* put in after the renaming, so that a point's term keeps the
                     refuted level's variables, as a selected term does.  Each end
                     gets its own copy of them: the win gives a value of them per
                     value of the points' variables, not one for both ends *)
                  Option.map
                    (Option.all
                    @@ List.map ptss ~f:(fun pts ->
                           let fresh = mk_fresh () in
                           Option.map
                             (StratSynth.Old.subst_points pts
                                (Formula.subst fresh base))
                             ~f:(fun inst -> (inst, Map.Poly.data fresh))))
                    ~f:(fun l ->
                      let insts, freshs = List.unzip l in
                      (Formula.and_of insts, List.concat freshs))
            with
            | None -> None
            | Some (instance, fresh) ->
            let lemma =
              Evaluator.simplify @@ Normalizer.normalize instance
            in
            print
            @@ lazy
                 (sprintf "[solve] subst lemma @ %s: %s"
                    (Z.to_string Z.(j - of_int 2))
                    (Formula.str_of lemma));
            if
              match config.Config.innermost_projection with
              | Config.TermSelection { instantiate_fresh; _ } -> instantiate_fresh
              | Config.Resolve -> false
            then
              fresh_lemmas :=
                Map.Poly.add_multi !fresh_lemmas
                  ~key:Z.(j - of_int 2)
                  ~data:
                    ( List.map fresh ~f:(fun t ->
                          fst @@ Term.let_var t),
                      lemma );
            Some (lemma, Z.(j - of_int 2))))
    in
    (* The model the search resumes with at level [j] after a lemma: empty
       ([Reset]), so that level [j] proposes every earlier level's values afresh; or
       ([Keep_outer_levels]) the latest model restricted to the variables of levels below
       [j], so that the search stays in the subgame those values opened until it is
       decided.  Variables of level [j] and deeper get no value: an atom mentioning one
       is left out of the strategy computed on resuming.  Or ([Entry_model]) the whole
       model level [j] was last entered with: [entries] maps a level [i] to the model of
       the last satisfiable check at level [i - 1] (empty for level 1).  An entry for a
       level deeper than [j] is stale after the return, but it is not read before it is
       overwritten: the search reaches level [i] again only through a satisfiable check
       at [i - 1], which writes the entry of [i]. *)
    let resume_model entries (model, filled) j =
      match config.Config.frames.model_after_lemma with
      | Config.Reset ->
          (* act census: [Entry_model] would resume with a non-empty model here
             ([entries] is kept under the census only, and read only here) *)
          if
            Common.ActCensus.on ()
            && Option.exists (Map.Poly.find entries j) ~f:(fun (m, _) ->
                   not (Map.Poly.is_empty m))
          then Common.ActCensus.note "mucyc_qsat.resume.entry_model";
          (Map.Poly.empty, Set.Poly.empty)
      | Config.Keep_outer_levels ->
          let kept =
            Map.Poly.filter_keys model ~f:(fun x ->
                match Map.Poly.find vlevel x with
                | Some (l, _) -> Z.Compare.(l < j)
                | None -> false)
          in
          if not (Map.Poly.is_empty kept) then
            census
              (sprintf "backjump level=%s kept=%d" (Z.to_string j)
                 (Map.Poly.length kept));
          (kept, filled)
      | Config.Entry_model ->
          let resumed, filled =
            Option.value ~default:(Map.Poly.empty, Set.Poly.empty)
            @@ Map.Poly.find entries j
          in
          print
          @@ lazy
               (sprintf "[solve] resume @ %s with the model it was entered with%s"
                  (Z.to_string j)
                  (if Map.Poly.is_empty resumed then " (none)" else ""));
          (resumed, filled)
    in
    let rec loop entries (model, filled) j frames atoms names =
      if Z.Compare.(j > Z.(max_level + of_int 2)) then
        failwith
          "MuCyc's QSAT solver: the strategy could not fix every atom (an \
           atom the model does not evaluate, e.g. an equality between \
           elements of an uninterpreted sort), so the search cannot decide";
      let frame_j = Map.Poly.find_exn frames j in
      print
      @@ lazy
           (sprintf "\n[solve] current frame @ %s: %s" (Z.to_string j)
              (Formula.str_of frame_j));
      (* [filled]: the variables [model] holds a default value for because the
         solver's model gave them none *)
      let strat_j =
        let atoms_j = Map.Poly.find_exn atoms j in
        if
          config.Config.frames.strategy_on_partial_model
          && not (Set.is_empty filled)
        then (
          (* with COAR_MUCYC_PHASE_TIME set, counts the strategies computed
             without the defaults; observation only *)
          Common.PhaseTime.event "qsat-strategy-partial";
          let strat =
            strategy ~print
              (Map.Poly.filter_keys model ~f:(fun x -> not (Set.mem filled x)))
              j atoms_j vlevel
          in
          (* With COAR_MUCYC_PHASE_TIME set, also signs the atoms under the
             defaulted model and counts, once per atom the defaults alone
             signed, [qsat-strategy-partial-dropped], and once per strategy
             that lost at least one, [qsat-strategy-partial-changed].
             Observation only: the extra signing runs only when the account
             is on, and its result is not used. *)
          (if !Common.PhaseTime.on then
             let dropped =
               Set.length
                 (Set.diff (strategy ~print:(fun _ -> ()) model j atoms_j vlevel) strat)
             in
             if dropped > 0 then (
               Common.PhaseTime.event "qsat-strategy-partial-changed";
               for _ = 1 to dropped do
                 Common.PhaseTime.event "qsat-strategy-partial-dropped"
               done));
          strat)
        else strategy ~print model j atoms_j vlevel
      in
      print
      @@ lazy
           (sprintf "[solve] strategy @ %s: %s" (Z.to_string j)
              (String.concat_map_set ~sep:", " ~f:Formula.str_of strat_j));
      let labelled =
        List.mapi (Set.to_list strat_j) ~f:(fun i fml ->
            (sprintf "|#S_%s|" (string_of_int i), fml))
      in
      (* [pinned]: integer variables a lower and an upper bound among the
         strategy atoms fix to one value, with that value and the labels of
         the two atoms.  Empty unless [qsat_pin_bound_pairs] is on. *)
      let pinned =
        if not config.Config.qsat_pin_bound_pairs then []
        else
          (* [Some (x, `Lower v)] for an atom equivalent to [x >= v],
             [Some (x, `Upper v)] for [x <= v]; [None] otherwise *)
          let bound_of fml =
            match fml with
            | Formula.Atom
                ( Atom.App
                    ( Predicate.Psym ((T_int.Geq | T_int.Leq) as op),
                      [ l; r ],
                      _ ),
                  _ )
              when Term.is_int_sort (Term.sort_of l) -> (
                match
                  Normalizer.linear_int_monomials_of (Value.Int Z.one)
                    (T_int.mk_sub l r)
                with
                | exception exn_ when not (Common.Timer.is_async exn_) -> None
                | monomials -> (
                    let k =
                      match Map.Poly.find monomials None with
                      | Some c -> Value.int_of c
                      | None -> Z.zero
                    in
                    match Map.Poly.to_alist (Map.Poly.remove monomials None) with
                    | [ (Some (Term.Var (x, _, _)), c) ] -> (
                        (* c * x + k op 0 *)
                        let c = Value.int_of c in
                        match op with
                        | T_int.Geq when Z.equal c Z.one -> Some (x, `Lower (Z.neg k))
                        | T_int.Geq when Z.equal c Z.minus_one -> Some (x, `Upper k)
                        | T_int.Leq when Z.equal c Z.one -> Some (x, `Upper (Z.neg k))
                        | T_int.Leq when Z.equal c Z.minus_one -> Some (x, `Lower k)
                        | _ -> None)
                    | _ -> None))
            | _ -> None
          in
          let bounds =
            List.filter_map labelled ~f:(fun (name, fml) ->
                Option.map (bound_of fml) ~f:(fun (x, b) -> (x, (b, name))))
          in
          List.filter_map
            (Map.Poly.to_alist (Map.Poly.of_alist_multi bounds))
            ~f:(fun (x, bs) ->
              List.find_map bs ~f:(function
                | `Lower v, lo ->
                    List.find_map bs ~f:(function
                      | `Upper w, hi when Z.equal v w -> Some (x, v, [ lo; hi ])
                      | _ -> None)
                | _ -> None))
      in
      let main =
        let main = Formula.and_of (frame_j :: pins) in
        if List.is_empty pinned then main
        else (
          print
          @@ lazy
               (sprintf "[solve] pinned by bound pairs @ %s: %s"
                  (Z.to_string j)
                  (String.concat_map_list ~sep:", " pinned
                     ~f:(fun (x, v, _) ->
                       sprintf "%s = %s" (Ident.name_of_tvar x) (Z.to_string v))));
          (* with the phase-time account on, one [qsat-bound-pair-pinned]
             per variable substituted; observation only *)
          List.iter pinned ~f:(fun _ ->
              Common.PhaseTime.event "qsat-bound-pair-pinned");
          Formula.subst
            (Map.Poly.of_alist_exn
               (List.map pinned ~f:(fun (x, v, _) -> (x, T_int.mk_int v))))
            main)
      in
      let pvar_clause_map, names =
        List.fold labelled
          ~init:(Map.Poly.singleton "main" main, names)
          ~f:(fun (map, names) (name, fml) ->
            (Map.Poly.add_exn map ~key:name ~data:fml, Set.add names name))
      in
      if collect then Z3Smt.Z3interface.full_major_if_resident_grew ();
      match
        Z3Smt.Z3interface.check_sat_unsat_core ~id:None fenv pvar_clause_map
      with
      | `Unsat core ->
          if Z.Compare.(j = Z.one) then UNSAT
          else if Z.Compare.(j = Z.of_int 2) then SAT
          else
            (* the core was refuted with the pinned variables substituted;
               with their bound pairs added it is refuted by the original
               main formula *)
            let core =
              core
              @ List.filter
                  (List.concat_map pinned ~f:(fun (_, _, names) -> names))
                  ~f:(fun name -> not (List.mem core name ~equal:String.equal))
            in
            let core =
              List.filter_opt
              @@ List.map core ~f:(function
                   | "main" -> None
                   | v -> Map.Poly.find pvar_clause_map v)
            in
            print
            @@ lazy
                 (sprintf "[solve] unsat core: %s"
                 @@ String.concat_map_list ~sep:", " ~f:Formula.str_of core);
            print @@ lazy (sprintf "[solve] model: %s" (TermSubst.str_of model));
            on_refute j model core;
            (match term_selection_lemma ~print model j core with
            | Some (lemma, j_sel) ->
                census_frame_kept model ~refuted:j ~ret:j_sel ~matrix:f frames
                  (lazy (Formula.negate lemma));
                let frames =
                  Map.Poly.update frames j_sel ~f:(function
                    | Some frame -> Formula.mk_and frame lemma
                    | None -> assert false)
                in
                let atoms =
                  let lemma_atoms =
                    let pos, neg = Formula.atoms_of lemma in
                    Set.filter (Set.union pos neg) ~f:(fun atm ->
                        Set.for_all (Atom.fvs_of atm) ~f:(Map.Poly.mem vlevel))
                  in
                  Map.Poly.mapi atoms ~f:(fun ~key ~data ->
                      if
                        (not config.Config.frames.update_only_atoms_j_and_before)
                        || Z.Compare.(key <= j_sel)
                      then add_atoms data lemma_atoms
                      else data)
                in
                on_subst_lemma j_sel lemma;
                loop entries
                  (resume_model entries (model, filled) j_sel)
                  j_sel frames atoms names
            | None ->
                let refuted = j in
                let jformula, j =
                  mbp ~aux_depth ~print ~config model j vlevel
                    (Set.Poly.of_list core)
                in
                let jformula =
                  Evaluator.simplify @@ Normalizer.normalize jformula
                in
                census_frame_kept model ~refuted ~ret:j ~matrix:f frames
                  (lazy jformula);
                print
                @@ lazy
                     (sprintf "[solve] jformula: %s @ %s"
                        (Formula.str_of jformula) (Z.to_string j));
                let frames, atoms =
                  update_frames ~config frames atoms j jformula
                in
                loop entries
                  (resume_model entries (model, filled) j)
                  j frames atoms names)
      | `Sat model ->
          let model, filled =
            let model =
              let model = Map.Poly.of_alist_exn @@ remove_dontcare model in
              (* a pinned variable takes its pinned value, the only one its
                 bound pair allows, also where the model leaves it out *)
              let model =
                List.fold pinned ~init:model ~f:(fun model (x, v, _) ->
                    if Map.Poly.mem model x then model
                    else Map.Poly.set model ~key:x ~data:(T_int.mk_int v))
              in
              (* a function the model reader lists without a value (a solver
                 helper, an array read through an auxiliary function) is no
                 use to a substitution; an element of an uninterpreted sort has
                 no literal to evaluate to, so it stays the model's term *)
              let model =
                Map.Poly.filter model ~f:(fun t ->
                    not @@ Sort.is_arrow @@ Term.sort_of t)
              in
              (* the theory's canonicalisation is asked entry by entry, and an
                 entry it cannot evaluate (an uninterpreted element, alone or
                 inside a tuple) stays the model's term *)
              Map.Poly.filter_mapi model ~f:(fun ~key ~data ->
                  let single = Map.Poly.singleton key data in
                  match A.let_sort names single with
                  | m -> Map.Poly.find m key
                  | exception exn_ when not (Common.Timer.is_async exn_) ->
                      if Set.mem names (Ident.name_of_tvar key) then None
                      else Some data)
            in
            (* With COAR_MUCYC_PHASE_TIME set, a census of the variables
               given a default value here because the solver's model gives
               them none: [qsat-fill-in-query] those the query mentions (Z3's
               relevancy left them unvalued: a projection or strategy reading
               their value reads an arbitrary one), [qsat-fill-not-in-query]
               the others.  Observation only. *)
            let query_fvs =
              lazy
                (Set.Poly.union_list
                   (List.map ~f:Formula.fvs_of
                      (frame_j :: pins @ Set.to_list strat_j)))
            in
            Map.Poly.fold vlevel ~init:(model, Set.Poly.empty)
              ~f:(fun ~key ~data:(_, sort) (model, filled) ->
                match Map.Poly.find model key with
                | Some _ -> (model, filled)
                | None ->
                    Common.PhaseTime.event
                      (if Set.mem (Lazy.force query_fvs) key then
                         "qsat-fill-in-query"
                       else "qsat-fill-not-in-query");
                    ( Map.Poly.add_exn model ~key ~data:(Term.mk_dummy sort),
                      Set.add filled key ))
          in
          print
          @@ lazy (sprintf "[solve] new model: %s" (TermSubst.str_of model));
          let frames =
            Map.Poly.update frames (Z.succ j) ~f:(function
              | Some frame -> frame
              | None ->
                  if config.Config.frames.reuse_prev_frame then
                    Map.Poly.find_exn frames (Z.pred j)
                  else if Z.is_odd (Z.succ j) then f
                  else Formula.negate f)
          in
          let atoms =
            Map.Poly.update atoms (Z.succ j) ~f:(function
              | Some atoms -> atoms
              | None ->
                  if config.Config.frames.update_only_atoms_j_and_before then atoms0
                  else Map.Poly.find_exn atoms j)
          in
          let atoms =
            if
              match config.Config.innermost_projection with
              | Config.TermSelection { instantiate_fresh; _ } -> not instantiate_fresh
              | Config.Resolve -> true
            then atoms
            else
              (* each selection lemma of this frame holds at the model; the literals
                 of its atoms there imply it, so terms selected for its fresh
                 variables against them give an instance the model satisfies, over
                 quantified variables only *)
              let inst_atoms =
                List.fold
                  (Option.value ~default:[] @@ Map.Poly.find !fresh_lemmas j)
                  ~init:Set.Poly.empty ~f:(fun acc (ys, lemma) ->
                    let cube =
                      let pos, neg = Formula.atoms_of lemma in
                      Set.Poly.filter_map (Set.union pos neg) ~f:(fun atm ->
                          match Mbp.sign ~print model atm with
                          | Formula.Atom (a, _) -> Some a
                          | UnaryOp (Not, Atom (a, _), _) -> Atom.negate a
                          | _ -> None
                          | exception exn_ when not (Common.Timer.is_async exn_)
                            ->
                              None)
                    in
                    match
                      StratSynth.Old.select_terms ~midpoint:(real_midpoint config) model ys cube
                    with
                    | None -> acc
                    | Some sub ->
                        let inst =
                          Evaluator.simplify @@ Normalizer.normalize
                          @@ Formula.subst sub lemma
                        in
                        let pos, neg = Formula.atoms_of inst in
                        Set.union acc
                        @@ Set.filter (Set.union pos neg) ~f:(fun atm ->
                               Set.for_all (Atom.fvs_of atm)
                                 ~f:(Map.Poly.mem vlevel)))
              in
              if Set.is_empty inst_atoms then atoms
              else
                let atoms' =
                  Map.Poly.mapi atoms ~f:(fun ~key ~data ->
                      if
                        (not config.Config.frames.update_only_atoms_j_and_before)
                        || Z.Compare.(key <= Z.succ j)
                      then add_atoms data inst_atoms
                      else data)
                in
                (if Lazy.force census_enabled then
                   let size m =
                     Map.Poly.fold m ~init:0 ~f:(fun ~key:_ ~data n ->
                         n + Set.length data)
                   in
                   let added = size atoms' - size atoms in
                   if added > 0 then
                     census
                       (sprintf "fresh level=%s added=%d" (Z.to_string j)
                          added));
                atoms'
          in
          let entries =
            match config.Config.frames.model_after_lemma with
            | Config.Entry_model ->
                Map.Poly.set entries ~key:(Z.succ j) ~data:(model, filled)
            | Config.Reset | Config.Keep_outer_levels ->
                (* kept under the act census only, for its report in
                   [resume_model]; never read otherwise *)
                if Common.ActCensus.on () then
                  Map.Poly.set entries ~key:(Z.succ j) ~data:(model, filled)
                else entries
          in
          loop entries (model, filled) (Z.succ j) frames atoms names
      | `Unknown reason -> raise (Undecided reason)
      | `Timeout -> raise Common.Timer.Timeout
    in
    loop Map.Poly.empty (Map.Poly.empty, Set.Poly.empty) Z.one frames atoms names

  (* Abstraction refinement over the outermost block of a prefix
     exists X1. forall X2. exists X3. ...  A candidate for X1 has to satisfy every instance
     collected so far, and is then checked by a fresh game with X1 fixed, so the check
     never carries the lemmas learned for another candidate; a refutation at level 3 gives
     the opponent's winning move for X2, whatever the depth of the prefix, and the matrix
     instantiated with it becomes the next instance.  Substituting any term for X2 is
     sound, since the universal implies each of its instances, so the choice of term
     decides only whether the loop terminates. *)
  let solve_fwd ?(collect = false) ?aux_depth ~print ~config quantifiers f =
    let vlevel = level_of Z.one quantifiers in
    let at l =
      Map.Poly.filter vlevel ~f:(fun (l', _) -> Z.Compare.(l' = Z.of_int l))
    in
    let xs = at 1 and ys = at 2 in
    let fresh_of vs =
      Map.Poly.map vs ~f:(fun (_, s) -> Term.mk_var (Ident.mk_fresh_tvar ()) s)
    in
    let max_level =
      Map.Poly.fold vlevel ~init:Z.zero ~f:(fun ~key:_ ~data:(l, _) m ->
          Z.max l m)
    in
    (* An instance carries a copy of every block below the opponent's, and those copies
       keep the quantifier of the block they came from: the deeper blocks still alternate,
       so leaving them free would read a universal as existential and let a candidate
       survive that no strategy can defend.  Innermost first, so the fold nests them in
       prefix order. *)
    let fresh_blocks_below () =
      let rec go l acc =
        if Z.Compare.(l > max_level) then acc
        else
          let vs =
            Map.Poly.filter vlevel ~f:(fun (l', _) -> Z.Compare.(l' = l))
          in
          let sub, senv =
            Map.Poly.fold vs ~init:(Map.Poly.empty, [])
              ~f:(fun ~key ~data:(_, s) (sub, senv) ->
                let x = Ident.mk_fresh_tvar () in
                ( Map.Poly.set sub ~key ~data:(Term.mk_var x s),
                  (x, s) :: senv ))
          in
          go (Z.succ l) ((l, sub, senv) :: acc)
      in
      go (Z.of_int 3) []
    in
    let close_below sub_ys f =
      let blocks = fresh_blocks_below () in
      let sub =
        List.fold blocks ~init:sub_ys ~f:(fun acc (_, sub, _) ->
            Map.force_merge acc sub)
      in
      (* the last block needs no quantifier when it is existential: a free variable in the
         candidate query is read existentially anyway and nothing universal is nested
         inside it, while binding it makes that query quantified, which costs a
         three-level prefix a factor of hundreds *)
      List.fold blocks ~init:(Formula.subst sub f)
        ~f:(fun body (l, _, senv) ->
          if List.is_empty senv then body
          else if Z.Compare.(l = max_level) && Z.is_odd l then body
          else if Z.is_odd l then Formula.mk_exists senv body
          else Formula.mk_forall senv body)
    in
    let rec loop insts =
      let main = Formula.and_of insts in
      if collect then Z3Smt.Z3interface.full_major_if_resident_grew ();
      match
        Z3Smt.Z3interface.check_sat_unsat_core ~id:None Map.Poly.empty
          (Map.Poly.singleton "main" main)
      with
      | `Unsat _ -> UNSAT
      | `Sat model ->
          let model =
            A.let_sort (Set.Poly.singleton "main")
            @@ Map.Poly.of_alist_exn @@ remove_dontcare model
          in
          let pins =
            Map.Poly.fold xs ~init:[] ~f:(fun ~key:x ~data:(_, s) acc ->
                let t =
                  match Map.Poly.find model x with
                  | Some t -> t
                  | None -> Term.mk_dummy s
                in
                Formula.eq (Term.mk_var x s) t :: acc)
          in
          print
          @@ lazy
               (sprintf "[fwd] candidate: %s"
                  (String.concat_map_list ~sep:", " ~f:Formula.str_of pins));
          let last = ref None in
          let on_refute j m core =
            if Z.Compare.(j = Z.of_int 3) then last := Some (m, core)
          in
          (match
             solve_qsat ~collect ~pins ~on_refute ?aux_depth ~print ~config
               quantifiers f
           with
          | SAT -> SAT
          | UNSAT ->
              let sub =
                match !last with
                | None -> fresh_of ys
                | Some (m, core) ->
                    let atoms =
                      Set.Poly.of_list
                      @@ List.filter_map core ~f:(function
                           | Formula.Atom (a, _) -> Some a
                           | UnaryOp (Not, Atom (a, _), _) -> Atom.negate a
                           | _ -> None)
                    in
                    fst
                    @@ Map.Poly.fold ys ~init:(Map.Poly.empty, atoms)
                         ~f:(fun ~key:y ~data:(_, s) (sub, atoms) ->
                           (* where the selection does not apply, a fresh variable:
                              the instance is closed below, so a variable without a
                              term costs generality rather than sense *)
                           let t =
                             match
                               StratSynth.Old.select_terms ~midpoint:(real_midpoint config) m [ (y, s) ] atoms
                             with
                             | Some sub' -> (
                                 match Map.Poly.find sub' y with
                                 | Some t -> t
                                 | None -> Term.mk_var (Ident.mk_fresh_tvar ()) s)
                             | None -> Term.mk_var (Ident.mk_fresh_tvar ()) s
                           in
                           let one = Map.Poly.singleton y t in
                           ( Map.Poly.set
                               (Map.Poly.map sub ~f:(Term.subst one))
                               ~key:y ~data:t,
                             Set.Poly.map atoms ~f:(fun atm ->
                                 Normalizer.normalize_atom @@ Atom.subst one atm)
                           ))
              in
              let inst =
                Evaluator.simplify @@ Normalizer.normalize @@ close_below sub f
              in
              (* with no move to generalize, the instance holds of the candidate that has
                 just lost, so it alone would let the next round propose that candidate
                 again; excluding it keeps every round a step, and is sound because the
                 candidate has no winning strategy *)
              let extra =
                match !last with
                | None -> [ Formula.negate @@ Formula.and_of pins ]
                | Some _ -> []
              in
              print
              @@ lazy (sprintf "[fwd] instance: %s" (Formula.str_of inst));
              loop ((inst :: extra) @ insts))
      | `Unknown reason -> raise (Undecided reason)
      | `Timeout -> raise Common.Timer.Timeout
    in
    loop []

  let solve ?(collect = false) ?aux_depth ~print ~config quantifiers f =
    let vlevel = level_of Z.one quantifiers in
    let levels = Set.Poly.of_list @@ List.map (Map.Poly.data vlevel) ~f:fst in
    if
      config.Config.frames.forward
      && Set.mem levels Z.one
      && Set.mem levels (Z.of_int 3)
      (* two levels would make the instance the whole matrix with no opponent move to
         generalize, which is what the substituted lemma already does, and with no variable
         at the outermost level there is no candidate to refine, so every round would pin
         nothing and repeat the same game *)
    then solve_fwd ~collect ?aux_depth ~print ~config quantifiers f
    else solve_qsat ~collect ?aux_depth ~print ~config quantifiers f
end
