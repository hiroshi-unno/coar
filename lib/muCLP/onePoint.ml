(* The one-point rule on the quantifiers of a muCLP problem.

   For an integer variable [x] bound by a universal whose body has a disjunct
   [l <> r] (or [not (l = r)]) that solves as [x = e], with [x] at coefficient
   1 or -1 and [e] free of [x],

     forall x. (l <> r) \/ phi   <=>   phi[e/x]

   and dually, for an existential whose body has a conjunct [l = r] solving as
   [x = e],

     exists x. (l = r) /\ phi    <=>   phi[e/x].

   Both are equivalences of first-order logic over the integers that hold at
   every interpretation of the predicate variables (an [e] with coefficient
   +-1 is an integer whenever its free variables are), so replacing a body by
   the rewritten one leaves each predicate's body operator, and hence every
   least and greatest fixpoint and the query's validity, unchanged.

   Why it is wanted.  The transition-system translation writes a deterministic
   update [x' = x + 1] as [forall x'. x' <> x + 1 \/ P(.., x', ..)].  A
   validity checker that unfolds the body into clauses removes such a
   variable by its own equality elimination, but a strategy-based solver reads
   every universal of a least-fixpoint body as an opponent's decision and
   Skolemises it into an unknown function it then has to synthesise and
   refine, although the function is determined.

   With [~real:true] the rule is also applied to a bound variable of sort
   [Real], but only to an equation that is literally [x = e] or [e = x] with
   [e] free of [x] (no linear solving; [formula_gen ~real:true],
   [problem_with_real]):

     forall x. x <> e \/ phi   <=>   phi[e/x],   exists x. x = e /\ phi  <=>  phi[e/x].

   This is the one-point rule of first-order logic with equality and holds in
   every structure, whatever the sort (the term [e] denotes an element of
   [x]'s domain at every valuation of its free variables), so it too leaves
   every fixpoint unchanged.  It is off by default: the muCLP optimizer, which
   shares this module, has not been measured with it.

   With [~linear_real:true] as well, a real equation is also read when [x]
   occurs in it once, under [+], [-] and unary [-] only
   ([Evaluator.isolate_target]): [y - x = 0] is [y = x], [s + x = t] is
   [x = t - s].  Its coefficient is then 1 or -1, so it is solved without
   division and the result is [x = e] in every model of the reals; the
   one-point rule above then applies unchanged.  Why: the SMT-LIB reader
   normalises an equation [y = x] between two variables to [0 = y - x], so a
   game written as universally quantified Horn clauses reaches this module
   with every move [y_j = x_j] in that form, which the literal reading misses
   (each such coordinate stays a quantified choice a strategy-based solver
   Skolemises), while the same game written as a fixpoint problem keeps the
   literal form.  Off by default ([formula_gen], [problem_split]): on the
   fixpoint-problem form it also removes a variable a sum constraint fixes,
   which changes the questions a solver is asked there.  With
   [~linear_real_atomic:true] as well, such an equation is read only when
   its solution is a single variable or a constant
   ([OnePointRule.Isolated_atomic]): the moves [y - x = 0] are still read,
   and a sum constraint [x1 + .. + xn = 1] is kept as a constraint instead
   of putting [1 - x2 - .. - xn] into every predicate argument [x1] stood
   in.  Equally exact (a restriction of the rule above).

   With [~split:true] ([problem_split], read by the muCLP optimizer's
   [one_point_split]) three more equivalences are used, each of which holds
   in every structure in which [<] is a strict total order on the sort of
   its operands (the integers and the reals of SMT-LIB):

   (S1) [a < b \/ b < a] is [a <> b].  Two disjuncts of a universal's body
        that are [a < b] and [b < a] (each written with [<] or [>]) are read
        together as the disequation [a <> b] for the one-point rule above, and
        both are removed when it fires.  (Trichotomy: exactly one of [a < b],
        [a = b], [b < a] holds.)

   (S2) distribution of a universal over a conjunct, with miniscoping:
          forall X. F \/ R \/ (C1 /\ .. /\ Ck)
            <=>  F \/ ((forall X. R \/ C1) /\ .. /\ (forall X. R \/ Ck))
        where no variable of [X] is free in [F] ([F], [R] are disjunctions of
        parts).  [\/] distributes over [/\], [forall] commutes with [/\],
        and [forall X. F \/ phi <=> F \/ forall X. phi] when [X] is not free
        in [F].

   (S3) dually, distribution of an existential over a disjunct:
          exists X. F /\ R /\ (D1 \/ .. \/ Dk)
            <=>  F /\ ((exists X. R /\ D1) \/ .. \/ (exists X. R /\ Dk)).

   (S2) and (S3) are applied to a block only when every [Ci] ([Di]) has a
   part the one-point rule (with (S1)) fixes one of [X] by, so that each
   copy loses a bound variable at once: the copies multiply [R] by [k], and
   this guard is what keeps the growth to one level per bound variable
   removed.  Copies keep the block's bound names; each copy is a scope of
   its own, so nothing is captured (a consumer that needs globally distinct
   binders alpha-converts first, as MuStrat does).

   (S3') the guard read through one more level, recursively: an operand
   [Ci] ([Di]) is also accepted when one of its parts is itself a
   conjunction (disjunction) of at least two operands that are each
   accepted, so that its copy is distributed again over that part.  The
   operand's copy then goes through a chain of distributions, each on a
   strict subformula of the one before, and every copy at the end of the
   chain has a part the guard read as fixing a bound variable, so the
   guard's bound holds per leaf as it did per copy.  Exact: only (S2)
   and (S3) are applied.  Why: a game generator (issy's encoding of the
   GenSys games) writes a player's move beside a "stay" alternative as
     exists z. ((D1 \/ .. \/ Dk) /\ A z) \/ (E /\ B z)
   with every [Di] and [E] a group of equations fixing [z]; the first
   operand's equations sit one disjunction deeper, so the plain guard
   declined and a strategy-based solver Skolemised every coordinate (on
   ASE 2023 Cinderella at capacity 2, no answer in 600 s, against an
   answer in 7 s with the block split by hand).  [nested_count] counts the
   distributions only this reading accepted.

   (S5) factoring, tried first on the operand (S2)/(S3) would distribute:
   the parts [L] common to every [Ci] are taken out,
          F \/ R \/ ((L \/ C1') /\ .. /\ (L \/ Ck'))
            <=>  F \/ R \/ L \/ (C1' /\ .. /\ Ck')
   (distributivity; dually [(L /\ D1') \/ .. \/ (L /\ Dk')] is
   [L /\ (D1' \/ .. \/ Dk')] under an existential), when a part of [L],
   alone or paired by (S1) with a part of the block, fixes one of [X].  The
   block is then rewritten again from the one-point rule, which removes
   that variable without copying anything.  Why: a transition system's
   guards reach this step in conjunctive normal form, every clause
   repeating the update of the same next-state variables, so the guard of
   (S2) held in every clause through the shared update and the
   distribution made one copy of the continuation per clause, each
   removing the same variables (on a TermCOMP T2 input, a strategy check of
   3,898 formulas where the rewrite without (S1)-(S3) gave about 120).
   (S2)/(S3) still apply when the operands left after (S5) each fix a
   variable of their own, as an opponent's distinct moves do.

   (S6) grouping, with (S5), when (S2)/(S3) do distribute: the operands are
   grouped by the parts that fix a variable in each (the parts
   [find_fixed] returns), and a group [(L \/ C1') /\ .. /\ (L \/ Cm')]
   becomes the one operand [L \/ (C1' /\ .. /\ Cm')] (dually under an
   existential; [L] alone when a member was only [L]), so the distribution
   makes one copy per group instead of one per operand.  Exact
   (distributivity).  Why: the conjunctive normal form of a transition
   system's guards has one clause per combination of guard literals, so
   hundreds of clauses carry the updates of a few transitions (on a TermCOMP
   T2 input, 511 clauses of one block, half of them repeating one
   update); copying the continuation once per clause made a strategy check
   of thousands of formulas.

   (S7) (S5) and (S6) run only when some copy the distribution would make
   keeps a bound variable after its own eliminations.  Why: what multiplies
   is the quantified copy, each one a quantified subformula of its own for
   the solver downstream; a closed copy is one clause [Ci' \/ R], and the
   clauses together are the conjunctive normal form a strategy reads clause
   by clause, which the factored [L \/ R \/ (C1' /\ .. /\ Ck')] collapses
   into one choice (on a TermCOMP T2 input whose dozen clauses all repeat
   the update of the block's two variables, the factored form left the
   solver without an answer where the distribution answered in seconds).

   (S8) the reading of the split path.  Under [~linear_real_atomic] the
   blocks [split_block] rewrites also read a real equation whose solution
   is a translation [y + c] (one variable at coefficient 1 plus a
   constant; [OnePointRule.Isolated_translation]): [v' = v + 1] fixes
   [v'] at [v + 1].  A sum constraint ([x1 + x2 = 1], solution
   [1 - x2]) and a scaled solution ([z = 2 * x]) are still kept.  Exact:
   a restriction of the [~linear_real] reading, which is exact.  Why: a
   game generator (issy's encoding of the GenSys games) writes a move as
   one translated coordinate beside unchanged ones, (S3') and (S5) then
   removed the unchanged coordinates (atomic equations) and left the moving
   ones existential over a disjunction of the translation equations, which
   a strategy-based solver Skolemises (two GenSys inputs went from seconds
   to minutes); a translation substitutes one variable per argument, not
   the compound sums the atomic restriction keeps out.  The rewrite without
   [~split:true] keeps [OnePointRule.Isolated_atomic].

   Why it is wanted.  A game whose positions are reals and whose opponent
   chooses among finitely many moves is written, by the reachability-game
   generator, as [forall y. (y <> m1(x) /\ .. /\ y <> mk(x)) \/ psi(y)]
   with each [y_j <> e] spelled [y_j < e \/ e < y_j], and the player's own
   move as [exists z. (D1 \/ .. \/ Dk) /\ A z] with [Di] fixing some [z_j]
   by an equation.  Read as written, every [y] and [z] is a decision a
   strategy-based solver Skolemises and refines; after (S1)-(S3) and the
   one-point rule the opponent's choice is the finite conjunction
   [psi(m1(x)) /\ .. /\ psi(mk(x))] and the player's moves keep only the
   coordinates they really choose.

   CONTRACT.  [formula phi] is equivalent to [phi]; it removes only bound
   variables of sort [Int] (and, with [~real:true], of sort [Real] fixed by a
   literal equation, or with [~linear_real:true] too by an equation in which
   it has coefficient 1 or -1), keeps every other binder where it was, and
   substitutes with [Formula.subst], which is capture-avoiding.  It
   terminates: each rewrite removes one bound variable.  [problem m] applies
   [formula] to every predicate body and to the query.  [count] is the number
   of variables removed in this process so far (read by a census only).
   [formula_gen ~real ~split:true phi] is equivalent to [phi] as well (S1-S3,
   S5 and S6 are equivalences, S7 only chooses between them); it removes bound variables only by the
   one-point rule, and terminates because every (S2)/(S3) step is followed in
   each copy, and every (S5) step in the block, by at least one elimination
   or (S3') by a further distribution on a strict subformula of the copied
   operand, so the number of such steps on a path is at most the block's
   size.
   [split_count] counts (S2)/(S3) steps, [factor_count] (S5) steps,
   [group_count] the (S2)/(S3) steps (S6) regrouped and [nested_count] the
   (S2)/(S3) steps only (S3') accepted.
   With [~split:true ~linear_real:true ~linear_real_atomic:true] a real
   variable is also removed by an equation that solves it as [y + c] or a
   constant (S8), and never by one whose solution has two or more
   variables or a coefficient other than 1.
   [formula_gen ~split:false] is exactly the rewrite without S1-S8. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

let count = Atomic.make 0
let split_count = Atomic.make 0 (* global-ok: a process-wide census counter *)
let factor_count = Atomic.make 0 (* global-ok: a process-wide census counter *)
let group_count = Atomic.make 0 (* global-ok: a process-wide census counter *)
let nested_count = Atomic.make 0 (* global-ok: a process-wide census counter *)

(* two parts of a block's spine that are the same formula, compared
   structurally; a pair that is equal but written differently is missed,
   which only costs a rewrite *)
let same_part (a : Formula.t) (b : Formula.t) =
  phys_equal a b || try Stdlib.( = ) a b with Invalid_argument _ -> false

(* The recogniser ([OnePointRule]) under the policy of each reading of this
   module: an integer variable by an equation whose collected coefficient
   of it is 1 or -1; a real one not at all, with [~real] by a literal
   equation, and with [~linear_real] as well by an equation in which it
   occurs once under [+], [-] and unary [-] (with [~linear_real_atomic]
   only where the solution is a variable or a constant,
   [OnePointRule.Isolated_atomic], and with [~translation] as well also
   where it is a translation [y + c], [OnePointRule.Isolated_translation]:
   the split path's reading, (S8) below); no other sort; with [~pairs]
   (only under a universal) a pair [a < b], [b < a] read as [a <> b].
   [`Neq] is the polarity of a universal's disjuncts, [`Eq] that of an
   existential's conjuncts. *)
let policy ?(pairs = false) ?(linear_real = false)
    ?(linear_real_atomic = false) ?(translation = false) ~real () =
  OnePointRule.
    {
      int_rule = Collected;
      real_rule =
        (if not real then Off
         else if linear_real then
           if linear_real_atomic then
             if translation then Isolated_translation else Isolated_atomic
           else Isolated
         else Literal);
      other_rule = Off;
      pairs;
    }

let quantifier_of = function `Neq -> `Forall | `Eq -> `Exists

(* one rewrite of [bounds], [parts] (the disjuncts of a universal's body or
   the conjuncts of an existential's): a bound variable the policy reads as
   fixed, the parts that fix it and the term, or [None]
   ([OnePointRule.find_fixed]) *)
let find_fixed ?pairs ?linear_real ?linear_real_atomic ?translation ~real
    polarity bounds parts =
  OnePointRule.find_fixed
    (policy ?pairs ?linear_real ?linear_real_atomic ?translation ~real ())
    (quantifier_of polarity) bounds parts

let eliminate ?pairs ?linear_real ?linear_real_atomic ?translation ~real
    polarity bounds parts =
  OnePointRule.eliminate
    ~on_step:(fun () -> Atomic.incr count)
    (policy ?pairs ?linear_real ?linear_real_atomic ?translation ~real ())
    (quantifier_of polarity) bounds parts

(* [split_block ~real q ~info bounds parts]: the block [q bounds. parts]
   ([`Forall]: a disjunction of [parts]; [`Exists]: a conjunction) after the
   one-point rule with (S1) and, where the guard holds, (S5) or else
   (S2)/(S3) on the first part that is a conjunction (disjunction) of at
   least two operands each of which fixes a remaining bound variable.
   Assumes [parts] are already rewritten (bottom-up).  Equivalent to the
   block (S1-S3, S5, S6 and the one-point rule); the bound variables of
   each copy are the block's minus those eliminated in it.  With [~define] (given by [problem_split]), the
   copied operands [R], when they apply a predicate and are more than one
   predicate atom, are replaced in every
   copy by one atom [define R] that [problem_split] defines as a predicate
   (S4 below), so the copies share one continuation instead of [k] copies
   of it. *)
(* one predicate atom, which a definition would only rename *)
let is_pvar_app = function
  | [ Formula.Atom (Atom.App (Predicate.Var _, _, _), _) ] -> true
  | _ -> false

let rec split_block ?define ?(factor = false) ?linear_real ?linear_real_atomic ~real q ~info
    bounds parts =
  let polarity, outer_parts, inner_parts, outer_of, inner_of, mk_block =
    match q with
    | `Forall ->
        ( `Neq,
          Formula.disjuncts_list_of,
          Formula.conjuncts_list_of,
          Formula.or_of,
          Formula.and_of,
          Formula.mk_forall_if_bounded ~info )
    | `Exists ->
        ( `Eq,
          Formula.conjuncts_list_of,
          Formula.disjuncts_list_of,
          Formula.and_of,
          Formula.or_of,
          Formula.mk_exists_if_bounded ~info )
  in
  let bounds, parts =
    eliminate ~pairs:true ?linear_real ?linear_real_atomic ~translation:true
      ~real polarity bounds parts
  in
  let bound_set = Set.Poly.of_list (List.map bounds ~f:fst) in
  let mentions_bound phi =
    not (Set.are_disjoint (Formula.tvs_of phi) bound_set)
  in
  let fixes c =
    Option.is_some
      (find_fixed ~pairs:true ?linear_real ?linear_real_atomic
         ~translation:true ~real polarity bounds (outer_parts c))
  in
  (* (S3') an operand is accepted when one of its parts fixes a bound
     variable, or when one of its parts is itself a splittable
     conjunction (disjunction): its copy is then distributed again, on a
     strict subformula of the operand, and every copy at the end of that
     chain fixes a variable.  A game generator writes a player's move
     together with a "stay" alternative as
     [exists z. ((D1 \/ .. \/ Dk) /\ A z) \/ (E /\ B z)], each [Di] and [E]
     equations fixing [z]: the first operand's equations sit one
     disjunction deeper, and with [fixes] alone nothing was distributed
     and every coordinate stayed a choice *)
  let rec accepted c =
    fixes c || List.exists (outer_parts c) ~f:splittable
  and splittable p =
    mentions_bound p
    &&
    match inner_parts p with
    | _ :: _ :: _ as cs -> List.for_all cs ~f:accepted
    | _ -> false
  in
  (* the operands of [p] that only the nested reading accepts ([nested_count]
     counts distributions that needed it) *)
  let needs_nested p = not (List.for_all (inner_parts p) ~f:fixes) in
  (* (S5) the parts common to every operand of [p] that some part of the
     block can then use to fix a bound variable: [p]'s operands with them
     removed, and the common parts, or [None] *)
  let factorable rest p =
    let operands = List.map (inner_parts p) ~f:outer_parts in
    match operands with
    | [] | [ _ ] -> None
    | first :: others ->
        let common =
          List.fold others ~init:first ~f:(fun common o ->
              List.filter common ~f:(fun l -> List.mem o l ~equal:same_part))
        in
        if List.is_empty common then None
        else if
          Option.is_none
            (find_fixed ~pairs:true ?linear_real ?linear_real_atomic
               ~translation:true ~real polarity bounds (common @ rest))
        then None
        else
          Some
            ( List.map operands ~f:(fun o ->
                  List.filter o ~f:(fun l ->
                      not (List.mem common l ~equal:same_part))),
              common )
  in
  (* (S6) the operands [cs] of a conjunct (disjunct) about to be distributed,
     grouped by the parts that fix a variable in each ([find_fixed]'s
     choice), each group's fixing parts taken out of its members:
     [(L \/ C1') /\ .. /\ (L \/ Cm')] becomes [L \/ (C1' /\ .. /\ Cm')]
     (dually under an existential), [L] alone when a member was only [L];
     [None] when no two operands share their fixing parts *)
  let grouped cs =
    let groups =
      List.fold cs ~init:[] ~f:(fun groups c ->
          let ps = outer_parts c in
          let key =
            match
              find_fixed ~pairs:true ?linear_real ?linear_real_atomic
                ~translation:true ~real polarity bounds ps
            with
            | Some (_, is, _) -> List.map is ~f:(List.nth_exn ps)
            | None -> ps
          in
          let residual =
            List.filter ps ~f:(fun l -> not (List.mem key l ~equal:same_part))
          in
          let same (k, _) = List.equal same_part k key in
          if List.exists groups ~f:same then
            List.map groups ~f:(fun ((k, rs) as g) ->
                if same g then (k, residual :: rs) else g)
          else (key, [ residual ]) :: groups)
    in
    if List.length groups = List.length cs then None
    else
      Some
        (List.rev_map groups ~f:(fun (key, residuals) ->
             if List.exists residuals ~f:List.is_empty then outer_of key
             else
               outer_of
                 (key @ [ inner_of (List.rev_map residuals ~f:outer_of) ])))
  in
  if List.is_empty bounds then outer_of parts
  else
    match List.findi parts ~f:(fun _ p -> splittable p) with
    | None -> mk_block bounds (outer_of parts)
    | Some (i, p) -> (
        let rest = List.filteri parts ~f:(fun j _ -> j <> i) in
        (* (S7) (S5) and (S6) only when some copy the distribution would
           make keeps a bound variable after its eliminations: such copies
           are quantified blocks, each one more quantified subformula
           downstream, so their number is what (S5)/(S6) reduce.  When every
           copy would be closed, the distribution yields clauses
           [Ci' \/ R] over the continuation [R] (one predicate atom under
           [~define]), the conjunctive normal form a strategy reads clause by
           clause, and the factored form [L \/ R \/ (C1' /\ .. /\ Ck')] would
           replace k clause-level choices by one.  The test eliminates in
           each operand's copy as the distribution would (the continuation's
           parts are left out when [~define] will replace them by an atom,
           which fixes nothing), without counting the steps. *)
        let factor_here =
          factor
          &&
          let inside_kept =
            let inside = List.filter rest ~f:mentions_bound in
            match define with
            | Some _ when not (Set.is_empty (Formula.pvs_of (outer_of inside)))
              ->
                []
            | _ -> inside
          in
          List.exists (inner_parts p) ~f:(fun c ->
              let left, _ =
                OnePointRule.eliminate
                  ~on_step:(fun () -> ())
                  (policy ~pairs:true ?linear_real ?linear_real_atomic
                     ~translation:true ~real ())
                  (quantifier_of polarity) bounds
                  (outer_parts c @ inside_kept)
              in
              not (List.is_empty left))
        in
        match if factor_here then factorable rest p else None with
        | Some (operands, common) ->
            (* (S5) before (S2)/(S3): a variable the guard saw fixed in
               every operand is fixed by a part they all share, so the
               shared parts are taken out of [p] (distributivity read
               backwards) and the block is rewritten again, copying
               nothing; the one-point rule then removes that variable, so
               the recursion ends *)
            Atomic.incr factor_count;
            let p' =
              if List.exists operands ~f:List.is_empty then
                (* an operand was only the common parts: [p] is their
                   disjunction (conjunction) *)
                []
              else [ inner_of (List.map operands ~f:outer_of) ]
            in
            split_block ?define ~factor ?linear_real ?linear_real_atomic ~real q
              ~info bounds (rest @ common @ p')
        | None ->
        Atomic.incr split_count;
        if needs_nested p then Atomic.incr nested_count;
        let operands =
          let cs = inner_parts p in
          if not factor_here then cs
          else
            match grouped cs with
            | Some gs ->
                Atomic.incr group_count;
                gs
            | None -> cs
        in
        let inside, outside = List.partition_tf rest ~f:mentions_bound in
        let inside =
          match define with
          | Some define
            when (not (Set.is_empty (Formula.pvs_of (outer_of inside))))
                 && not (is_pvar_app inside) ->
              [ define (outer_of inside) ]
          | _ -> inside
        in
        outer_of
          (outside
          @ [
              inner_of
                (List.map operands ~f:(fun c ->
                     split_block ?define ~factor ?linear_real ?linear_real_atomic
                       ~real q ~info bounds
                       (outer_parts c @ inside)));
            ]))

let rec formula_gen ?define ?(split = false) ?factor ?linear_real ?linear_real_atomic
    ~real phi =
  let formula =
    formula_gen ?define ~split ?factor ?linear_real ?linear_real_atomic ~real
  in
  match phi with
  | Formula.Atom _ -> phi
  | Formula.UnaryOp (op, phi1, info) -> Formula.mk_unop ~info op (formula phi1)
  | Formula.BinaryOp (op, phi1, phi2, info) ->
      Formula.mk_binop ~info op (formula phi1) (formula phi2)
  | Formula.Bind (Formula.Forall, bounds, body, info) ->
      if split then
        split_block ?define ?factor ?linear_real ?linear_real_atomic ~real `Forall
          ~info bounds
          (Formula.disjuncts_list_of (formula body))
      else
        let bounds, parts =
          eliminate ?linear_real ?linear_real_atomic ~real `Neq bounds
            (Formula.disjuncts_list_of (formula body))
        in
        Formula.mk_forall_if_bounded ~info bounds (Formula.or_of parts)
  | Formula.Bind (Formula.Exists, bounds, body, info) ->
      if split then
        split_block ?define ?factor ?linear_real ?linear_real_atomic ~real `Exists
          ~info bounds
          (Formula.conjuncts_list_of (formula body))
      else
        let bounds, parts =
          eliminate ?linear_real ?linear_real_atomic ~real `Eq bounds
            (Formula.conjuncts_list_of (formula body))
        in
        Formula.mk_exists_if_bounded ~info bounds (Formula.and_of parts)
  | Formula.Bind (binder, bounds, body, info) ->
      Formula.mk_bind ~info binder bounds (formula body)
  | Formula.LetFormula (v, s, def, body, info) ->
      Formula.mk_let_formula ~info v s def (formula body)
  | Formula.LetRec _ -> phi

let formula phi = formula_gen ~real:false phi
let problem muclp = Problem.map_formula formula muclp

(* [problem] with the rule also applied to real variables fixed by a literal
   equation ([~real:true] above) *)
let problem_with_real muclp = Problem.map_formula (formula_gen ~real:true) muclp

(* [problem_with_real] with (S1)-(S3) as well ([~split:true] above); no
   predicate is introduced *)
let formula_split ?factor ?linear_real ?linear_real_atomic phi =
  formula_gen ~split:true ?factor ?linear_real ?linear_real_atomic ~real:true
    phi

(* [problem_split m]: [formula_split] on every predicate body and on the
   query, and, in a predicate body, (S4): the operands [R] a distribution
   copies, when they apply a predicate and are more than one predicate
   atom, become one atom [P'(v)] with [v] the
   free term variables of [R] (sorted), and [P' (v) =k R] is added right
   after the predicate [P] being rewritten, with [P]'s fixpoint kind [k].

   (S4) is exact (Bekic): [P'] occurs in no body but [P]'s (and those of
   the other predicates added for [P], which form no cycle among
   themselves, since each [R] is cut out of a formula that already holds
   the atoms of the predicates added before it), and not in its own [R], so
   in the nested solution it equals [R] evaluated at the solution of the
   other predicates whatever its kind, and substituting [R] back for each
   atom gives [P]'s body as [formula_split] returns it.  The query is left
   without (S4): it is not part of a fixpoint block.  Fresh names are
   [<P>_cont<n>], drawn until no predicate of the problem has the name.

   Why.  Without (S4) the player's existential inside [R] is copied once per
   opponent move, and a strategy solver synthesises one choice per copy; a
   B1 Nim game with three heaps ran out of 300 s that way, where the hand
   rewrite with a named continuation was decided in about 4 s.

   [~linear_real] and [~linear_real_atomic] are [formula_gen]'s (default
   [false]). *)
let problem_split ?factor ?linear_real ?linear_real_atomic muclp =
  let taken =
    Hash_set.of_list
      (module String)
      (List.map muclp.Problem.preds ~f:(fun p -> Ident.name_of_pvar p.Pred.name))
  in
  let rec fresh prefix =
    let (Ident.Pvar n as pvar) =
      Ident.mk_fresh_pvar ~prefix:(Some (prefix ^ "_cont")) ()
    in
    if Hash_set.mem taken n then fresh prefix
    else (
      Hash_set.add taken n;
      pvar)
  in
  let preds =
    List.concat_map muclp.Problem.preds ~f:(fun pred ->
        let added = ref [] in
        let define r =
          let senv = Set.to_list (Formula.term_sort_env_of r) in
          let pvar = fresh (Ident.name_of_pvar pred.Pred.name) in
          added := Pred.make pred.Pred.kind pvar senv r :: !added;
          Formula.mk_atom (Atom.pvar_app_of_senv pvar senv)
        in
        let body =
          formula_gen ~define ~split:true ?factor ?linear_real ?linear_real_atomic
            ~real:true pred.Pred.body
        in
        { pred with Pred.body } :: List.rev !added)
  in
  Problem.make preds
    (formula_split ?factor ?linear_real ?linear_real_atomic
       muclp.Problem.query)
