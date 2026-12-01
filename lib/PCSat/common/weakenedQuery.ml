open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* Decide a satisfiability question that [Z3interface.may_not_return] refuses by
   asking a weaker one and checking its model against what was left out.

   Why: a counterexample query of the validator binds a sequence under a
   quantifier when the clause states a premise as a universal over sequences
   (a law inlined from a callee's postcondition, say [forall a s i. produces a s
   x -> produces a (s ++ [i]) y]).  To answer [sat] the solver has to show that
   universal true in the model it is building, which is a validity question
   over sequences inside a model search, and z3 was observed not to answer
   such a query in minutes (nor under a 5 s budget, which does not hold there).
   Without the universal the same query is decided at once, and the universal
   with the model's values substituted is a closed validity question that z3
   refutes by instantiating the law's own index universal (0.04-0.11 s
   observed).  cvc5's model-based instantiation also decides the whole query;
   this tree does not read cvc5's models, so the check is done here. *)

(* [unsat_in_copy ~id ~ms fenv phi] is [true] only when [phi] was found
   unsatisfiable by a forked copy within [ms] ms ([ForkedQuery.run]); a copy
   that runs out of time, raises or answers otherwise gives [false].  No Z3
   timer is armed in the copy, since the thread serving it does not survive
   the fork; the kill is the budget.  With the phase-time report on, each
   call is counted as the event [weakened-copy/<answer>] ([unsat], [sat],
   [unknown], [timeout], or [no-answer] when the copy was killed or died),
   so a run says whether a dropped conjunct failed under the model or was
   left undecided; the answer returned is the same. *)
let unsat_in_copy ~id ~ms fenv phi =
  let answer =
    ForkedQuery.run ~ms (fun () ->
        match Z3Smt.Z3interface.check_sat ~id ~timeout:None fenv [ phi ] with
        | `Unsat -> "unsat"
        | `Sat _ -> "sat"
        | `Unknown _ -> "unknown"
        | `Timeout -> "timeout")
  in
  if !Common.PhaseTime.on then
    Common.PhaseTime.event_here
      ("weakened-copy/" ^ Option.value answer ~default:"no-answer");
  match answer with Some "unsat" -> true | _ -> false

(* [unsat_here_or_in_copy ~id ~ms fenv phi] is [true] only when [phi] was
   found unsatisfiable: in this process with a Z3 timeout of [ms] ms when
   [Z3interface.may_not_return] does not refuse [phi], and otherwise by
   [unsat_in_copy].  Any other answer, a timeout included, gives [false].

   Why both: a forked copy is the only budget that holds over a refused shape,
   but OCaml 5.4 refuses to fork a process in which any domain has ever been
   spawned ("Unix.fork may not be called after any domain has been spawned"),
   so in a solving run that had started worker domains every copy came back
   unforked and a dropped conjunct was never shown
   to hold, although the question asked -- the negation of a closed law, an
   existential -- was not a refused shape.  A question [may_not_return]
   accepts is one whose own Z3 timer holds, so it is asked here; the answer
   is the same question's, only asked where it can be.  With the phase-time
   report on, an in-process ask is counted as [weakened-here/<answer>]. *)
let unsat_here_or_in_copy ~id ~ms fenv phi =
  if Z3Smt.Z3interface.may_not_return phi then unsat_in_copy ~id ~ms fenv phi
  else
    let answer =
      try
        match
          Z3Smt.Z3interface.check_sat ~id ~timeout:(Some (max 1 ms)) fenv
            [ phi ]
        with
        | `Unsat -> "unsat"
        | `Sat _ -> "sat"
        | `Unknown _ -> "unknown"
        | `Timeout -> "timeout"
      with exn when not (Common.Timer.is_async exn) -> "raised"
    in
    if !Common.PhaseTime.on then
      Common.PhaseTime.event_here ("weakened-here/" ^ answer);
    String.equal answer "unsat"

(** [model_extends ~id ~ms fenv refused model] is [true] only when, for every
    [c] in [refused], [c] with [model]'s values substituted has an
    unsatisfiable negation (asked by [unsat_here_or_in_copy] within [ms]), so that [c]
    holds under [model] for every value of whatever [model] leaves unassigned.
    A model of the other conjuncts of a question for which this is [true]
    extends to a model of the whole question. *)
let model_extends ?ms_left ~id ~ms fenv refused model =
  let sub =
    Common.PhaseTime.with_phase "model-sub" @@ fun () ->
    (* by name and sort over the conjuncts substituted into: the model answers
       the other conjuncts, so a name of [refused] it holds is only evidence
       at the sort [refused] uses it at *)
    model_assigned_subst
      ~target:(Set.Poly.union_list (List.map refused ~f:Formula.term_sort_env_of))
      model
  in
  let holds c =
    let c' =
      Common.PhaseTime.with_phase "subst-simplify" (fun () ->
          Evaluator.simplify (Formula.subst sub c))
    in
    Formula.is_true c'
    ||
    let ms = match ms_left with Some f -> f () | None -> ms in
    ms > 0
    && Common.PhaseTime.with_phase "refused-copy" (fun () ->
           unsat_here_or_in_copy ~id ~ms fenv (Formula.mk_neg c'))
  in
  (* [COAR_WEAKENED_TRACE] set (instrument only): each set-aside conjunct is
     printed on stderr, with the model's values substituted, beside whether it
     was shown to hold; nothing else changes *)
  if Option.is_some (Sys.getenv "COAR_WEAKENED_TRACE") then
    List.for_all refused ~f:(fun c ->
        let r = holds c in
        eprintf "[weakened-trace] %s: %s\n%!"
          (if r then "holds" else "NOT SHOWN")
          (Formula.str_of (Evaluator.simplify (Formula.subst sub c)));
        r)
  else List.for_all refused ~f:holds

(* [has_universal phi]: whether [phi], read in negation normal form (the
   caller applies [Formula.nnf_of]), binds a universal anywhere.  A formula
   without one is only existentially quantified, which a satisfiability
   question takes as it is (its binders act as free variables of the
   question). *)
let rec has_universal phi =
  match phi with
  | Formula.Bind (Formula.Forall, _, _, _) -> true
  | Formula.Bind (_, _, body, _) -> has_universal body
  | Formula.UnaryOp (_, p, _) -> has_universal p
  | Formula.BinaryOp (_, p, q, _) -> has_universal p || has_universal q
  | Formula.LetFormula (_, _, _, p, _) -> has_universal p
  | _ -> false

(* [shape_rewrite phi] is [phi] after exact rewrites that remove binders a
   value pins down: the constructor one-point rule through testers and the
   other switches of [Evaluator.with_shape_rewrites]
   ([forall q. v != Some q \/ B(q)] becomes [not (is_Some v) \/ B(Some.0 v)]),
   a sequence binder of a block that fixes its length to a numeral (at most
   4) replaced by that many element binders
   ([RelationPin.expand_fixed_length_binders]), then the one-point and
   singleton-range rules ([forall i. i < 0 \/ i >= 1 \/ B(i)] becomes [B(0)]),
   the two steps twice, since each can expose work for the other.  Each step
   is an equivalence in every model, so the result is equivalent to [phi] in
   every model over [phi]'s free variables. The ladder-owned switches of
   [with_shape_rewrites] are domain-local while the remaining exact helper
   switches are process-wide and restored afterwards. May raise; a caller
   keeps [phi] when it does. *)
let shape_rewrite phi =
  Evaluator.with_shape_rewrites (fun () ->
      let step phi =
        Evaluator.elim_onepoint_singleton_and_split_binders
          (RelationPin.expand_fixed_length_binders phi)
      in
      Evaluator.simplify (step (step phi)))

(* [binds_sequence phi]: whether [phi] has a binder (a quantifier or an array
   lambda, at any depth) whose sort is a sequence sort itself.  Narrower than
   [Z3interface.may_not_return], which also refuses a binder whose sort only
   reaches a sequence, through a datatype field or an array's range. *)
let binds_sequence phi =
  Formula.exists_quantified_sort phi ~f:(function
    | T_seq.SSeq _ -> true
    | _ -> false)

(* [rest_answer ~id ~ms ~timeout fenv rest] is Z3's answer on the conjunction
   [rest], asked so that a call that may not return cannot hang this process:
   in-process with [timeout] when [Z3interface.may_not_return] does not refuse
   it; otherwise in a forked copy killed after [ms] ms (no Z3 timer there: the
   thread that serves one does not survive the fork), and, when the copy
   answered [sat], asked again here with [timeout] for its model, because a
   model holds sorts and terms of extensible variants, which do not survive
   marshalling.  The copy held this process's solver state, so the question
   comes back here as it did there; this is the same trade the validator
   makes for a forked counterexample query's [sat].  A [`Sat m] is therefore
   always an in-process answer, with whatever the in-process ask declines
   (a recursive function under a binder) already declined.  With the
   phase-time report on, a copy is counted as [weakened-rest-copy/<answer>].

   [copy_ask] is how the copy asks: [`Pooled_unscoped] (the default) through
   the pooled solver, outside a scope; [`Fresh_context] in a context made for
   the question alone; [`Pooled_scoped] through the pooled solver inside a
   scope.  The three ask the same question and their answers are read alike:
   an [unsat] in any context is the rest's, and a [sat] is only the cue to
   ask again here, the same way, for the model, so the choice decides which
   rests are decided and nothing else.  The question asked again here is one
   [may_not_return] refuses, under Z3's own timer, which is the trade above;
   asking it the way the copy decided it is what makes "it comes back here
   as it did there" hold.  With the phase-time report on, that second ask is
   counted as [weakened-rest-reask/<answer>].  Why it matters: Z3 answers a
   quantified goal asked outside a scope with its bare [smt] tactic, without
   its default preprocessing, in a context that has ever been in a scope or
   holds a recursive definition, and the pooled contexts are both; on rests
   of this kind the command-line solver, a fresh context, answered [sat] in
   under 1.1 s where the copy had been killed at 5 s. *)
let rest_answer ?(copy_ask = `Pooled_unscoped) ~id ~ms ~timeout fenv rest =
  let phi = Formula.and_of rest in
  if not (Z3Smt.Z3interface.may_not_return phi) then
    Z3Smt.Z3interface.check_sat ~id ~timeout fenv [ phi ]
  else
    let ask ~timeout =
      match copy_ask with
      | `Pooled_unscoped ->
          Z3Smt.Z3interface.check_sat ~id ~timeout fenv [ phi ]
      | `Fresh_context ->
          Z3Smt.Z3interface.check_sat ~id ~timeout ~fresh_solver:true fenv
            [ phi ]
      | `Pooled_scoped ->
          Z3Smt.Z3interface.check_sat_without_retry ~scoped:true ~timeout ~id
            fenv [ phi ]
    in
    let answer =
      ForkedQuery.run ~ms (fun () ->
          match ask ~timeout:None with
          | `Unsat -> "unsat"
          | `Sat _ -> "sat"
          | `Unknown _ -> "unknown"
          | `Timeout -> "timeout")
    in
    if !Common.PhaseTime.on then
      Common.PhaseTime.event_here
        ("weakened-rest-copy/" ^ Option.value answer ~default:"no-answer");
    match answer with
    | Some "unsat" -> `Unsat
    | Some "sat" ->
        let r = ask ~timeout in
        if !Common.PhaseTime.on then
          Common.PhaseTime.event_here
            ("weakened-rest-reask/"
            ^
            match r with
            | `Unsat -> "unsat"
            | `Sat _ -> "sat"
            | `Unknown _ -> "unknown"
            | `Timeout -> "timeout");
        r
    | Some "unknown" -> `Unknown "the rest is unknown in a killed copy"
    | _ -> `Timeout

(** [decide ~id ~timeout fenv neg_phi] splits [neg_phi] into its top-level
    conjuncts, [refused] those [may_not_return] refuses and [rest] the others,
    and asks [rest] in-process with [timeout].

    Contract (the answer is the first component; the second says why):
    - [Some `Unsat] only when [rest] -- implied by [neg_phi] -- is
      unsatisfiable, so [neg_phi] is;
    - [Some (`Sat m)] only when [m] is [rest]'s model and, for every [c] in
      [refused], [c] with [m]'s values substituted has an unsatisfiable
      negation (asked by [unsat_here_or_in_copy] with [timeout], 10 s when
      none), so that [c] holds under [m] for every value of whatever [m] leaves
      unassigned, and [m] so extended satisfies [neg_phi];
    - [None] when [refused] or [rest] is empty, [rest] is undecided, or some
      refused conjunct is not shown to hold under [m].  A [None] says nothing
      about [neg_phi]: the caller asks it as it would without this function.
    - With [one_budget], the refused conjuncts' copies share what is left of
      [timeout] after the rest's check (a copy with nothing left is not
      started and the conjunct is not shown to hold), so the call takes
      about [timeout] in all rather than [timeout] per refused conjunct.
    - With [seq_binders_only], [refused] is only the conjuncts with a binder
      of sequence sort ([binds_sequence]), and [rest] keeps every other
      conjunct, including ones [may_not_return] refuses; [rest] is then asked
      by [rest_answer] (in a killed copy, killed after the budget, when it is
      itself refused).  [rest_copy_ask] is passed to [rest_answer] as its
      [copy_ask].
    - [drop], when given, chooses the conjuncts set aside instead
      ([may_not_return], or [binds_sequence] with [seq_binders_only], when
      not given); [seq_binders_only] still decides how [rest] is asked.
    - With [Z3interface.self_feeding_refusal] set, a conjunct holding a
      self-feeding universal ([Z3interface.self_feeding_universal], a law
      whose instances feed its own trigger) is set aside by either default
      [drop] ([may_not_return] includes the test then).  Such a conjunct is
      only ever weakened away: its absence can make [rest] satisfiable where
      [neg_phi] is not, which is why a [`Sat] is returned only past the
      check of every set-aside conjunct under the model, and an [`Unsat] of
      [rest] stands because [neg_phi] implies [rest].
    The contract above holds for any choice of the split: it rests only on
    [neg_phi] being the conjunction of [rest] and [refused] and on each
    refused conjunct being checked under the model, never on why a conjunct
    was set aside. *)
let decide ?(one_budget = false) ?(seq_binders_only = false) ?rest_copy_ask
    ?drop ~id ~timeout fenv neg_phi =
  let drop =
    match drop with
    | Some f -> f
    | None ->
        if seq_binders_only then fun c ->
          binds_sequence c
          || Atomic.get Z3Smt.Z3interface.self_feeding_refusal
             && Z3Smt.Z3interface.self_feeding_universal c
        else Z3Smt.Z3interface.may_not_return
  in
  let refused, rest =
    Common.PhaseTime.with_phase "partition" (fun () ->
        List.partition_tf (Formula.conjuncts_list_of neg_phi) ~f:drop)
  in
  if List.is_empty refused then (None, "nothing is refused")
  else if List.is_empty rest then (None, "every conjunct is refused")
  else
    let ms = Option.value timeout ~default:10000 in
    let started = Common.Clock.now_s () in
    match
      Common.PhaseTime.with_phase "rest" (fun () ->
          if seq_binders_only then
            rest_answer ?copy_ask:rest_copy_ask ~id ~ms ~timeout fenv rest
          else
            Z3Smt.Z3interface.check_sat ~id ~timeout fenv
              [ Formula.and_of rest ])
    with
    | `Unsat -> (Some `Unsat, "the rest is unsat")
    | `Sat model ->
        (* [one_budget]: the refused conjuncts' copies are given what is
           left of [ms] after the rest's check, not [ms] each, so the whole
           call is bounded by [ms] (up to the copies' kill latency); without
           it each of the [k] refused conjuncts may take [ms], and the call
           [(k + 1) ms] *)
        let ms_left () =
          if not one_budget then ms
          else
            ms
            - Float.to_int
                ((Common.Clock.now_s () -. started) *. 1000.)
        in
        if
          (not one_budget || ms_left () > 0)
          && model_extends ~id ~ms:(ms_left ()) ~ms_left fenv refused model
        then
          ( Some (`Sat model),
            "the rest is sat and its model satisfies the dropped conjuncts" )
        else (None, "the rest's model is not shown to satisfy a dropped conjunct")
    | `Timeout -> (None, "the rest timed out")
    | `Unknown r -> (None, "the rest is unknown " ^ r)

(** [rest_unsat ~id ~timeout fenv neg_phi] is [true] only when [neg_phi] has a
    top-level conjunct [may_not_return] refuses and one it does not, and the
    conjunction [rest] of the latter is found unsatisfiable, in a fresh Z3
    context within [timeout] ms.  The same partition as [decide], with only its
    [`Unsat] side: no model of [rest] is checked against the dropped conjuncts,
    so a [false] says nothing about [neg_phi].

    Sound as a proof that [neg_phi] is unsatisfiable: [neg_phi] is the
    conjunction of [rest] and the refused conjuncts, so it implies [rest]; Z3's
    [unsat] of [rest] says no structure of the theory and no value of [rest]'s
    free variables and uninterpreted symbols satisfies it, so none satisfies
    [neg_phi] either.  [rest] is asked in-process: each of its conjuncts passed
    [may_not_return], so a solver budget holds on it.  An exception other than
    an asynchronous one (a timeout, an interrupt) gives [false]. *)
let rest_unsat ~id ~timeout fenv neg_phi =
  let refused, rest =
    List.partition_tf (Formula.conjuncts_list_of neg_phi)
      ~f:Z3Smt.Z3interface.may_not_return
  in
  (not (List.is_empty refused))
  && (not (List.is_empty rest))
  &&
  try
    match
      Z3Smt.Z3interface.check_sat ~id ~timeout:(Some timeout)
        ~fresh_solver:true fenv [ Formula.and_of rest ]
    with
    | `Unsat -> true
    | _ -> false
  with exn when not (Common.Timer.is_async exn) -> false

(** [prove_refused ~id ~budget phi] is the zero-unknown verdict's use of
    [rest_unsat] for a validity question [phi] that [may_not_return] refuses:
    [false] when [budget] is [None], and otherwise whether the weakened negation
    of [phi] (its negation in negation normal form, defined functions those it
    reaches) is shown unsatisfiable within [budget] ms.  A [true] proves [phi]
    valid in every model of the theory, every term the theory leaves open taking
    every value, which is the reading under which the verdict reads an [unsat]
    of [not phi] as [`Valid]; a [false] says nothing about [phi]. *)
let prove_refused ~id ~budget phi =
  match budget with
  | None -> false
  | Some ms ->
      let neg = Formula.nnf_of (Formula.negate phi) in
      rest_unsat ~id ~timeout:ms
        (Z3Smt.Z3interface.fenv_reached_by (get_fenv ()) neg)
        neg

(** [discharge_in_copy ~id ~ms fenv cond] decides a guard the same way:
    [`Sat] (the guard is VALID) when its negation is shown unsatisfiable in a
    forked copy, [`Unsat] when the guard itself is, [`Unknown] otherwise.  It
    is meant for a guard [may_not_return] refuses, which an in-process
    question may not return on; for any other guard it answers as the two
    in-process questions would, only slower. *)
let discharge_in_copy ~id ~ms fenv cond =
  if unsat_in_copy ~id ~ms fenv (Formula.mk_neg cond) then `Sat
  else if unsat_in_copy ~id ~ms fenv cond then `Unsat
  else `Unknown

(* [leaves_cells_undecided ~weaken ~keep_cells] is whether the truth table
   stops asking a cell whose validity question [Z3interface.may_not_return]
   refuses ([TruthTable.leave_unreturnable_cells_undecided]).  Weakening sets
   it, because an example derived from a weakened counterexample carries the
   dropped law in its guard; [keep_cells] keeps the cells asked as they are
   without weakening (in process, with the truth table's own budget if any), at
   the risk the flag guards against: such a question may not return. *)
let leaves_cells_undecided ~weaken ~keep_cells = weaken && not keep_cells
