(* The satisfiability questions MuCyc's property-directed procedures ask the
   SMT solver, in one place: a one-shot check, a check answered as a model
   over terms, evaluation at a model with the solver as the fallback, a
   session that holds a base asserted once and asks extensions of it, and
   sessions kept per key and re-set only when the base they hold changes.

   Every function here asks the solver exactly the question the code it was
   moved from asked (the same formula, the same function environment, the
   same budget, through the same entry of [Z3interface]); a guard decided
   from the formula's shape before a call, which differs between callers, is
   either a parameter here or stays with the caller.

   Not here: questions asked of a raw solver context of the caller's own (the
   frame search's induction check and its covering test).  A pooled or pushed
   context answers in Z3's incremental core, which decides a different set of
   questions than a fresh one-shot solver, so moving those into a session
   would change answers. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* A question that may not rest on any answer: the solver did not decide it
   (unknown, a timeout), or a ground formula's truth depends on the model of
   the theory (an underspecified application outside its specified domain). *)
exception Undecided of string

(* the solver's answer to a one-shot check, as [Z3interface.check_sat] gives it *)
type raw = [ `Sat of model | `Unsat | `Unknown of string | `Timeout ]

(* [Unknown] rather than the exception's name, which a constructor of this
   type would shadow in this module *)
type answer = Sat of TermSubst.t | Unsat | Unknown of string

(* [check_raw ~guard ~fenv phi]: [Z3interface.check_sat] of [phi] under the
   function environment [fenv], within what is left of the run's armed budget
   ([Z3interface.armed_budget_ms]; unbounded when none is armed).
   With [guard], a [phi] whose shape [Z3interface.may_not_return] refuses (a
   quantified sort over which Z3's own budget does not hold) is [`Unknown]
   without a call: such a question runs in native code where the budget's
   alarm cannot raise and could hold the run past its budget.
   Assumes nothing of [phi].  Guarantees: [`Unsat] only on Z3's unsat of
   [phi]; [`Sat m] with Z3's model [m] of [phi]; [`Unknown] and [`Timeout] say
   nothing.  At most one question is asked, and none with [guard] on a
   refused shape. *)
(* [?pool_id] (default [None]) is the key of the pooled context the question
   is asked in, so that a caller can keep a context of its own whose state
   its questions move instead of the shared one's *)
(* [?timeout_ms]: a limit of the caller's own on this question, in ms; the
   question is then bounded by the smaller of it and the armed budget, and
   one that meets it is [`Timeout] *)
let check_raw ?(fresh_solver = false) ?(pool_id = None) ?timeout_ms ~guard
    ~fenv phi : raw =
  if guard && Z3Smt.Z3interface.may_not_return phi then
    `Unknown "a quantified sort Z3's budget does not hold over"
  else
    let timeout =
      match (timeout_ms, Z3Smt.Z3interface.armed_budget_ms ()) with
      | Some t, Some b -> Some (Int.min t b)
      | Some t, None -> Some t
      | None, b -> b
    in
    Z3Smt.Z3interface.check_sat ~fresh_solver ~timeout ~id:pool_id fenv
      [ phi ]

(* [subst_of_model senv model]: [model] as a substitution, its first value of
   each variable kept and every variable of [senv] it leaves out (or values
   as "don't care") given the sort's default term.  Guarantees: the result
   values every variable of [senv]. *)
let subst_of_model senv model =
  let m =
    Map.Poly.of_alist_reduce ~f:(fun a _ -> a) (LogicOld.remove_dontcare model)
  in
  List.fold senv ~init:m ~f:(fun m (x, s) ->
      if Map.Poly.mem m x then m
      else Map.Poly.set m ~key:x ~data:(Term.mk_dummy s))

(* [check ?guard ~fenv phi]: [check_raw] with the model lifted to terms.
   Guarantees: [Unsat] only on Z3's unsat of [phi]; [Sat m] with [m] a model
   of [phi] (Z3's) valuing every free variable of [phi], a default term for
   those Z3 leaves out; otherwise [Unknown] with the solver's reason
   ("timeout" for a timeout).  [guard] defaults to [true]. *)
let check ?(guard = true) ~fenv phi =
  match check_raw ~guard ~fenv phi with
  | `Sat model ->
      Sat (subst_of_model (Set.to_list (Formula.sort_env_of phi)) model)
  | `Unsat -> Unsat
  | `Unknown msg -> Unknown msg
  | `Timeout -> Unknown "timeout"

(* [sat ?phase ~print ~fenv phi]: a model of the quantifier-free [phi] over
   every free variable of [phi] ([check ~guard:false]), or [None] when it has
   none.  Raises [Undecided] when the solver does not decide it, since no
   answer may rest on that; the query is printed through [print] when the
   solver says unknown.  The question is timed under [phase] when given, and
   bounded by [timeout_ms] when given ([check_raw]). *)
(* [?senv]: [Formula.sort_env_of phi], when the caller has it (for a
   conjunction, the union of its conjuncts' sets, which it can keep for the
   parts it asks again); forced only on a model.  Pre: it is that set. *)
let sat ?phase ?fresh_solver ?pool_id ?timeout_ms ?senv ~print ~fenv phi =
  let ask () =
    match
      check_raw ?fresh_solver ?pool_id ?timeout_ms ~guard:false ~fenv phi
    with
    | `Sat model ->
        let senv =
          match senv with
          | Some senv -> Lazy.force senv
          | None -> Formula.sort_env_of phi
        in
        Some (subst_of_model (Set.to_list senv) model)
    | `Unsat -> None
    | `Unknown msg ->
        print @@ lazy ("[uchc] undecided query: " ^ Formula.str_of phi);
        raise (Undecided msg)
    | `Timeout -> raise (Undecided "timeout")
  in
  match phase with
  | None -> ask ()
  | Some name -> Common.PhaseTime.with_phase name ask

(* [is_sat ?phase ~print ~fenv phi]: [Option.is_some (sat ... phi)], for a
   caller that reads only whether [phi] has a model.  The same question is
   asked through the same entry ([check_raw ~guard:false], same function
   environment, budget and context) under
   [Z3interface.with_model_unrestricted]: Z3 is asked for the model and the
   model is decoded exactly as for [sat], so every call into Z3 -- and with
   it the state of the pooled context later questions are answered in -- is
   unchanged; only the model's restriction to the query and the substitution
   built from it, both pure OCaml, are skipped.  Guarantees: [true] exactly
   when [sat] would return [Some _], [false] exactly when it would return
   [None]; raises [Undecided] exactly where [sat] does.  Why: in the
   projection loop of a game's winning region the deletion pass asks one
   such question per literal; the restriction alone took 11 of 104 s of that
   loop's questions on one game.  Not [with_model_unread]: skipping Z3's
   model left the pooled context in another state, a later question's model
   came back different, and a termination proof went down another path. *)
(* With [~model_free:true], [Z3interface.with_model_unread] instead: Z3 is
   not asked for the model at all.  Same answers; but the pooled context
   then answers its later questions from another state, so a later model a
   caller does read can differ, which changes the search's path.  For a
   caller where that was measured to pay (see its own comment). *)
let is_sat ?(model_free = false) ?phase ?fresh_solver ~print ~fenv phi =
  let ask () =
    match
      (if model_free then Z3Smt.Z3interface.with_model_unread
       else Z3Smt.Z3interface.with_model_unrestricted) (fun () ->
          check_raw ?fresh_solver ~guard:false ~fenv phi)
    with
    | `Sat _ -> true
    | `Unsat -> false
    | `Unknown msg ->
        print @@ lazy ("[uchc] undecided query: " ^ Formula.str_of phi);
        raise (Undecided msg)
    | `Timeout -> raise (Undecided "timeout")
  in
  match phase with
  | None -> ask ()
  | Some name -> Common.PhaseTime.with_phase name ask

(* [holds ?phase ?sat_phase ~print ~fenv model phi]: whether [phi] holds at
   [model].  Pre: [model] values every free variable of [phi].  Decided by
   evaluation where the evaluator reduces [phi] at [model]; otherwise [phi]
   at [model] is ground but mentions a term the evaluator cannot reduce (an
   underspecified one: [seq.nth] of the empty sequence, a division by zero),
   so its truth depends on the model of the theory: [true] only when valid
   and [false] only when unsatisfiable, each asked by [sat] (timed under
   [sat_phase]), and [Undecided] raised when neither.  Answering
   "satisfiable" there made a formula and its negation both true, and the
   U-CHC refinement looped on the contradiction.  Raises [Undecided] also
   where [sat] does. *)
let holds ?phase ?sat_phase ~print ~fenv model phi =
  let decide () =
    let phi' = Formula.subst model phi in
    match Evaluator.eval phi' with
    | b -> b
    | exception e when not (Common.Timer.is_async e) -> (
        match sat ?phase:sat_phase ~print ~fenv phi' with
        | None -> false
        | Some _ -> (
            match sat ?phase:sat_phase ~print ~fenv (Formula.mk_neg phi') with
            | None -> true
            | Some _ ->
                raise
                  (Undecided
                     ("a ground formula whose truth depends on the model of \
                       the theory: " ^ Formula.str_of phi'))))
  in
  match phase with
  | None -> decide ()
  | Some name -> Common.PhaseTime.with_phase name decide

(* [holds_or_false]: [holds], with an undecided question read as [false]: no
   selected term or projection may rest on such an answer, and letting it
   escape ended a solve in [unknown] where another candidate fitted.
   Guarantees: [true] only when [holds] says so. *)
let holds_or_false ?phase ?sat_phase ~print ~fenv model phi =
  match holds ?phase ?sat_phase ~print ~fenv model phi with
  | b -> b
  | exception Undecided _ -> false

(* A base asserted once in a solver context of the session's own, asked
   against many extensions ([Z3interface.base_session_*]).  A session is
   pushed per check, so Z3 answers in its incremental core: a weaker core
   costs decisions, never soundness.  Not for concurrent use. *)
module Session = struct
  type t = Z3Smt.Z3interface.base_session

  (* [create ?memo ()]: a session holding no base; every [check] answers
     [`Unknown] until a [set] succeeds.  [memo]: the extensions' conjuncts are
     converted once per session (an exact cache). *)
  let create ?memo () : t =
    Z3Smt.Z3interface.base_session_create ?memo ~id:None ()

  (* [set s ~fenv base]: resets [s] and asserts the conjunction of [base].
     Guarantees: [false] when the session refuses the base (a nonempty
     defining environment, a conversion that fails), after which every
     [check] answers [`Unknown]. *)
  let set (s : t) ~fenv base =
    Z3Smt.Z3interface.base_session_set ~id:None s fenv base

  (* [check ?read_model s ~timeout ~fenv phi]: the satisfiability of the last
     base set conjoined with [phi], [phi] asserted in a scope popped after the
     check, within [timeout] ms ([None]: unbounded).  Guarantees: [`Unsat]
     only on Z3's unsat of that conjunction, and over sequences of sequences
     only when a second procedure confirms it; [`Sat m] with Z3's model of it
     ([`Sat []] without reading the model when [read_model] is [false]);
     [`Unknown] says nothing.  Preserves the base. *)
  let check ?read_model (s : t) ~timeout ~fenv phi =
    Z3Smt.Z3interface.base_session_check ?read_model ~id:None s ~timeout fenv
      phi

  (* [core s ~timeout ~fenv lits]: [check] of the conjunction of [lits],
     asked with each literal as an assumption.  Guarantees: [`Unsat idx] only
     on Z3's unsat, the base with the literals at positions [idx] being
     unsatisfiable by Z3's core; [`Sat], [`Unknown] say what [check] says.
     Preserves the base. *)
  let core (s : t) ~timeout ~fenv lits =
    Z3Smt.Z3interface.base_session_core ~id:None s ~timeout fenv lits
end

(* Sessions kept per key, each with the caller's payload (typically the base
   formula), re-set only when the caller's version of the base changes: a
   context created per question cost more than the questions themselves on
   termination problems (context creation and the full major collections it
   brings).  Not for concurrent use. *)
module Kept = struct
  type ('k, 'a) t = ('k, int * (Session.t option * 'a)) Hashtbl.t

  let create () : ('k, 'a) t = Hashtbl.Poly.create ()

  (* [get t ~key ~version ~fenv ~make]: the session and payload held for
     [key] when they were made at [version]; otherwise [make ()] gives the
     payload and the base to hold ([None]: hold no session), and the session
     kept for [key] before (or a new one) is set to that base, both stored
     at [version].  Pre (the caller's): equal versions of one key mean equal
     bases.  Guarantees: a [Some s] returned holds the base [make] last gave
     for [key]; [None] when [make] declined or the session refused the base.
     The only solver call is [Session.set]. *)
  let get (t : ('k, 'a) t) ~key ~version ~fenv ~make =
    match Hashtbl.find t key with
    | Some (v, held) when v = version -> held
    | old ->
        let payload, base = make () in
        let held =
          match base with
          | None -> (None, payload)
          | Some base ->
              let s =
                match old with
                | Some (_, (Some s, _)) -> s
                | _ -> Session.create ()
              in
              if Session.set s ~fenv base then (Some s, payload)
              else (None, payload)
        in
        Hashtbl.set t ~key ~data:(version, held);
        held
end
