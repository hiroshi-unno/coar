(* Do the two bounds on a stalled phase keep their contracts?
 *
 * [ForkedQuery.run ~ms f] computes [f] in a forked copy of the process and
 * kills the copy after [ms] (the validator's [fork_unreturnable_queries]).
 * Checked here:
 *   - a value is sent back (an integer, a string, a verdict variant);
 *   - a copy that does not return is killed within the budget, answers
 *     [None], and is reaped (no child is left to wait for);
 *   - a copy that raises answers [None];
 *   - a side effect of [f] happens in the copy only;
 *   - a Z3 question over a formula binding a sequence under a quantifier
 *     (the shape [may_not_return] refuses) gets the verdict the in-process
 *     call gives, for a valid and for an invalid one -- the copy holds the
 *     same solver state and asks without a Z3 timer.
 * [ForkedQuery.kill_ms] (the validator's [fork_unreturnable_kill_ms]) is
 * the query's budget (10 s when none) without a kill budget and the larger of
 * the two with one; a copy that answers after the query's budget but within
 * the kill budget is [None] when killed at the former and comes back under
 * the latter.
 * [ForkedQuery.ladder_kill_ms] (the ladder's [fork_seqinst_kill_margin]) is the
 * larger of the floor and the budget without a margin and the budget plus
 * the margin with one, never below the budget; a spinning copy is killed
 * at budget plus margin, not at the floor.
 * [ForkedQuery.valid_within] gives back a proof as [`Valid], a refutation or
 * an undecided answer as [`Unknown], and a question that does not return as
 * [`Timeout] within its budget, the copy reaped.
 * [SolveDeadline.cap_ms_strict] caps a budget only under a strict deadline.
 * [TruthTable.eval_pred_aux] asks the solver nothing once a strict
 * deadline has passed: a guarded cell that the solver decides true is
 * [Some true] with no deadline, after a non-strict one has passed (the
 * default path is unchanged) and before a strict one passes, and [None]
 * after it; a ground cell, decided by evaluation, stays [Some true].
 *
 *   dune build test/stall_bounds.exe && ./_build/default/test/stall_bounds.exe *)

open Core
open Ast
open Ast.LogicOld
open PCSatCommon

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "FAILED: %s\n" name)

let elapsed started =
  Common.PhaseTime.now () -. started

let no_child_left () =
  match Core_unix.wait_nohang `Any with
  | exception Core_unix.Unix_error (Core_unix.ECHILD, _, _) -> true
  | _ -> false

let () =
  (* values come back *)
  check "an integer comes back"
    (Option.equal Int.equal
       (ForkedQuery.run ~ms:5000 (fun () -> 6 * 7))
       (Some 42));
  check "a string comes back"
    (Option.equal String.equal
       (ForkedQuery.run ~ms:5000 (fun () -> String.make 100_000 'x'))
       (Some (String.make 100_000 'x')));
  check "a verdict variant comes back"
    (match ForkedQuery.run ~ms:5000 (fun () -> `U) with
    | Some `U -> true
    | _ -> false);
  check "no child after answers" (no_child_left ());
  (* a copy that does not return *)
  let started = Common.PhaseTime.now () in
  let r =
    ForkedQuery.run ~ms:300 (fun () ->
        let rec spin n = if n < 0 then n else spin (n + 1) in
        spin 0)
  in
  let t = elapsed started in
  check "a looping copy answers None" (Option.is_none r);
  check "a looping copy is given up on within the budget"
    (Float.(t >= 0.25) && Float.(t < 2.0));
  check "the looping copy is reaped" (no_child_left ());
  (* the kill budget *)
  let km = ForkedQuery.kill_ms in
  check "no kill budget: the query's budget"
    (km ~kill_ms:None ~timeout:(Some 5000) = 5000);
  check "no kill budget, no query budget: 10 s"
    (km ~kill_ms:None ~timeout:None = 10000);
  check "a longer kill budget is used"
    (km ~kill_ms:(Some 60000) ~timeout:(Some 5000) = 60000);
  check "a shorter kill budget never shortens the query's budget"
    (km ~kill_ms:(Some 1000) ~timeout:(Some 5000) = 5000);
  check "a kill budget beside no query budget"
    (km ~kill_ms:(Some 30000) ~timeout:None = 30000);
  let slow () =
    ignore (Core_unix.nanosleep 0.6 : float);
    7
  in
  check "a slow copy is cut off at the query's budget"
    (Option.is_none
       (ForkedQuery.run ~ms:(km ~kill_ms:None ~timeout:(Some 200)) slow));
  check "a slow copy comes back under the kill budget"
    (Option.equal Int.equal
       (ForkedQuery.run ~ms:(km ~kill_ms:(Some 5000) ~timeout:(Some 200)) slow)
       (Some 7));
  check "no child after the slow copies" (no_child_left ());
  (* a copy that raises *)
  check "a raising copy answers None"
    (Option.is_none (ForkedQuery.run ~ms:5000 (fun () -> failwith "raised")));
  (* side effects stay in the copy *)
  let cell = ref 0 in
  ignore
    (ForkedQuery.run ~ms:5000 (fun () ->
         cell := 1;
         !cell)
      : int option);
  check "the parent's state is untouched" (!cell = 0);
  (* a Z3 question of the shape that may not return, asked in a copy *)
  let seq = T_seq.SSeq T_int.SInt in
  let s = Ident.mk_fresh_tvar () in
  let len = T_seq.mk_len T_int.SInt (Term.mk_var s seq) in
  let valid =
    Formula.mk_forall [ (s, seq) ] (Formula.geq len (T_int.zero ()))
  in
  let invalid =
    Formula.mk_forall [ (s, seq) ] (Formula.geq len (T_int.mk_int (Z.of_int 1)))
  in
  check "the questions have the refused shape"
    (Z3Smt.Z3interface.may_not_return (Formula.mk_neg valid)
    && Z3Smt.Z3interface.may_not_return (Formula.mk_neg invalid));
  let verdict phi =
    match
      Z3Smt.Z3interface.check_sat ~id:None ~timeout:None Map.Poly.empty
        [ Formula.mk_neg phi ]
    with
    | `Sat _ -> `S
    | `Unsat -> `U
    | `Timeout -> `T
    | `Unknown _ -> `K
  in
  let same phi =
    let forked = ForkedQuery.run ~ms:10000 (fun () -> verdict phi) in
    let here = verdict phi in
    match forked with Some v -> Stdlib.( = ) v here | None -> false
  in
  check "a valid sequence universal: same verdict in the copy" (same valid);
  check "an invalid sequence universal: same verdict in the copy" (same invalid);
  check "the valid one is unsat negated" (Stdlib.( = ) (verdict valid) `U);
  check "the invalid one is sat negated" (Stdlib.( = ) (verdict invalid) `S);
  check "no child after the Z3 questions" (no_child_left ());
  (* the strict cap *)
  let open SolveDeadline in
  check "no deadline: budget kept"
    (Option.equal Int.equal (cap_ms_strict (Some 5000)) (Some 5000));
  check "no deadline: no budget kept" (Option.is_none (cap_ms_strict None));
  within ~seconds:0.2 (fun () ->
      check "loose deadline: budget kept"
        (Option.equal Int.equal (cap_ms_strict (Some 5000)) (Some 5000)));
  within ~strict_budget:true ~seconds:0.2 (fun () ->
      check "strict deadline: budget capped"
        (match cap_ms_strict (Some 5000) with
        | Some ms -> ms >= 1 && ms <= 200
        | None -> false);
      check "strict deadline: a missing budget becomes the time left"
        (match cap_ms_strict None with Some ms -> ms <= 200 | None -> false);
      check "strict deadline: a smaller budget kept"
        (Option.equal Int.equal (cap_ms_strict (Some 3)) (Some 3)));
  (* the truth table's evaluation under a strict deadline: a ground cell is
     decided by evaluation, a guarded one needs the solver *)
  let x = Ident.mk_fresh_tvar () and y = Ident.mk_fresh_tvar () in
  let qual = Formula.geq (Term.mk_var x T_int.SInt) (T_int.zero ()) in
  let ground =
    ( Map.Poly.empty,
      Formula.mk_true (),
      [ T_int.SInt ],
      [ T_int.mk_int (Z.of_int 1) ] )
  in
  let guarded =
    ( Map.Poly.singleton y T_int.SInt,
      Formula.geq (Term.mk_var y T_int.SInt) (T_int.mk_int (Z.of_int 2)),
      [ T_int.SInt ],
      [ Term.mk_var y T_int.SInt ] )
  in
  let eval atom =
    TruthTable.eval_pred_aux
      ~print:(fun _ -> ())
      ~id:None Map.Poly.empty Map.Poly.empty
      ([ (x, T_int.SInt) ], qual)
      atom
  in
  let is_some_true r = Option.equal Bool.equal r (Some true) in
  check "no deadline: ground cell true" (is_some_true (eval ground));
  check "no deadline: guarded cell true" (is_some_true (eval guarded));
  within ~seconds:0.01 (fun () ->
      ignore (Core_unix.nanosleep 0.03 : float);
      check "past a loose deadline: guarded cell still asked"
        (is_some_true (eval guarded)));
  within ~strict_budget:true ~seconds:10. (fun () ->
      check "before a strict deadline: guarded cell asked"
        (is_some_true (eval guarded)));
  (* a guarded cell never asked before: the evaluator records every answer,
     so the check must use a question it has not seen *)
  let z = Ident.mk_fresh_tvar () in
  let fresh_guarded =
    ( Map.Poly.singleton z T_int.SInt,
      Formula.geq (Term.mk_var z T_int.SInt) (T_int.mk_int (Z.of_int 3)),
      [ T_int.SInt ],
      [ Term.mk_var z T_int.SInt ] )
  in
  within ~strict_budget:true ~seconds:0.01 (fun () ->
      ignore (Core_unix.nanosleep 0.03 : float);
      check "past a strict deadline: ground cell still evaluated"
        (is_some_true (eval ground));
      check "past a strict deadline: guarded cell not asked"
        (Option.is_none (eval fresh_guarded)));
  check "an unasked cell is not recorded as not valid"
    (is_some_true (eval fresh_guarded));
  (* [ForkedQuery.valid_within] (the zero-unknown verdict's
     [zero_unknown.external.fork_seqinst]): only a proof comes back as
     [`Valid]; a refutation and an undecided answer are [`Unknown]; a question
     that does not return is killed within its budget as [`Timeout] *)
  let vw ask = ForkedQuery.valid_within ~ms:2000 ask in
  check "valid_within: a proof is `Valid"
    (match vw (fun () -> `Valid) with `Valid -> true | _ -> false);
  check "valid_within: a refutation is undecided, not `Valid"
    (match vw (fun () -> `Invalid ()) with `Unknown _ -> true | _ -> false);
  check "valid_within: an undecided answer keeps its reason"
    (match vw (fun () -> `Unknown "r") with
    | `Unknown r -> String.equal r "r"
    | _ -> false);
  check "valid_within: a timeout is `Timeout"
    (match vw (fun () -> `Timeout) with `Timeout -> true | _ -> false);
  let started = Common.PhaseTime.now () in
  let r =
    vw (fun () ->
        let rec spin () = if true then spin () else `Valid in
        spin ())
  in
  check "valid_within: a question that does not return is killed as `Timeout"
    (match r with `Timeout -> true | _ -> false);
  check "valid_within: ... within its budget"
    Float.(elapsed started < 4.0);
  check "valid_within: ... and reaped" (no_child_left ());
  (* [fallback_unless_invalid]: a copy's invalid answer skips the fallback
     only with the switch; every other answer reaches it as before *)
  let calls = ref 0 in
  let fb a = incr calls; a in
  let inv = vw (fun () -> `Invalid ()) in
  check "valid_within: an invalid answer carries the invalid reason"
    (match inv with `Unknown r -> ForkedQuery.is_invalid_reason r | _ -> false);
  calls := 0;
  ignore (ForkedQuery.fallback_unless_invalid ~skip:true ~fallback:fb inv);
  check "fallback_unless_invalid: a forked invalid answer skips it" (!calls = 0);
  calls := 0;
  ignore (ForkedQuery.fallback_unless_invalid ~skip:false ~fallback:fb inv);
  check "fallback_unless_invalid: switch off, the fallback is asked" (!calls = 1);
  calls := 0;
  List.iter
    [ `Unknown "r"; `Timeout; `Valid ]
    ~f:(fun a ->
      ignore (ForkedQuery.fallback_unless_invalid ~skip:true ~fallback:fb a));
  check "fallback_unless_invalid: other answers reach the fallback"
    (!calls = 3);
  (* [ladder_kill_ms]: without a margin the larger of the floor and the
     budget (as before); with one the budget plus the margin, whatever the
     floor, never below the budget *)
  let lk = ForkedQuery.ladder_kill_ms in
  check "ladder_kill_ms: no margin, a floor above the budget wins"
    (lk ~floor:15000 ~margin:None ~timeout:5000 = 15000);
  check "ladder_kill_ms: no margin, a floor below the budget"
    (lk ~floor:1000 ~margin:None ~timeout:5000 = 5000);
  check "ladder_kill_ms: a margin over the first pass's budget"
    (lk ~floor:15000 ~margin:(Some 500) ~timeout:5000 = 5500);
  check "ladder_kill_ms: a margin over the full budget"
    (lk ~floor:15000 ~margin:(Some 500) ~timeout:10000 = 10500);
  check "ladder_kill_ms: a zero margin is the budget"
    (lk ~floor:15000 ~margin:(Some 0) ~timeout:2000 = 2000);
  check "ladder_kill_ms: a negative margin never shortens the budget"
    (lk ~floor:15000 ~margin:(Some (-700)) ~timeout:2000 = 2000);
  check "ladder_kill_ms: never below the budget"
    (List.for_all [ None; Some 0; Some 300; Some (-5) ] ~f:(fun margin ->
         List.for_all [ 0; 1000; 20000 ] ~f:(fun floor ->
             List.for_all [ 100; 5000; 10000 ] ~f:(fun timeout ->
                 lk ~floor ~margin ~timeout >= timeout))));
  (* the kill holds on a copy: a question that spins is given up on at the
     first pass's budget plus the margin, not at the floor *)
  let started = Common.PhaseTime.now () in
  let r =
    ForkedQuery.valid_within
      ~ms:(lk ~floor:15000 ~margin:(Some 200) ~timeout:300)
      (fun () ->
        let rec spin () = if true then spin () else `Valid in
        spin ())
  in
  check "ladder_kill_ms: a spinning copy is killed at budget plus margin"
    ((match r with `Timeout -> true | _ -> false)
    && Float.(elapsed started < 3.0));
  check "ladder_kill_ms: ... and reaped" (no_child_left ());
  Z3Smt.Z3interface.set_runaway_fork_margin_ms (Some 700);
  Z3Smt.Z3interface.with_runaway_fork_margin None (fun () ->
      check "an explicit runaway policy overrides the legacy margin"
        (Option.is_none
           (Z3Smt.Z3interface.current_runaway_fork_margin ()));
      Z3Smt.Z3interface.with_runaway_fork_margin (Some 200) (fun () ->
          check "a nested runaway margin is active"
            (Option.equal Int.equal
               (Z3Smt.Z3interface.current_runaway_fork_margin ())
               (Some 200)));
      check "the enclosing runaway policy is restored"
        (Option.is_none
           (Z3Smt.Z3interface.current_runaway_fork_margin ())));
  printf "stall_bounds: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
