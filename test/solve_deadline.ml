(* Does a nested solve's deadline reach inside a phase only when asked?
 *
 * [SolveDeadline.within ~strict_budget] sets the deadline a nested
 * constraint-solving run is given.  Checked here:
 *   - no deadline: [expired], [expired_strict] false, [remaining_ms_strict]
 *     [None];
 *   - a non-strict deadline is invisible to the strict readers, before and
 *     after it passes -- the default behaviour the switch must leave alone;
 *   - a strict deadline gives at most its own milliseconds, at least 1, and
 *     [expired_strict] once it has passed;
 *   - a strict run nested in a non-strict one is strict, a non-strict run
 *     nested in a strict one stays strict (strictness only accumulates, as the
 *     deadline only shortens), and both are restored on return and on raise;
 *   - [~after_first_round]: the shorter deadline is not in force before
 *     [round_ended ()] (the first round is bounded by [seconds] alone), is in
 *     force after it, never extends a shorter enclosing deadline, and is
 *     restored with the others; [round_ended ()] outside such a run changes
 *     nothing.
 *   - budget capping preserves a non-strict caller's budget; expired strict
 *     readers still return 1 ms, so callers must check expiry before asking;
 *   - a pending round deadline belongs to its bracket and is restored after
 *     an inner exception, including after that inner round consumes its own.
 * No solver runs. Added controls use already-past deadlines, without sleeps.
 *
 *   dune build test/solve_deadline.exe && ./_build/default/test/solve_deadline.exe *)

open Core
open PCSatCommon

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "FAILED: %s\n" name)

let sleep s = ignore (Core_unix.nanosleep s)

exception Deadline_test

(* Zero is the solver interface's unbounded spelling. Deterministic controls
 * cover the cap itself and its composition with the truth-table budget. *)
let zero_budget_contract () =
  let open SolveDeadline in
  let clock = !Common.Clock.time_of_day_source in
  let monotonic = Common.Clock.is_monotonic () in
  let cap ms expected = Option.equal Int.equal (cap_ms_strict ms) expected in
  Exn.protect
    ~finally:(fun () ->
      Common.Clock.set_time_of_day_source clock;
      Common.Clock.set_monotonic monotonic)
    ~f:(fun () ->
      Common.Clock.set_monotonic false;
      Common.Clock.set_time_of_day_source (Some (fun () -> 1000.));
      check "zero: outside strict context remains unbounded"
        (cap (Some 0) (Some 0));
      check "zero: absent budget outside remains absent" (cap None None);
      within ~seconds:1. (fun () ->
          check "zero: live loose context remains unbounded"
            (cap (Some 0) (Some 0)));
      within ~seconds:(-1.) (fun () ->
          check "zero: expired loose context remains unbounded"
            (cap (Some 0) (Some 0)));
      within ~strict_budget:true ~seconds:1. (fun () ->
          check "zero: live strict cap takes remainder"
            (cap (Some 0) (Some 1000));
          check "zero: absent strict cap takes remainder" (cap None (Some 1000));
          check "zero: smaller positive budget retained"
            (cap (Some 17) (Some 17));
          check "zero: larger positive budget capped"
            (cap (Some 2000) (Some 1000));
          check "zero: negative invalid input remains unchanged"
            (cap (Some (-5)) (Some (-5)));
          TruthTable.with_valid_budget (Some 0) (fun () ->
              check "zero: truth-table API preserves explicit zero"
                (Option.equal Int.equal
                   (TruthTable.valid_budget_ms ())
                   (Some 0));
              check "zero: composed truth-table live cap takes remainder"
                (cap (TruthTable.valid_budget_ms ()) (Some 1000)));
          check "zero: truth-table budget restores after return"
            (Option.is_none (TruthTable.valid_budget_ms ()));
          within ~strict_budget:true ~seconds:0.5 (fun () ->
              check "zero: shorter inner cap takes remainder"
                (cap (Some 0) (Some 500)));
          check "zero: outer cap restores" (cap None (Some 1000)));
      within ~strict_budget:true ~seconds:(-1.) (fun () ->
          check "zero: expired strict cap floored at one"
            (cap (Some 0) (Some 1));
          check "zero: expired strict None floored at one" (cap None (Some 1));
          TruthTable.with_valid_budget (Some 0) (fun () ->
              check "zero: composed truth-table expired cap floored at one"
                (cap (TruthTable.valid_budget_ms ()) (Some 1))));
      check "zero: deadline restores" (not (active ()));
      check "zero: strictness restores"
        (Option.is_none (remaining_ms_strict ())));
  check "zero: clock source restores"
    (phys_equal !Common.Clock.time_of_day_source clock);
  check "zero: clock mode restores"
    (Bool.equal (Common.Clock.is_monotonic ()) monotonic)

let () =
  let open SolveDeadline in
  check "none: not expired" (not (expired ()));
  check "none: not strict-expired" (not (expired_strict ()));
  check "none: no remaining" (Option.is_none (remaining_ms_strict ()));
  within ~seconds:0.05 (fun () ->
      check "loose: no remaining" (Option.is_none (remaining_ms_strict ()));
      sleep 0.08;
      check "loose: expired" (expired ());
      check "loose: not strict-expired" (not (expired_strict ())));
  within ~strict_budget:true ~seconds:0.2 (fun () ->
      (match remaining_ms_strict () with
      | Some ms -> check "strict: remaining within budget" (ms >= 1 && ms <= 200)
      | None -> check "strict: remaining given" false);
      check "strict: not yet expired" (not (expired_strict ()));
      within ~seconds:10. (fun () ->
          check "loose inside strict stays strict"
            (Option.is_some (remaining_ms_strict ())));
      sleep 0.25;
      check "strict: expired" (expired_strict ());
      check "strict: remaining floored at 1"
        (Option.equal Int.equal (remaining_ms_strict ()) (Some 1)));
  check "restored after return" (Option.is_none (remaining_ms_strict ()));
  within ~seconds:10. (fun () ->
      within ~strict_budget:true ~seconds:10. (fun () ->
          check "strict inside loose is strict"
            (Option.is_some (remaining_ms_strict ())));
      check "loose restored after inner strict"
        (Option.is_none (remaining_ms_strict ())));
  (try within ~strict_budget:true ~seconds:10. (fun () -> failwith "raised")
   with Failure _ -> ());
  check "restored after raise" (Option.is_none (remaining_ms_strict ()));
  check "restored: not expired" (not (expired ()));
  round_ended ();
  check "round end outside: no deadline" (not (active ()));
  within ~strict_budget:true ~after_first_round:0.05 ~seconds:10. (fun () ->
      sleep 0.08;
      check "first round: short deadline not in force" (not (expired ()));
      check "first round: long budget left"
        (match remaining_ms_strict () with
        | Some ms -> ms > 5000
        | None -> false);
      round_ended ();
      check "after round end: short deadline in force" (expired ());
      check "after round end: strict-expired" (expired_strict ()));
  check "after-first-round: restored" (not (active ()));
  within ~seconds:10. ~after_first_round:5. (fun () ->
      round_ended ();
      check "after round end, not yet passed" (not (expired ()));
      round_ended ();
      check "second round end changes nothing" (not (expired ())));
  within ~seconds:0.05 (fun () ->
      within ~seconds:10. ~after_first_round:5. (fun () ->
          round_ended ();
          sleep 0.08;
          check "pending never extends an enclosing deadline" (expired ())));
  within ~seconds:10. ~after_first_round:0.01 (fun () ->
      within ~seconds:10. (fun () ->
          sleep 0.03;
          round_ended ();
          check "inner run without pending: nothing" (not (expired ())));
      sleep 0.03;
      round_ended ();
      check "outer pending restored after inner run" (expired ()));
  check "all restored" (not (active ()));
  check "none: any remaining absent" (Option.is_none (remaining_ms ()));
  check "none: uncapped absent budget" (Option.is_none (cap_ms_strict None));
  check "none: uncapped finite budget"
    (Option.equal Int.equal (cap_ms_strict (Some 17)) (Some 17));
  within ~seconds:(-1.) (fun () ->
      check "expired loose: any remaining floored"
        (Option.equal Int.equal (remaining_ms ()) (Some 1));
      check "expired loose: absent strict cap"
        (Option.is_none (cap_ms_strict None));
      check "expired loose: finite budget unchanged"
        (Option.equal Int.equal (cap_ms_strict (Some 17)) (Some 17)));
  within ~strict_budget:true ~seconds:(-1.) (fun () ->
      check "expired strict: absent budget gets one millisecond"
        (Option.equal Int.equal (cap_ms_strict None) (Some 1));
      check "expired strict: finite budget capped at one"
        (Option.equal Int.equal (cap_ms_strict (Some 17)) (Some 1));
      within ~seconds:600. (fun () ->
          check "expired parent: inner remains expired" (expired_strict ());
          check "expired parent: inner remaining is one"
            (Option.equal Int.equal (remaining_ms ()) (Some 1)));
      check "expired parent restored after inner return" (expired_strict ()));
  within ~seconds:600. ~after_first_round:(-1.) (fun () ->
      (try
         within ~strict_budget:true ~seconds:(-1.) (fun () ->
             round_ended ();
             raise Deadline_test)
       with Deadline_test -> ());
      check "exception: outer active deadline restored" (active ());
      check "exception: outer pending not yet activated" (not (expired ()));
      check "exception: outer non-strictness restored"
        (Option.is_none (remaining_ms_strict ()));
      round_ended ();
      check "exception: outer pending restored and activated" (expired ()));
  within ~strict_budget:true ~seconds:600. ~after_first_round:(-1.) (fun () ->
      (try
         within ~seconds:600. ~after_first_round:(-1.) (fun () ->
             round_ended ();
             check "inner consumed its own pending" (expired_strict ());
             raise Deadline_test)
       with Deadline_test -> ());
      check "consumed inner: outer deadline restored" (not (expired ()));
      check "consumed inner: outer strictness restored"
        (Option.is_some (remaining_ms_strict ()));
      round_ended ();
      check "consumed inner: outer pending restored" (expired_strict ()));
  check "extended controls: all restored" (not (active ()));
  check "extended controls: strictness restored"
    (Option.is_none (remaining_ms_strict ()));
  zero_budget_contract ();
  (* a deadline is per domain: one set in another domain (MuVal's other side)
     is not seen here, and one set here is inherited by a domain spawned under
     it *)
  let started = Atomic.make false and release = Atomic.make false in
  let other =
    Domain.spawn (fun () ->
        within ~strict_budget:true ~seconds:(-1.) (fun () ->
            Atomic.set started true;
            while not (Atomic.get release) do
              Domain.cpu_relax ()
            done))
  in
  while not (Atomic.get started) do
    Domain.cpu_relax ()
  done;
  check "another domain's expired deadline is not seen" (not (expired ()));
  check "another domain's deadline leaves this one inactive" (not (active ()));
  Atomic.set release true;
  Domain.join other;
  within ~strict_budget:true ~seconds:(-1.) (fun () ->
      check "a domain spawned under a deadline inherits it"
        (Domain.join (Domain.spawn expired_strict)));
  printf "solve_deadline: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
