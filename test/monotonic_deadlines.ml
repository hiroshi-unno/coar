(* Does the clock of every duration and deadline ([Common.Clock]) keep its
 * contract?
 *
 *   - by default it is CLOCK_MONOTONIC: a strict nested deadline
 *     ([SolveDeadline.within]) of 0.3 s has not fired at 0.25 s of real
 *     elapsed time and has fired at 0.35 s, so it fires after, not before,
 *     its duration; and a remainder computed from it ([remaining_ms_strict],
 *     the value every probe budget derived from [SolveDeadline] takes) is the
 *     budget minus the elapsed time, as it was on the time of day when no
 *     step falls inside -- the values are unchanged, only the steps are gone;
 *   - with a fixed stand-in clock (the test-only time of day), the budgets
 *     derived from [SolveDeadline] are exactly the arithmetic of the budget:
 *     1000 ms at the start, 500 ms after 0.5 s of the stand-in, expired at 1 s;
 *   - off (test-only), with no stand-in installed: each reader returns what the call it
 *     replaced returns ([now_s] the time of day, [now_float] [Time_float.now],
 *     [now_ns] [Time_ns.now], [time_s] [Core_unix.time]);
 *   - off, with a stand-in time of day that a test steps forward by 3 s (what
 *     a host's time synchronisation does to a slow guest clock): a duration
 *     read across the step includes it, and a strict nested deadline
 *     ([SolveDeadline.within]) of 1 s has passed after it -- the old
 *     behaviour, reproduced;
 *   - on: the same step changes nothing -- the duration is the elapsed time,
 *     the deadline has not passed and its remainder is at most its budget --
 *     and the four readers agree with each other and with [PhaseTime.now].
 * No solver runs.
 *
 *   dune build test/monotonic_deadlines.exe && ./_build/default/test/monotonic_deadlines.exe *)

open Core
open PCSatCommon

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "FAILED: %s\n" name)

let close ?(eps = 0.05) a b = Float.(abs (a -. b) <= eps)
let fs t = Time_float.Span.to_sec (Time_float.to_span_since_epoch t)
let ns t = Float.of_int (Time_ns.to_int_ns_since_epoch t) /. 1e9
let sleep s = ignore (Core_unix.nanosleep s)

(* a stand-in time of day: the real one plus [offset], which [step] moves *)
let offset = ref 0.
let fake () = Core_unix.gettimeofday () +. !offset
let step () = offset := !offset +. 3.

let duration_across_step () =
  let t0 = Common.Clock.now_s () in
  sleep 0.05;
  step ();
  Common.Clock.now_s () -. t0

let float_duration_across_step () =
  let t0 = Common.Clock.now_float () in
  step ();
  Time_float.Span.to_sec (Time_float.diff (Common.Clock.now_float ()) t0)

let ns_duration_across_step () =
  let t0 = Common.Clock.now_ns () in
  step ();
  Time_ns.Span.to_sec (Time_ns.diff (Common.Clock.now_ns ()) t0)

let deadline_across_step () =
  SolveDeadline.within ~strict_budget:true ~seconds:1. (fun () ->
      step ();
      (SolveDeadline.expired_strict (), SolveDeadline.remaining_ms_strict ()))

(* the deadline fires after, not before, its duration on the real clock *)
let fires_after_duration () =
  SolveDeadline.within ~strict_budget:true ~seconds:0.3 (fun () ->
      let r0 = SolveDeadline.remaining_ms_strict () in
      sleep 0.25;
      let early = SolveDeadline.expired_strict () in
      sleep 0.1;
      (r0, early, SolveDeadline.expired_strict ()))

(* the budgets derived from [SolveDeadline] under a fixed stand-in clock *)
let derived_budgets () =
  let now = ref 1000. in
  Common.Clock.set_monotonic false;
  Common.Clock.set_time_of_day_source (Some (fun () -> !now));
  let r =
    SolveDeadline.within ~strict_budget:true ~seconds:1. (fun () ->
        let a = SolveDeadline.remaining_ms_strict () in
        now := !now +. 0.5;
        let b = SolveDeadline.remaining_ms_strict () in
        now := !now +. 0.5;
        (a, b, SolveDeadline.expired_strict ()))
  in
  Common.Clock.set_time_of_day_source None;
  Common.Clock.set_monotonic true;
  r

let () =
  check "default: monotonic" (Common.Clock.is_monotonic ());
  check "default: now_s is CLOCK_MONOTONIC"
    (close ~eps:0.01 (Common.Clock.now_s ()) (Common.PhaseTime.now ()));
  (match fires_after_duration () with
  | Some r0, early, late ->
      check "default: the remainder starts at the budget" (r0 > 250 && r0 <= 300);
      check "default: not fired before its duration" (not early);
      check "default: fired after its duration" late
  | None, _, _ -> check "default: a strict remainder" false);
  (match derived_budgets () with
  | Some a, Some b, expired ->
      check "fixed clock: the remainder at the start is the budget" (a = 1000);
      check "fixed clock: the remainder after 0.5 s is 500 ms" (b = 500);
      check "fixed clock: expired exactly at the budget" expired
  | _ -> check "fixed clock: strict remainders" false);
  check "fixed clock: the default restored" (Common.Clock.is_monotonic ());
  Common.Clock.set_monotonic false;
  (* off, no stand-in: the replaced calls *)
  check "off: now_s is the time of day"
    (close (Common.Clock.now_s ()) (Core_unix.gettimeofday ()));
  check "off: now_float is Time_float.now"
    (close (fs (Common.Clock.now_float ())) (fs (Time_float.now ())));
  check "off: now_ns is Time_ns.now"
    (close (ns (Common.Clock.now_ns ())) (ns (Time_ns.now ())));
  check "off: time_s is Core_unix.time"
    (close ~eps:1. (Common.Clock.time_s ()) (Core_unix.time ()));
  check "off: time_s is whole seconds"
    Float.(Common.Clock.time_s () = round_down (Common.Clock.time_s ()));
  (* off, with a stepped stand-in: the old reads *)
  Common.Clock.set_time_of_day_source (Some fake);
  check "off, stepped: the duration includes the step"
    Float.(duration_across_step () >= 3.);
  check "off, stepped: the Time_float duration includes the step"
    Float.(float_duration_across_step () >= 3.);
  check "off, stepped: the Time_ns duration includes the step"
    Float.(ns_duration_across_step () >= 3.);
  (match deadline_across_step () with
  | expired, Some 1 -> check "off, stepped: the 1 s deadline has fired" expired
  | _ -> check "off, stepped: the remainder floored at 1 ms" false);
  (* on: the same steps change nothing *)
  Common.Clock.set_monotonic true;
  let d = duration_across_step () in
  check "on, stepped: the duration is the elapsed time"
    Float.(d >= 0.04 && d < 1.);
  check "on, stepped: the Time_float duration is unaffected"
    Float.(float_duration_across_step () < 1.);
  check "on, stepped: the Time_ns duration is unaffected"
    Float.(ns_duration_across_step () < 1.);
  (match deadline_across_step () with
  | expired, Some ms ->
      check "on, stepped: the 1 s deadline has not fired" (not expired);
      check "on, stepped: the remainder is within the budget"
        (ms > 500 && ms <= 1000)
  | _, None -> check "on, stepped: a remainder" false);
  let s = Common.Clock.now_s () in
  check "on: now_float agrees" (close (fs (Common.Clock.now_float ())) s);
  check "on: now_ns agrees" (close (ns (Common.Clock.now_ns ())) s);
  check "on: time_s agrees" (close (Common.Clock.time_s ()) s);
  check "on: the account's clock agrees" (close (Common.PhaseTime.now ()) s);
  Common.Clock.set_time_of_day_source None;
  printf "monotonic_deadlines: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
