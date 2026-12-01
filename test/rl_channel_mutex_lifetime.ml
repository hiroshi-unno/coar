(* The reinforcement-learning channel is shared by solver domains.  Its
   production scope helper must release ownership when asynchronous exceptions
   leave a transaction, and it must exclude concurrent transactions.

     dune build test/rl_channel_mutex_lifetime.exe &&
       ./_build/default/test/rl_channel_mutex_lifetime.exe *)

open Core

let workers = 8
let calls = 200

let interrupted_by_break () =
  match PCSatCommon.RLConfig.with_lock (fun () -> raise Sys_unix.Break) with
  | exception Sys_unix.Break -> true
  | () -> false

let interrupted_by_timeout () =
  match
    PCSatCommon.RLConfig.with_lock (fun () -> raise Common.Timer.Timeout)
  with
  | exception Common.Timer.Timeout -> true
  | () -> false

let () =
  let break_released = interrupted_by_break () in
  PCSatCommon.RLConfig.with_lock (fun () -> ());
  let timeout_released = interrupted_by_timeout () in
  PCSatCommon.RLConfig.with_lock (fun () -> ());
  let occupied = Atomic.make false in
  let failures = Atomic.make 0 in
  let ready = Atomic.make 0 in
  let start = Atomic.make false in
  let work () =
    Atomic.incr ready;
    while not (Atomic.get start) do
      Domain.cpu_relax ()
    done;
    for _ = 1 to calls do
      PCSatCommon.RLConfig.with_lock (fun () ->
          if Atomic.exchange occupied true then Atomic.incr failures;
          Caml_threads.Thread.delay 0.00001;
          if not (Atomic.exchange occupied false) then Atomic.incr failures)
    done
  in
  let domains = List.init workers ~f:(fun _ -> Domain.spawn work) in
  while Atomic.get ready <> workers do
    Domain.cpu_relax ()
  done;
  Atomic.set start true;
  List.iter domains ~f:Domain.join;
  let exclusion_failures = Atomic.get failures in
  printf "Sys.Break released lock: %b\n" break_released;
  printf "Timer.Timeout released lock: %b\n" timeout_released;
  printf "concurrent exclusion failures: %d\n" exclusion_failures;
  printf "3 RL mutex checks, %d failures\n"
    (Bool.to_int (not break_released)
    + Bool.to_int (not timeout_released)
    + Bool.to_int (exclusion_failures <> 0));
  if (not break_released) || (not timeout_released) || exclusion_failures <> 0
  then exit 1
