(* Does [Common.Timer.enable_timeout]'s budget end in the thread that armed it
   when another system thread is running OCaml code while that thread sits in a
   blocking call?

   OCaml runs a signal handler in whichever system thread reaches a safe point
   first.  A second thread that wakes every 50 ms (the shape of the phase
   account's watcher and a race's monitor) is where SIGALRM can land while the
   main thread is blocked; raised there, [Timeout] killed that thread and the
   main thread ran past its budget.  The check: with a 1 s budget around a
   loop of 0.3 s sleeps with SIGALRM blocked in the main thread (like a solver
   call that releases the runtime lock and that the signal does not
   interrupt), each followed by 0.1 s of OCaml work, the main thread gets [Timeout]
   within 3 s, and the second thread never sees it.  Run five times, since
   where the signal lands is a race.

     dune build test/timer_owner_thread.exe && ./_build/default/test/timer_owner_thread.exe *)

let trial ok bad k =
  let busy_saw_timeout = Atomic.make false in
  let stop = Atomic.make false in
  let busy () =
    let r = ref 0 in
    try
      while not (Atomic.get stop) do
        Thread.delay 0.05;
        r := List.length (List.init 1000 (fun i -> i + !r)) land 0xff
      done
    with Common.Timer.Timeout -> Atomic.set busy_saw_timeout true
  in
  let th = Thread.create busy () in
  let t0 = Unix.gettimeofday () in
  let outcome =
    Common.Timer.enable_timeout 1 Fun.id ignore
      (fun () ->
        let deadline = t0 +. 6.0 in
        while Unix.gettimeofday () < deadline do
          (* a solver call: the signal cannot interrupt it, so block it in
             this thread for the call, as Z3 in effect does *)
          ignore (Thread.sigmask Unix.SIG_BLOCK [ Sys.sigalrm ] : int list);
          Unix.sleepf 0.3;
          ignore (Thread.sigmask Unix.SIG_UNBLOCK [ Sys.sigalrm ] : int list);
          let t1 = Unix.gettimeofday () in
          while Unix.gettimeofday () < t1 +. 0.1 do
            ignore (Sys.opaque_identity (List.init 100 Fun.id))
          done
        done;
        `Ran_out)
      (fun _ r -> r)
      (fun _ exn ->
        match exn with Common.Timer.Timeout -> `Timeout | e -> raise e)
  in
  let elapsed = Unix.gettimeofday () -. t0 in
  Atomic.set stop true;
  Thread.join th;
  let check name b =
    if b then (incr ok; Printf.printf "ok   [%d] %s\n" k name)
    else (incr bad; Printf.printf "FAIL [%d] %s\n" k name)
  in
  check "the arming thread got Timeout" (outcome = `Timeout);
  check
    (Printf.sprintf "within 3 s of a 1 s budget (%.2f s)" elapsed)
    (elapsed < 3.0);
  check "the other thread never saw Timeout" (not (Atomic.get busy_saw_timeout))

let () =
  let ok = ref 0 and bad = ref 0 in
  for k = 1 to 5 do trial ok bad k done;
  Printf.printf "timer_owner_thread: %d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
