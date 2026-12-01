let check label cond = if not cond then failwith label
let counters () = List.init 6 (fun i -> ref (100 + i))
let values cs = List.map (fun c -> !c) cs

let test_rollback delta =
  for fail_after = 1 to 6 do
    let lock = Mutex.create () in
    let cs = counters () in
    let before = values cs in
    (match
       Common.MemProfile.with_counter_deltas lock cs delta
         ~after_delta:(fun n ->
           if n = fail_after then raise Common.Timer.Timeout)
         (fun () -> failwith "unreached")
     with
    | exception Common.Timer.Timeout -> ()
    | _ -> failwith "counter transaction swallowed the injected exception");
    check "counter transaction left a partial delta" (values cs = before);
    check "counter transaction left its mutex held"
      (Common.MemProfile.with_profile_lock lock (fun () -> true))
  done;
  List.iter (fun exn ->
      let lock = Mutex.create () in
      let cs = counters () in
      let before = values cs in
      (match
         Common.MemProfile.with_counter_deltas lock cs delta (fun () -> raise exn)
       with
      | exception caught when caught == exn -> ()
      | _ -> failwith "counter transaction changed a callback exception");
      check "counter transaction committed before returning its token"
        (values cs = before))
    [ Sys.Break; Common.Timer.Timeout ]

let signal_is_blocked signal mask = List.exists (( = ) signal) mask

let test_mask_restoration () =
  let before = Unix.sigprocmask Unix.SIG_BLOCK [] in
  let lock = Mutex.create () in
  let cs = counters () in
  ignore
    (Common.MemProfile.with_counter_deltas lock cs 7 (fun () ->
         check "SIGALRM was not blocked during a counter transaction"
           (signal_is_blocked Sys.sigalrm (Unix.sigprocmask Unix.SIG_BLOCK []));
         check "SIGINT was not blocked during a counter transaction"
           (signal_is_blocked Sys.sigint (Unix.sigprocmask Unix.SIG_BLOCK []));
         check "SIGVTALRM was not blocked during a counter transaction"
           (signal_is_blocked Sys.sigvtalrm
              (Unix.sigprocmask Unix.SIG_BLOCK []));
         17));
  let after = Unix.sigprocmask Unix.SIG_BLOCK [] in
  check "counter transaction did not restore the SIGALRM mask"
    (signal_is_blocked Sys.sigalrm before = signal_is_blocked Sys.sigalrm after);
  check "counter transaction did not restore the SIGINT mask"
    (signal_is_blocked Sys.sigint before = signal_is_blocked Sys.sigint after);
  check "counter transaction did not restore the SIGVTALRM mask"
    (signal_is_blocked Sys.sigvtalrm before
    = signal_is_blocked Sys.sigvtalrm after)

let test_full_major_state () =
  let lock = Mutex.create () in
  let state : Common.MemProfile.full_major_state =
    { last = 10.; due = None; busy = false }
  in
  check "eligible full-major collection was not admitted"
    (Common.MemProfile.admit_full_major lock state ~secs:5. ~now:20.
    = Common.MemProfile.Full_major_collect);
  check "a second full-major collection was admitted"
    (Common.MemProfile.admit_full_major lock state ~secs:5. ~now:30.
    = Common.MemProfile.Full_major_idle);
  Common.MemProfile.run_full_major_collection lock state ~started:20.
    ~now:(fun () -> 21.)
    (fun () -> ());
  check "normal full-major publication left ownership set" (not state.busy);
  check "normal full-major publication did not record its finish"
    (state.last = 21. && state.due = Some (23., 1.));
  check "a stale timestamp admitted a full-major collection"
    (Common.MemProfile.admit_full_major lock state ~secs:5. ~now:20.
    = Common.MemProfile.Full_major_idle);
  check "the due dump was not admitted"
    (Common.MemProfile.admit_full_major lock state ~secs:5. ~now:23.
    = Common.MemProfile.Full_major_dump 1.);

  state.last <- 0.;
  state.due <- None;
  state.busy <- false;
  let admitted = Atomic.make 0 in
  let start = Atomic.make false in
  let workers =
    List.init 16 (fun _ ->
        Thread.create
          (fun () ->
            while not (Atomic.get start) do
              Thread.yield ()
            done;
            match
              Common.MemProfile.admit_full_major lock state ~secs:1. ~now:50.
            with
            | Common.MemProfile.Full_major_collect -> Atomic.incr admitted
            | Common.MemProfile.Full_major_idle -> ()
            | Common.MemProfile.Full_major_dump _ ->
                failwith "unexpected due dump")
          ())
  in
  Atomic.set start true;
  List.iter Thread.join workers;
  check "concurrent admission did not select exactly one collector"
    (Atomic.get admitted = 1);
  Common.MemProfile.cancel_full_major lock state;
  check "cancelled full-major ownership could not be reacquired"
    (Common.MemProfile.admit_full_major lock state ~secs:1. ~now:50.
    = Common.MemProfile.Full_major_collect)

let test_collection_cleanup exn =
  let lock = Mutex.create () in
  let state : Common.MemProfile.full_major_state =
    { last = 0.; due = None; busy = false }
  in
  check "full-major exception test could not acquire ownership"
    (Common.MemProfile.admit_full_major lock state ~secs:1. ~now:2.
    = Common.MemProfile.Full_major_collect);
  (match
     Common.MemProfile.run_full_major_collection lock state ~started:2.
       ~now:(fun () -> 3.)
       (fun () -> raise exn)
   with
  | exception caught when caught == exn -> ()
  | _ -> failwith "full-major cycle changed an asynchronous exception");
  check "full-major cycle left ownership set after an exception"
    (not state.busy);
  check "full-major cycle could not reacquire after an exception"
    (Common.MemProfile.admit_full_major lock state ~secs:1. ~now:2.
    = Common.MemProfile.Full_major_collect)

let () =
  test_rollback 9;
  test_rollback (-9);
  test_mask_restoration ();
  test_full_major_state ();
  test_collection_cleanup Sys.Break;
  test_collection_cleanup Common.Timer.Timeout;
  Printf.printf
    "memprofile consistency: counter rollback and full-major admission passed\n"
