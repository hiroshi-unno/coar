let check label cond = if not cond then failwith label

let () =
  let lock = Mutex.create () in

  let interrupt exn =
    match Common.MemProfile.with_profile_lock lock (fun () -> raise exn) with
    | exception caught when caught == exn -> ()
    | _ -> failwith "profile lock changed an asynchronous exception"
  in
  interrupt Sys.Break;
  check "profile lock stayed held after Sys.Break"
    (Common.MemProfile.with_profile_lock lock (fun () -> 11) = 11);
  interrupt Common.Timer.Timeout;
  check "profile lock stayed held after Timer.Timeout"
    (Common.MemProfile.with_profile_lock lock (fun () -> 13) = 13);

  let exercise_cycle exn =
    let state : Common.MemProfile.full_major_state =
      { last = 0.; due = None; busy = false }
    in
    check "full-major cycle was refused"
      (Common.MemProfile.admit_full_major lock state ~secs:1. ~now:2.
      = Common.MemProfile.Full_major_collect);
    (match
       Common.MemProfile.run_full_major_collection lock state ~started:2.
         ~now:(fun () -> 3.)
         (fun () -> raise exn)
     with
    | exception caught when caught == exn -> ()
    | _ -> failwith "full-major cycle changed an asynchronous exception");
    check "full-major cycle left its ownership bit set" (not state.busy);
    check "full-major cycle could not be acquired after interruption"
      (Common.MemProfile.admit_full_major lock state ~secs:1. ~now:2.
      = Common.MemProfile.Full_major_collect)
  in
  exercise_cycle Sys.Break;
  exercise_cycle Common.Timer.Timeout;

  let normal : Common.MemProfile.full_major_state =
    { last = 0.; due = None; busy = false }
  in
  check "normal full-major cycle was refused"
    (Common.MemProfile.admit_full_major lock normal ~secs:1. ~now:2.
    = Common.MemProfile.Full_major_collect);
  Common.MemProfile.run_full_major_collection lock normal ~started:2.
    ~now:(fun () -> 4.)
    (fun () -> ());
  check "normal full-major cycle was not published"
    (normal.last = 4. && normal.due = Some (6., 2.) && not normal.busy);
  Printf.printf
    "memprofile async cleanup: lock and collection cycle recovered\n"
