(* Run only in the disposable test subprocess. Observe ownership before exit,
   since process exit would hide leaked pipe descriptors and waitable children. *)
exception Read_fault

let check_read_fault pid_file solve =
  let old_gc = Gc.get () in
  Gc.set { old_gc with minor_heap_size = 2 * 1024 * 1024 };
  Gc.full_major ();
  let channel = open_out pid_file in
  output_string channel (string_of_int (Unix.getpid ()));
  close_out channel;
  let previous =
    Sys.signal Sys.sigusr1 (Sys.Signal_handle (fun _ -> raise Read_fault))
  in
  let descriptors () = Array.length (Sys.readdir "/proc/self/fd") in
  let before = descriptors () in
  let faults = ref 0 in
  Fun.protect
    ~finally:(fun () ->
      Sys.set_signal Sys.sigusr1 previous;
      Gc.set old_gc)
    (fun () ->
      for _ = 1 to 12 do
        try ignore (solve ()) with Read_fault -> incr faults
      done;
      (* The stand-in exits immediately after sending the signal. Give its
         shell/timeout parent time to finish before the nonblocking reap probe. *)
      ignore (Unix.select [] [] [] 0.2);
      let growth = descriptors () - before in
      let rec reap count =
        match Unix.waitpid [ Unix.WNOHANG ] (-1) with
        | 0, _ -> failwith "stand-in child still running at reap probe"
        | _, _ -> reap (count + 1)
        | exception Unix.Unix_error (Unix.ECHILD, _, _) -> count
      in
      let unreaped = reap 0 in
      Printf.printf
        "read-faults:%d\ndescriptor-growth:%d\nunreaped-children:%d\n" !faults
        growth unreaped)
