let () =
  let out = Filename.temp_file "athena_process_stop" ".out" in
  Fun.protect
    ~finally:(fun () -> try Sys.remove out with Sys_error _ -> ())
    (fun () ->
      let pid =
        Athena.Process.spawn_session "/bin/sh"
          [ "-c"; "trap '' TERM; sleep 30 & wait" ] ~stdout:out
      in
      ignore (Unix.select [] [] [] 0.1);
      let started = Unix.gettimeofday () in
      Athena.Process.stop pid;
      let elapsed = Unix.gettimeofday () -. started in
      let reaped = Athena.Process.ended pid in
      let rec group_gone_until deadline =
        let gone =
          try
            Unix.kill (-pid) 0;
            false
          with Unix.Unix_error (Unix.ESRCH, _, _) -> true
        in
        if gone || Unix.gettimeofday () >= deadline then gone
        else (
          ignore (Unix.select [] [] [] 0.02);
          group_gone_until deadline)
      in
      let group_gone = group_gone_until (started +. 2.) in
      Printf.printf "elapsed:%.3f reaped:%b group-gone:%b\n" elapsed reaped
        group_gone;
      if elapsed >= 2. || not reaped || not group_gone then exit 1)
