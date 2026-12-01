open Core

let remove path = try Sys_unix.remove path with _ -> ()

let wait_until seconds predicate =
  let deadline = Core_unix.gettimeofday () +. seconds in
  while
    (not (predicate ()))
    && Float.(Core_unix.gettimeofday () < deadline)
  do
    Caml_threads.Thread.delay 0.01
  done;
  predicate ()

let () =
  let script = Filename_unix.temp_file "coar_ext_process" ".sh" in
  let pid_file = Filename_unix.temp_file "coar_ext_process" ".pid" in
  remove pid_file;
  Common.Timer.protect
    ~finally:(fun () ->
      remove script;
      remove pid_file)
    (fun () ->
      Out_channel.write_all script
        ~data:
          "#!/bin/sh\n\
           echo $$ > \"$1\"\n\
           exec 1>&- 2>&-\n\
           trap 'exit 0' TERM\n\
           while :; do sleep 1 & wait $!; done\n";
      Core_unix.chmod script ~perm:0o700;
      let process =
        ExternalSmt.ExtProcess.start ~bin:script ~args:[ pid_file ]
          ~prefix:"coar_ext_process_query" "(check-sat)"
      in
      if
        not
          (wait_until 2.0 (fun () ->
               match Sys_unix.file_exists pid_file with
               | `Yes -> true
               | `No | `Unknown -> false))
      then
        failwith "stand-in did not start";
      let pid = In_channel.read_all pid_file |> String.strip |> Int.of_string in
      let finish_done = Atomic.make false in
      let finish_thread =
        Caml_threads.Thread.create
          (fun () ->
            ignore (ExternalSmt.ExtProcess.finish process : string);
            Atomic.set finish_done true)
          ()
      in
      Caml_threads.Thread.delay 0.2;
      let stop_done = Atomic.make false in
      let stop_thread =
        Caml_threads.Thread.create
          (fun () ->
            ExternalSmt.ExtProcess.stop process;
            Atomic.set stop_done true)
          ()
      in
      let completed =
        wait_until 3.0 (fun () ->
            Atomic.get finish_done && Atomic.get stop_done)
      in
      (if not completed then
         try Caml_unix.kill pid Stdlib.Sys.sigkill with Caml_unix.Unix_error _ -> ());
      Caml_threads.Thread.join finish_thread;
      Caml_threads.Thread.join stop_thread;
      if not completed then
        failwith "finish held the process lock while waiting for exit";
      ExternalSmt.ExtProcess.stop process;
      ExternalSmt.ExtProcess.stop process;
      if
        match Sys_unix.file_exists (Printf.sprintf "/proc/%d" pid) with
        | `Yes -> true
        | `No | `Unknown -> false
      then
        failwith "finished process still exists";
      print_endline "EOF loser stopped, reaped, and post-reap stops ignored")
