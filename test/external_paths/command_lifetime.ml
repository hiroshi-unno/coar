let () =
  let args = Sys.argv in
  let input =
    if args.(1) = "write-fault" then [ String.make (1024 * 1024) 'x' ] else []
  in
  let solve () = Common.Util.Command.sync_command args.(2) [] input in
  if args.(1) = "read-fault" || args.(1) = "write-fault" then (
    Printexc.record_backtrace true;
    (* Abandoned buffered writers may flush at process exit. Ignore SIGPIPE
       until this disposable probe exits, including its final channel flush. *)
    Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
    let first = ref true in
    External_process_test.Process_lifetime.check_read_fault args.(3) (fun () ->
        try solve ()
        with External_process_test.Process_lifetime.Read_fault as error ->
          let trace = Printexc.get_raw_backtrace () in
          if !first then (
            first := false;
            prerr_string (Printexc.raw_backtrace_to_string trace));
          Printexc.raise_with_backtrace error trace))
  else
    match solve () with
    | lines -> List.iter print_endline lines
    | exception Common.Util.Command.Shell_error text ->
        Printf.printf "shell-error:%s\n" text
