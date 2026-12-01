let standalone_timeout_tree () =
  let script = Filename.temp_file "coar_command_timeout" ".sh" in
  let pid_file = Filename.temp_file "coar_command_timeout" ".pids" in
  let cleanup () =
    List.iter
      (fun path -> try Sys.remove path with Sys_error _ -> ())
      [ script; pid_file ]
  in
  Common.Timer.protect ~finally:cleanup @@ fun () ->
  let out = open_out script in
  output_string out
    "#!/bin/sh\ntrap '' TERM\nsh -c 'trap \"\" TERM; while :; do sleep 1; done' &\nchild=$!\necho \"$$ $child\" > \"$1\"\nwhile :; do sleep 1; done\n";
  close_out out;
  Unix.chmod script 0o700;
  let outcome =
    Common.Timer.enable_timeout 1 Fun.id ignore
      (fun () ->
        ignore (Common.Util.Command.sync_command script [ pid_file ] []);
        `Returned)
      (fun _ value -> value)
      (fun _ -> function
        | Common.Timer.Timeout -> `Timeout
        | error -> raise error)
  in
  if outcome <> `Timeout then failwith "nonterminating command returned";
  let input = open_in pid_file in
  let pids =
    input_line input |> String.split_on_char ' '
    |> List.map int_of_string
  in
  close_in input;
  let deadline = Unix.gettimeofday () +. 2. in
  while
    Unix.gettimeofday () < deadline
    && List.exists
         (fun pid -> Sys.file_exists (Printf.sprintf "/proc/%d" pid))
         pids
  do
    ignore (Unix.select [] [] [] 0.01)
  done;
  let survivors =
    List.filter
      (fun pid -> Sys.file_exists (Printf.sprintf "/proc/%d" pid))
      pids
  in
  if survivors <> [] then
    failwith
      (Printf.sprintf "command descendants survived: %s"
         (String.concat "," (List.map string_of_int survivors)));
  Printf.printf "timeout returned; %d child processes gone\n" (List.length pids)

let standalone_argv () =
  let script = Filename.temp_file "coar_command_argv" ".sh" in
  let marker = Filename.temp_file "coar_command_argv" ".marker" in
  Sys.remove marker;
  let cleanup () =
    List.iter
      (fun path -> try Sys.remove path with Sys_error _ -> ())
      [ script; marker ]
  in
  Common.Timer.protect ~finally:cleanup @@ fun () ->
  let literals =
    [
      "a b";
      "x;touch " ^ marker;
      "$HOME";
      "`uname`";
      "tab\tvalue";
      "line1\nline2";
      "\"quoted\"";
      "single'quote";
    ]
  in
  let shell_quote value =
    "'" ^ String.concat "'\\''" (String.split_on_char '\'' value) ^ "'"
  in
  let out = open_out script in
  output_string out "#!/bin/sh\n";
  Printf.fprintf out "[ \"$#\" -eq %d ] || exit 91\n" (List.length literals);
  List.iteri
    (fun i value ->
      Printf.fprintf out "[ \"$%d\" = %s ] || exit %d\n" (i + 1)
        (shell_quote value) (92 + i))
    literals;
  output_string out "printf 'argv-ok\\n'\n";
  close_out out;
  Unix.chmod script 0o700;
  let direct = Common.Util.Command.sync_command script literals [] in
  if direct <> [ "argv-ok" ] then failwith "literal argv was not preserved";
  if Sys.file_exists marker then failwith "an argv element was interpreted as shell syntax";
  let nested =
    Common.Util.Command.sync_command "sh"
      ([ "-c"; "\"$@\"; echo \"__coar_status=$?\""; "sh"; script ]
      @ literals)
      []
  in
  if nested <> [ "argv-ok"; "__coar_status=0" ] then
    failwith "nested sh -c program was not preserved as one argument";
  if Sys.file_exists marker then failwith "nested argv was interpreted as shell syntax";
  print_endline "literal argv and nested sh preserved"

let read_process command =
  Common.Util.Command.read_process command ~f:(fun _ -> Stdlib.In_channel.input_all)

let read_process_with_timeout command =
  Common.Timer.enable_timeout 1 Fun.id ignore
    (fun () ->
      ignore (read_process command : string * Core_unix.Exit_or_signal.t);
      `Returned)
    (fun _ value -> value)
    (fun _ -> function
      | Common.Timer.Timeout -> `Timeout
      | error -> raise error)

let standalone_read_process_timeout ~close_stdout =
  let script = Filename.temp_file "coar_read_process_timeout" ".sh" in
  let pid_file = Filename.temp_file "coar_read_process_timeout" ".pids" in
  let cleanup () =
    List.iter
      (fun path -> try Sys.remove path with Sys_error _ -> ())
      [ script; pid_file ]
  in
  Common.Timer.protect ~finally:cleanup @@ fun () ->
  let out = open_out script in
  output_string out "#!/bin/sh\ntrap '' TERM\n";
  if close_stdout then output_string out "exec 1>&-\n";
  Printf.fprintf out "echo $$ > %s\n"
    ("'" ^ String.concat "'\\''" (String.split_on_char '\'' pid_file) ^ "'");
  output_string out "while :; do sleep 1; done\n";
  close_out out;
  Unix.chmod script 0o700;
  let command = "exec " ^ Stdlib.Filename.quote script in
  if read_process_with_timeout command <> `Timeout then
    failwith "read_process command returned";
  let input = open_in pid_file in
  let pid = input_line input |> int_of_string in
  close_in input;
  let deadline = Unix.gettimeofday () +. 2. in
  while
    Unix.gettimeofday () < deadline
    && Sys.file_exists (Printf.sprintf "/proc/%d" pid)
  do
    ignore (Unix.select [] [] [] 0.01)
  done;
  if Sys.file_exists (Printf.sprintf "/proc/%d" pid) then
    failwith "read_process child survived timeout";
  Printf.printf "read_process %s timeout reaped child\n"
    (if close_stdout then "wait" else "read")

let () =
  let args = Sys.argv in
  if Array.length args = 1 then (
    standalone_timeout_tree ();
    standalone_argv ();
    standalone_read_process_timeout ~close_stdout:false;
    standalone_read_process_timeout ~close_stdout:true)
  else
  let input =
    if args.(1) = "write-fault" then [ String.make (1024 * 1024) 'x' ] else []
  in
  let solve () = Common.Util.Command.sync_command args.(2) [] input in
  if args.(1) = "read-timeout" || args.(1) = "wait-timeout" then
    let command =
      "exec " ^ Stdlib.Filename.quote args.(2) ^ " "
      ^ Stdlib.Filename.quote args.(3)
    in
    (match read_process_with_timeout command with
    | `Timeout -> print_endline "timeout"
    | `Returned -> print_endline "returned")
  else if args.(1) = "timeout" then
    Common.Timer.enable_timeout 1 (fun x -> x) ignore
      (fun () ->
        ignore (solve () : string list);
        print_endline "returned")
      (fun _ () -> ())
      (fun _ -> function
        | Common.Timer.Timeout -> print_endline "timeout"
        | error -> raise error)
  else if args.(1) = "read-fault" || args.(1) = "write-fault" then (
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
