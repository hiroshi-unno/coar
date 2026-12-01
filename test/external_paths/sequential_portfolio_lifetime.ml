(* A caller's timeout may interrupt [run_in_copy] while its copy is still
   running.  The production helper must stop and reap that copy before the
   timeout escapes. *)

let pid_exists pid = Sys.file_exists (Printf.sprintf "/proc/%d" pid)

let () =
  let pid_file = Filename.temp_file "coar_portfolio_copy" ".pid" in
  let cleanup () = try Sys.remove pid_file with Sys_error _ -> () in
  Common.Timer.protect ~finally:cleanup @@ fun () ->
  let outcome =
    Common.Timer.enable_timeout 2 Fun.id ignore
      (fun () ->
        ignore
          (Common.SequentialPortfolio.run_in_copy ~limit:None (fun () ->
               let out = open_out pid_file in
               Printf.fprintf out "%d\n" (Unix.getpid ());
               close_out out;
               let rec wait () =
                 Unix.sleepf 0.05;
                 wait ()
               in
               wait ())
            : string option);
        `Returned)
      (fun _ value -> value)
      (fun _ -> function
        | Common.Timer.Timeout -> `Timeout | error -> raise error)
  in
  if outcome <> `Timeout then failwith "run_in_copy returned before timeout";
  let input = open_in pid_file in
  let pid = input_line input |> int_of_string in
  close_in input;
  if pid_exists pid then
    failwith (Printf.sprintf "run_in_copy child %d survived timeout" pid);
  print_endline "outer timeout stopped and reaped the portfolio copy"
