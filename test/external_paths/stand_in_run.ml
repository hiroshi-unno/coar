(* usage: stand_in_run.exe TOOL OUTPUT CODE COMMAND [ARG...]

   Run COMMAND beside a stand-in TOOL that prints OUTPUT (OCaml string
   escapes such as [\n] decoded) and exits with CODE ([Stand_in.run]), and
   print COMMAND's exit status, standard output and standard error, then what
   the stand-in was given: its arguments, its standard input and the file it
   was handed.  Paths in COMMAND must be absolute.  A probe for reading a
   wrapper's handling of one answer by hand; [wrapper_answers.exe] is the
   check. *)

let () =
  let args = Sys.argv in
  if Array.length args < 5 then (
    prerr_endline "usage: stand_in_run.exe TOOL OUTPUT CODE COMMAND [ARG...]";
    exit 2);
  let r =
    Stand_in.run ~tool:args.(1)
      ~output:(Scanf.unescaped args.(2))
      ~code:(int_of_string args.(3))
      (Array.sub args 4 (Array.length args - 4))
  in
  let show name = Option.iter (Printf.printf "--- %s ---\n%s\n" name) in
  Printf.printf "status: %s\n" r.status;
  show "stdout" (Some r.stdout);
  show "stderr" (Some r.stderr);
  show "tool arguments" r.tool_args;
  show "tool stdin" r.tool_stdin;
  show "tool input file" r.tool_file;
  print_endline "DONE"
