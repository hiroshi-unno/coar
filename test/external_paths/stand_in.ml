(* Run a command beside a stand-in for an external tool, to see how a wrapper
   reads a given answer without the tool being installed.

   [run ~tool ~output ~code command] makes a fresh directory under the system
   temporary directory, writes an executable named [tool] there, and runs
   [command] (a program and its arguments, absolute paths) with that
   directory as its working directory and /dev/null as its standard input,
   so a wrapper that prefers [./tool] (or the tool under the working
   directory) finds the stand-in.  The stand-in saves its arguments, the
   last argument that names a file, and its standard input up to end of file
   or a line [(exit)], whichever is first (a wrapper may keep the pipe open
   until it has read the answer, which an SMT-LIB tool that stops at [(exit)]
   allows); then it prints [output] and exits with [code].  The directory is
   removed before [run] returns, whatever happens. *)

type result = {
  status : string;  (** "exit N", "signal N" or "stopped N" *)
  stdout : string;
  stderr : string;
  tool_args : string option;  (** one per line; [None] if the tool never ran *)
  tool_stdin : string option;
  tool_file : string option;
}

let read_file path =
  let ic = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in ic)
    (fun () -> really_input_string ic (in_channel_length ic))

let read_opt path = if Sys.file_exists path then Some (read_file path) else None

let write_file path contents =
  let oc = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out oc) (fun () -> output_string oc contents)

let rec remove path =
  if Sys.is_directory path then (
    Array.iter (fun f -> remove (Filename.concat path f)) (Sys.readdir path);
    Sys.rmdir path)
  else Sys.remove path

let run ~tool ~output ~code command =
  let dir = Filename.temp_dir "coar_stand_in" "" in
  Fun.protect
    ~finally:(fun () -> remove dir)
    (fun () ->
      let at = Filename.concat dir in
      write_file (at ".answer") output;
      let script = at tool in
      write_file script
        (Printf.sprintf
           "#!/bin/sh\n\
            d=%s\n\
            printf '%%s\\n' \"$@\" > \"$d/.args\"\n\
            for a in \"$@\"; do [ -f \"$a\" ] && cp \"$a\" \"$d/.argfile\"; done\n\
            : > \"$d/.stdin\"\n\
            while IFS= read -r l; do printf '%%s\\n' \"$l\" >> \"$d/.stdin\"; \
            [ \"$l\" = '(exit)' ] && break; done\n\
            cat \"$d/.answer\"\n\
            exit %d\n"
           (Filename.quote dir) code);
      Unix.chmod script 0o700;
      let fd_out = Unix.openfile (at ".cmd_out") [ O_WRONLY; O_CREAT; O_TRUNC ] 0o600
      and fd_err = Unix.openfile (at ".cmd_err") [ O_WRONLY; O_CREAT; O_TRUNC ] 0o600
      and fd_in = Unix.openfile "/dev/null" [ O_RDONLY ] 0 in
      let cwd = Sys.getcwd () in
      let pid =
        Fun.protect
          ~finally:(fun () ->
            Sys.chdir cwd;
            List.iter Unix.close [ fd_out; fd_err; fd_in ])
          (fun () ->
            Sys.chdir dir;
            Unix.create_process command.(0) command fd_in fd_out fd_err)
      in
      let status =
        match snd (Unix.waitpid [] pid) with
        | Unix.WEXITED n -> Printf.sprintf "exit %d" n
        | Unix.WSIGNALED n -> Printf.sprintf "signal %d" n
        | Unix.WSTOPPED n -> Printf.sprintf "stopped %d" n
      in
      {
        status;
        stdout = read_file (at ".cmd_out");
        stderr = read_file (at ".cmd_err");
        tool_args = read_opt (at ".args");
        tool_stdin = read_opt (at ".stdin");
        tool_file = read_opt (at ".argfile");
      })
