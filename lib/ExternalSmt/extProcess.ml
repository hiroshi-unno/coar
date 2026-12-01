(* Running an external SMT solver as a separate process on an SMT-LIB script.

   Shared by the Yices and cvc5 back ends, which never link their solver:
   each is a separate program, found as [./NAME] in the working directory and
   otherwise on the PATH, so the solver's licence does not reach CoAR's code.

   [run_with_status ~bin ~args ?wall_s ?cwd ?suffix script] writes [script] to a
   temporary file, optionally changes to [cwd], runs [bin args FILE] with
   standard output and error together, and returns the text and exit status;
   [run] returns only the text.  With [wall_s], the process is run under [timeout -k 1
   wall_s], so a solver that ignores its own limit is stopped by SIGTERM after
   [wall_s] seconds and by SIGKILL one second later; the text printed until
   then is returned.  The child is reaped before [run] returns; an
   asynchronous exception arriving meanwhile (a CoAR timeout) kills it (with
   [wall_s], the process group of [timeout], the solver included), removes
   the file and is re-raised, so no process is left behind. *)
open Core

(* [binary name]: [./name] when it exists, else the first [name] found on the
   PATH, else [None]. *)
let binary name =
  let local = "./" ^ name in
  if Sys_unix.file_exists_exn local then Some local
  else
    let path = Option.value (Sys.getenv "PATH") ~default:"" in
    List.find_map (String.split path ~on:':') ~f:(fun dir ->
        let f = Filename.concat dir name in
        if (not (String.is_empty dir)) && Sys_unix.file_exists_exn f then Some f
        else None)

let run_with_status ~bin ~args ?wall_s ?cwd ?(suffix = ".smt2") ~prefix script =
  let file = Filename_unix.temp_file prefix suffix in
  Out_channel.write_all file ~data:script;
  let cmd =
    sprintf "%sexec %s%s %s %s 2>&1"
      (Option.value_map cwd ~default:"" ~f:(fun dir ->
           sprintf "cd %s && " (Filename.quote dir)))
      (match wall_s with
      | None -> ""
      | Some s -> sprintf "timeout -k 1 %d " (max 1 s))
      (Filename.quote bin)
      (String.concat ~sep:" " (List.map args ~f:Filename.quote))
      (Filename.quote file)
  in
  let proc = Core_unix.create_process ~prog:"/bin/sh" ~args:[ "-c"; cmd ] in
  let reaped = (* global-ok: local to one call *) ref false in
  Common.Timer.protect
    ~finally:(fun () ->
      (if not !reaped then (
         (* with [wall_s] the process is [timeout], which made itself the
            leader of a process group holding the solver: SIGKILL ends
            [timeout] without passing anything on, so the group is killed,
            or the solver would run on to its own limit *)
         (try Signal_unix.send_i Signal.kill (`Group proc.pid)
          with Core_unix.Unix_error _ -> ());
         try
           Signal_unix.send_i Signal.kill (`Pid proc.pid);
           ignore (Core_unix.waitpid proc.pid : Core_unix.Exit_or_signal.t)
         with Core_unix.Unix_error _ -> ()));
      (try Core_unix.close proc.stdout with Core_unix.Unix_error _ -> ());
      (try Core_unix.close proc.stderr with Core_unix.Unix_error _ -> ());
      try Core_unix.unlink file with Core_unix.Unix_error _ -> ())
    (fun () ->
      Core_unix.close proc.stdin;
      let ic = Core_unix.in_channel_of_descr proc.stdout in
      let text = In_channel.input_all ic in
      let status = Core_unix.waitpid proc.pid in
      reaped := true;
      (text, status))

let run ~bin ~args ?wall_s ?cwd ?suffix ~prefix script =
  fst (run_with_status ~bin ~args ?wall_s ?cwd ?suffix ~prefix script)

(* A process started by [start] and not yet finished: for a caller that runs
   the solver beside other work (a race) and may have to stop it early.

   [start ~bin ~args ?wall_s ~prefix script] launches the same command line as
   [run] and returns at once.  [finish p] then reads everything the process
   prints, reaps it, removes the script's file and returns the text; it
   blocks until the process exits (at most [wall_s] seconds, plus the one
   second [timeout -k 1] grants), and is meant to run in one system thread
   only, called once.  [stop p], from any thread and any number of times,
   sends SIGTERM to the process unless it has been reaped: with [wall_s] the
   process is [timeout], which passes the signal on to the solver and exits,
   so [finish] then returns what was printed so far.  A [stop] after the
   reap does nothing, so it never signals a process id that may have been
   given to another process: the reap and the check share one lock. *)
type started = {
  proc : Core_unix.Process_info.t;
  file : string;
  lock : Stdlib.Mutex.t;
  mutable reaped : bool;
}

let start ~bin ~args ?wall_s ~prefix script =
  let file = Filename_unix.temp_file prefix ".smt2" in
  Out_channel.write_all file ~data:script;
  let cmd =
    sprintf "exec %s%s %s %s 2>&1"
      (match wall_s with
      | None -> ""
      | Some s -> sprintf "timeout -k 1 %d " (max 1 s))
      (Filename.quote bin)
      (String.concat ~sep:" " (List.map args ~f:Filename.quote))
      (Filename.quote file)
  in
  let proc = Core_unix.create_process ~prog:"/bin/sh" ~args:[ "-c"; cmd ] in
  (try Core_unix.close proc.stdin with Core_unix.Unix_error _ -> ());
  { proc; file; lock = Stdlib.Mutex.create (); reaped = false }

let stop p =
  Stdlib.Mutex.protect p.lock (fun () ->
      if not p.reaped then
        try Signal_unix.send_i Signal.term (`Pid p.proc.pid)
        with Core_unix.Unix_error _ -> ())

let finish p =
  let text =
    try
      let ic = Core_unix.in_channel_of_descr p.proc.stdout in
      In_channel.input_all ic
    with exn_ when not (Common.Timer.is_async exn_) -> ""
  in
  let rec reap () =
    let old_mask =
      Caml_threads.Thread.sigmask Caml_unix.SIG_BLOCK
        [ Stdlib.Sys.sigalrm; Stdlib.Sys.sigvtalrm; Stdlib.Sys.sigint ]
    in
    let done_ =
      Exn.protect
        ~f:(fun () ->
          Stdlib.Mutex.protect p.lock (fun () ->
              if p.reaped then true
              else
                match Core_unix.wait_nohang (`Pid p.proc.pid) with
                | Some _ ->
                    p.reaped <- true;
                    true
                | None -> false
                | exception Core_unix.Unix_error (Caml_unix.ECHILD, _, _) ->
                    p.reaped <- true;
                    true))
        ~finally:(fun () ->
          ignore
            (Caml_threads.Thread.sigmask Caml_unix.SIG_SETMASK old_mask
              : int list))
    in
    if not done_ then (
      Caml_threads.Thread.delay 0.01;
      reap ())
  in
  reap ();
  (try Core_unix.close p.proc.stdout with Core_unix.Unix_error _ -> ());
  (try Core_unix.close p.proc.stderr with Core_unix.Unix_error _ -> ());
  (try Core_unix.unlink p.file with Core_unix.Unix_error _ -> ());
  text
