(* A parked process that gives its memory back.

   When a process hands the rest of its run to a forked copy of its own (a
   raced copy that won its race, PCSat's [ParallelRace]), it computes nothing
   more: it waits for the copy, then prints its report and exits with the
   copy's status.  Parked as it was, it kept its whole heap for the rest of the
   run, and under a run's memory cap that heap beside the copy's own (and
   the copy's raced copies') was what the cap killed the run for.

   [exec] replaces the parked image by a fresh image of this same program
   ([execve] of /proc/self/exe) that only waits: [serve].  The pid stays, so
   every child of the process stays its child and every process watching
   it (its parent's race, a harness's wait) sees the same process end with
   the same status.  What the parked image still had to print -- its pending
   standard output, its report hooks' text, its tally lines for a
   termination signal, and the phase report frozen as data
   ([PhaseTime.freeze]) -- is taken before the [execve] and handed to the
   new image through a descriptor; the report is rendered when the copy ends,
   with the time of that moment, so its lines are those the parked image
   would have printed.

   Contract of the process after the [execve] (the waiter):
   - it keeps its pid, its parent link and its children; nothing else of the
     parked image (no heap, no thread, no solver);
   - when the copy ends with status [s], it prints the pending output, the
     hooks' text and the report (reason given at [exec]; none when the
     account was off), removes the files the parked image owned, and exits
     with [s]'s code (0, n, or 128 + the signal's number);
   - with the phase account on, on SIGTERM or SIGINT it passes the signal on
     to the copy, waits up to 2 s for the copy to end (and report), prints
     what the parked image would have printed on that signal (report reason
     [sigterm] or [sigint], with its [signal=] time), removes the files and
     exits 143 or 130; with the account off it keeps the default dispositions
     and dies by the signal as the parked image did, the copy dying with it
     (its parent-death signal);
   - it reaps every other child that ends (the copies killed at the
     hand-over) and ignores SIGALRM (an interval timer survives [execve]).
   Residual window: a termination signal taken by another thread of the
   parked image between [exec]'s last check of the signal and the [execve]
   is lost with that image (the main thread blocks both signals first, so
   only another thread can take one; the window is the [execve] itself). *)

(* What the parked image hands to the waiter. *)
type payload = {
  copy : int;  (** the pid of the copy the run was handed to *)
  out_text : string;  (** standard output the parked image had not flushed *)
  err_text : string;
      (** standard error it had not flushed, then its report hooks' text *)
  signal_text : string;  (** what its signal print hooks print *)
  report : PhaseTime.frozen option;  (** [None]: the account was off *)
  reason : string;  (** the report's reason when the copy ends *)
  paths : string list;  (** files to remove before exiting *)
  comm : string;  (** the process's name in /proc/self/comm *)
}

let env_var = "COAR_PARKED_WAITER"

let write_all fd s =
  let n = String.length s in
  let rec go k =
    if k < n then
      match Unix.write_substring fd s k (n - k) with
      | w -> go (k + w)
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> go k
      | exception Unix.Unix_error _ -> ()
  in
  go 0

let read_all fd =
  let b = Buffer.create 4096 in
  let chunk = Bytes.create 65536 in
  let rec go () =
    match Unix.read fd chunk 0 (Bytes.length chunk) with
    | 0 -> ()
    | n ->
        Buffer.add_subbytes b chunk 0 n;
        go ()
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> go ()
  in
  go ();
  Buffer.contents b

(* an anonymous temporary file: created, opened and unlinked at once *)
let anon_file () =
  let path = Filename.temp_file "coar_parked_" "" in
  let fd = Unix.openfile path [ Unix.O_RDWR ] 0o600 in
  (try Unix.unlink path with Unix.Unix_error _ -> ());
  fd

(* [capture fd_out f]: run [f] with descriptor [fd_out] (1 or 2) pointing
   to an anonymous file, and return what was written there *)
let rec capture target f =
  try capture_exn target f with Unix.Unix_error _ | Sys_error _ -> ""

and capture_exn target f =
  let tmp = anon_file () in
  let saved = Unix.dup target in
  Unix.dup2 tmp target;
  Fun.protect
    ~finally:(fun () ->
      Unix.dup2 saved target;
      Unix.close saved)
    f;
  ignore (Unix.lseek tmp 0 Unix.SEEK_SET : int);
  let s = read_all tmp in
  Unix.close tmp;
  s

let exit_code = function
  | Unix.WEXITED n -> n
  | Unix.WSIGNALED s | Unix.WSTOPPED s ->
      128 + Signal_unix.to_system_int (Core.Signal.of_caml_int s)

let remove_paths p =
  List.iter (fun f -> try Unix.unlink f with Unix.Unix_error _ -> ()) p.paths

(* the signal the waiter was sent (an OCaml signal number), 0 for none, and
   when its handler ran *)
let got_signal = Atomic.make 0 (* global-ok: the waiter image's own state, one per process *)
let got_time = Atomic.make 0. (* global-ok: the waiter image's own state, one per process *)

(* the waiter's loop; never returns *)
let serve p =
  ignore (ForkGuard.set_comm p.comm : bool);
  (try Sys.set_signal Sys.sigalrm Sys.Signal_ignore
   with Invalid_argument _ | Sys_error _ -> ());
  if Option.is_some p.report then (
    let handler =
      Sys.Signal_handle
        (fun n ->
          if Atomic.get got_time = 0. then Atomic.set got_time (PhaseTime.now ());
          Atomic.set got_signal n)
    in
    Sys.set_signal Sys.sigterm handler;
    Sys.set_signal Sys.sigint handler);
  (* the parked image blocked both before the execve; a signal that came
     since is pending and is delivered here *)
  ignore (Thread.sigmask Unix.SIG_UNBLOCK [ Sys.sigterm; Sys.sigint ] : int list);
  let print_report ~reason ~term_time ~signal =
    write_all Unix.stdout p.out_text;
    write_all Unix.stderr p.err_text;
    if signal then write_all Unix.stderr p.signal_text;
    match p.report with
    | Some fr ->
        let text = PhaseTime.render fr ~reason ~now:(PhaseTime.now ()) ~term_time in
        if fr.PhaseTime.fr_copy_id = "" then write_all Unix.stderr text
        else PhaseTime.write_lines text
    | None -> ()
  in
  (* [reap ()]: [Some code] once the copy has ended; other children are
     reaped and dropped *)
  let rec reap () =
    match Unix.waitpid [ Unix.WNOHANG ] (-1) with
    | 0, _ -> None
    | pid, status when pid = p.copy -> Some (exit_code status)
    | _ -> reap ()
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> reap ()
    | exception Unix.Unix_error (Unix.ECHILD, _, _) -> Some 1
  in
  let rec loop () =
    match Atomic.get got_signal with
    | 0 -> (
        match reap () with
        | Some code ->
            print_report ~reason:p.reason ~term_time:0. ~signal:false;
            remove_paths p;
            ProcessExit.immediately code
        | None ->
            Unix.sleepf 0.02;
            loop ())
    | n ->
        (try Unix.kill p.copy n with Unix.Unix_error _ -> ());
        let deadline = PhaseTime.now () +. 2. in
        let rec wait () =
          if PhaseTime.now () < deadline then
            match reap () with
            | Some _ -> ()
            | None ->
                Unix.sleepf 0.01;
                wait ()
        in
        wait ();
        let code, reason =
          if n = Sys.sigint then (130, "sigint") else (143, "sigterm")
        in
        print_report ~reason ~term_time:(Atomic.get got_time) ~signal:true;
        remove_paths p;
        ProcessExit.immediately code
  in
  loop ()

(* In the new image: when [env_var] names a descriptor, this process is a
   waiter; read the payload and serve.  Runs at this module's
   initialisation, before the program's own start. *)
let () =
  match Sys.getenv_opt env_var with
  | None -> ()
  | Some fd_s -> (
      match int_of_string_opt fd_s with
      | None -> ()
      | Some n ->
          let fd : Unix.file_descr = Obj.magic n in
          let data = (try read_all fd with Unix.Unix_error _ -> "") in
          (try Unix.close fd with Unix.Unix_error _ -> ());
          if data = "" then ProcessExit.immediately 1
          else serve (Marshal.from_string data 0 : payload))

let read_comm () =
  try
    let ic = open_in "/proc/self/comm" in
    Fun.protect
      ~finally:(fun () -> close_in_noerr ic)
      (fun () -> input_line ic)
  with Sys_error _ | End_of_file -> "main.exe"

(* With COAR_PARKED_WAITER_OFF=1 the parked process stays parked as it was
   (a diagnostic, for comparing the memory a run holds with and without the
   waiter); the waiter is the default. *)
let off =
  match Sys.getenv_opt "COAR_PARKED_WAITER_OFF" with
  | Some "1" -> true
  | _ -> false

(* [exec ~copy ~keep ~paths ~reason]: on the main thread of a parked process
   whose run was handed to the copy [copy] (not reaped), replace this image
   by the waiter ([serve]).  [keep]: descriptors the waiter must keep open
   (the pipes the copy watches: their end of file kills it); [paths]: files
   to remove at the end; [reason]: the report's reason when the copy ends.
   Returns, having changed nothing, when it does not apply: the variable
   COAR_PARKED_WAITER_OFF=1, no /proc/self/exe, a termination signal
   already taken, or the report made already.  Once it has taken the report
   it never returns: if the [execve] fails it serves in this image. *)
let exec ~copy ~keep ~paths ~reason =
  if (not off) && Sys.file_exists "/proc/self/exe" then (
    let block = [ Sys.sigterm; Sys.sigint ] in
    let old_mask = Thread.sigmask Unix.SIG_BLOCK block in
    let back () = ignore (Thread.sigmask Unix.SIG_SETMASK old_mask : int list) in
    if Atomic.get PhaseTime.term_signal <> 0 then back ()
    else
      match PhaseTime.take_report () with
      | `Made -> back ()
      | (`Off | `Taken) as r ->
          let out_text =
            capture Unix.stdout (fun () ->
                (try flush stdout with Sys_error _ -> ());
                ProcessExit.flush_c_stdio ())
          in
          let err_text =
            capture Unix.stderr (fun () ->
                (try flush stderr with Sys_error _ -> ());
                if r = `Taken then PhaseTime.run_report_hooks ();
                (try flush stderr with Sys_error _ -> ()))
          in
          let signal_text =
            if r = `Taken then
              capture Unix.stderr (fun () ->
                  PhaseTime.run_signal_print_hooks ();
                  try flush stderr with Sys_error _ -> ())
            else ""
          in
          let p =
            {
              copy;
              out_text;
              err_text;
              signal_text;
              report = (if r = `Taken then Some (PhaseTime.freeze ()) else None);
              reason;
              paths;
              comm = read_comm ();
            }
          in
          (try
             let fd = anon_file () in
             write_all fd (Marshal.to_string p []);
             ignore (Unix.lseek fd 0 Unix.SEEK_SET : int);
             List.iter
               (fun d -> try Unix.clear_close_on_exec d with Unix.Unix_error _ -> ())
               (fd :: keep);
             let n : int = Obj.magic fd in
             let env =
               Array.append
                 (Array.of_list
                    (List.filter
                       (fun kv ->
                         not (String.starts_with ~prefix:(env_var ^ "=") kv))
                       (Array.to_list (Unix.environment ()))))
                 [| Printf.sprintf "%s=%d" env_var n |]
             in
             Unix.execve "/proc/self/exe" Sys.argv env
           with e when not (Timer.is_async e) -> ());
          serve p)
