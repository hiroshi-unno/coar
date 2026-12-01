(* A sequential portfolio: one question answered by running several
   configurations of this program one after another, each in a forked copy of
   its own, until one of them gives a definite answer.

   Contract.  [run ~print stages] takes the stages in order, each as its name
   (for diagnostics only) and its time limit in seconds ([None]: no limit of
   its own; an outside limit on the whole run still applies).  It assumes
   [stages] is non-empty, that the calling process has spawned no domain
   (OCaml refuses to fork once one has been spawned), and that nothing has
   been written to standard output that a copy could print a second time
   (both standard channels are flushed before each fork).  It returns only in
   a forked copy, and there it returns the index [i] (from 0) of the stage
   that copy is to run, with the copy's standard output redirected into a pipe
   its parent reads and SIGTERM/SIGINT back at their default action; the copy
   then answers the question as a plain run of stage [i]'s configuration
   would, and ends as such a run ends.  In the calling process it never
   returns: it runs the stages and ends the process with [ProcessExit.exit].

   A stage runs until its copy exits, or until its time limit has passed since
   its fork; then the copy is sent SIGTERM and, if it has not exited [grace_s]
   seconds later, SIGKILL.  A stage's output is everything its copy wrote to
   standard output; it is definite when its first non-blank line begins with
   one of [definite_words], followed by the end of the line, a comma or a
   blank: the verdicts a backend prints for a decided question.  [unknown],
   [timeout], [MAYBE], an error (which goes to standard error) and silence are
   not definite, and neither is the output of a copy that crashed before
   printing.

   Release.  A copy may call [release_next] while it runs: the next stage
   then starts at once, beside it, instead of after it, and the copies run
   side by side, each to its own exit or time limit.  The stage after that
   starts when the newest copy ends or releases in its turn.  A stage whose
   further work is a long shot that a later stage need not wait for calls it
   (a second attempt after a first that settled nothing); with no call, the
   stages run strictly one after another.  Which of two copies running side
   by side answers first depends on their speeds, and so on the load; any
   answer printed is still one a stage printed for the question.

   The answer.  The first copy to end with a definite output ends the run (of
   two found ended in the same poll, the earlier stage): its output is copied
   to standard output and the process ends with that copy's status; a copy
   still running beside it is stopped as at a time limit, and no later stage
   runs.  If no stage is definite, the output copied is the last stage's when
   it is non-empty, and otherwise the last non-empty output of an earlier
   stage by stage order (an [unknown] or [MAYBE] rather than nothing), and
   the status is the last stage's.  So standard output carries exactly
   what one stage printed, never a mix of two.  The portfolio adds no answer
   of its own: every answer it prints was printed by a stage for the same
   question, so it is as sound as its least sound stage.

   Standard input is inherited, so a question read from standard input
   reaches only the first stage that reads it.  Standard error is not
   redirected: each copy writes its diagnostics, and its
   phase report, as it goes.  A termination signal to the calling process (an
   outside time limit) is passed on to every running copy, each given
   [grace_s] seconds to end before SIGKILL; what they have written to
   standard output by then is printed (a definite output if one has one,
   otherwise the newest copy's), and the process ends with 143 (130 for
   SIGINT), as a plain run ended by that signal would.  A copy never outlives
   this process ([ForkGuard.fork]), and neither do the copies a copy forks.

   Why a fork per stage rather than the stages in turn in this process: a
   backend may return its answer while its own domains are still inside Z3
   (MuVal's primal and dual), it sets process-global state that may be set
   only before any solver domain exists (the function and datatype
   environments), and once one domain has been spawned no fork is possible;
   none of that can be undone between two stages, and a fresh copy has none of
   it.  The question is read again by each copy, which costs the reading time
   once per stage. *)

let definite_words = [ "valid"; "invalid"; "sat"; "unsat"; "YES"; "NO" ]

(* seconds a copy is given between SIGTERM and SIGKILL *)
let grace_s = 2.

(* [is_definite out]: [out]'s first non-blank line begins with a word of
   [definite_words] that ends at the end of the line, a comma or a blank *)
let is_definite out =
  let lines = String.split_on_char '\n' out in
  match List.find_opt (fun l -> String.trim l <> "") lines with
  | None -> false
  | Some line ->
      let line = String.trim line in
      let n = String.length line in
      let rec word_end i =
        if i < n && line.[i] <> ',' && line.[i] <> ' ' && line.[i] <> '\t' then
          word_end (i + 1)
        else i
      in
      List.mem (String.sub line 0 (word_end 0)) definite_words

(* the status a shell reports for a process ended by [signal] (an OCaml
   signal number) *)
let status_of_signal s =
  if s = Sys.sigkill then 137
  else if s = Sys.sigterm then 143
  else if s = Sys.sigint then 130
  else if s = Sys.sigabrt then 134
  else if s = Sys.sigsegv then 139
  else 1

let code_of_status = function
  | Unix.WEXITED c -> c
  | Unix.WSIGNALED s | Unix.WSTOPPED s -> status_of_signal s

let now = Unix.gettimeofday

(* the termination signal this process has received, 0 for none *)
let term_signal = Atomic.make 0

let rec waitpid_nohang pid =
  match Unix.waitpid [ Unix.WNOHANG ] pid with
  | 0, _ -> None
  | _, st -> Some st
  | exception Unix.Unix_error (Unix.EINTR, _, _) -> waitpid_nohang pid

let rec waitpid_block pid =
  match Unix.waitpid [] pid with
  | _, st -> st
  | exception Unix.Unix_error (Unix.EINTR, _, _) -> waitpid_block pid

(* A caller that owns [pid] records its retirement while the timer signals
   are blocked.  Otherwise an alarm can arrive after [waitpid] reaped the
   child but before [reaped] was set, and clean-up may signal a process that
   has already reused the pid. *)
let observe_wait reaped wait =
  let old_mask =
    Caml_threads.Thread.sigmask Caml_unix.SIG_BLOCK
      [ Sys.sigalrm; Sys.sigvtalrm; Sys.sigint ]
  in
  Stdlib.Fun.protect
    ~finally:(fun () ->
      ignore
        (Caml_threads.Thread.sigmask Caml_unix.SIG_SETMASK old_mask : int list))
    (fun () ->
      match wait () with
      | None -> None
      | Some st ->
          reaped := true;
          Some st)

(* [collect ~pid ~rd ~limit ~reaped]: reads the copy [pid]'s standard output
   from [rd] until the copy exits, its [limit] passes, or this process is sent
   a termination signal; returns the output, the copy's status and why it
   ended.  [reaped] is set as part of observing the exit, so its caller can
   safely own an interrupted collection.  The copy has exited (and is reaped)
   when this function returns. *)
let collect ~pid ~rd ~limit ~reaped =
  let buf = Buffer.create 256 in
  let chunk = Bytes.create 65536 in
  let eof = ref false in
  (* waits up to [t] seconds for output and reads what is there *)
  let read_some t =
    if !eof then try Unix.sleepf t with Unix.Unix_error _ -> ()
    else
      match Unix.select [ rd ] [] [] t with
      | [], _, _ -> ()
      | _ -> (
          match Unix.read rd chunk 0 (Bytes.length chunk) with
          | 0 -> eof := true
          | k -> Buffer.add_subbytes buf chunk 0 k
          | exception Unix.Unix_error (Unix.EINTR, _, _) -> ())
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> ()
  in
  (* what is already in the pipe once the copy has exited; a copy's own
     forked copies may hold the pipe open a moment longer, and anything they
     write is not the copy's answer *)
  let rec drain () =
    if not !eof then
      match Unix.select [ rd ] [] [] 0. with
      | [], _, _ -> ()
      | _ ->
          (match Unix.read rd chunk 0 (Bytes.length chunk) with
          | 0 -> eof := true
          | k -> Buffer.add_subbytes buf chunk 0 k
          | exception Unix.Unix_error (Unix.EINTR, _, _) -> ());
          drain ()
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> drain ()
  in
  let stop () =
    (try Unix.kill pid Sys.sigterm with Unix.Unix_error _ -> ());
    let until = now () +. grace_s in
    let rec wait () =
      match observe_wait reaped (fun () -> waitpid_nohang pid) with
      | Some st -> st
      | None ->
          if now () >= until then (
            (try Unix.kill pid Sys.sigkill with Unix.Unix_error _ -> ());
            match observe_wait reaped (fun () -> Some (waitpid_block pid)) with
            | Some st -> st
            | None -> assert false)
          else (
            read_some 0.05;
            wait ())
    in
    let st = wait () in
    drain ();
    st
  in
  let started = now () in
  let rec loop () =
    match observe_wait reaped (fun () -> waitpid_nohang pid) with
    | Some st ->
        drain ();
        (Buffer.contents buf, st, `Exited)
    | None -> (
        if Atomic.get term_signal <> 0 then
          let st = stop () in
          (Buffer.contents buf, st, `Signalled)
        else
          match limit with
          | Some l when now () -. started >= l ->
              let st = stop () in
              (Buffer.contents buf, st, `Time_limit)
          | Some l ->
              read_some
                (Float.max 0. (Float.min 0.1 (l -. (now () -. started))));
              loop ()
          | None ->
              read_some 0.1;
              loop ())
  in
  loop ()

let print_output out =
  print_string out;
  flush stdout

(* The write end of the channel on which the running stage's copy tells the
   portfolio that the next stage may start beside it ([release_next]); set
   in a copy that has a next stage, [None] everywhere else and once used. *)
let release_fd : Unix.file_descr option Atomic.t = Atomic.make None (* global-ok: per process: a forked stage copy holds one portfolio pipe for its whole life *)

(* [release_next ()]: called in a stage's copy when what is left of its work
   is a further attempt that a later stage need not wait for; the portfolio
   then starts the next stage at once, beside this copy, and takes whichever
   of the two (or more) ends first with a definite answer.  It changes
   nothing about the answer this copy gives.  A no-op outside a portfolio's
   copy, in its last stage, and after the first call. *)
let release_next () =
  match Atomic.exchange release_fd None with
  | None -> ()
  | Some fd ->
      (try ignore (Unix.write_substring fd "n" 0 1 : int)
       with Unix.Unix_error _ -> ());
      (try Unix.close fd with Unix.Unix_error _ -> ())

(* [release_pending ()]: [true] exactly when [release_next ()] called now
   would start a next stage (this process is a portfolio's copy with a next
   stage, and it has not released it yet); for a caller that reports whether
   its call acted *)
let release_pending () = Option.is_some (Atomic.get release_fd)

(* a stage's running copy, as [run] follows it *)
type copy = {
  index : int;  (** the stage's position, from 0 *)
  name : string;
  pid : int;
  rd : Unix.file_descr;  (** the copy's standard output *)
  ctl : Unix.file_descr;  (** the read end of the copy's [release_next] *)
  limit : float option;
  started : float;
  buf : Buffer.t;
  mutable eof : bool;
  mutable ctl_open : bool;
  mutable released : bool;
  reaped : bool ref;
}

(* [read_ready copies t]: waits up to [t] seconds for output or a release
   from any of [copies] and reads what is there *)
let read_ready copies t =
  let chunk = Bytes.create 65536 in
  let fds =
    List.concat_map
      (fun c ->
        (if c.eof then [] else [ c.rd ]) @ if c.ctl_open then [ c.ctl ] else [])
      copies
  in
  if fds = [] then try Unix.sleepf t with Unix.Unix_error _ -> ()
  else
    match Unix.select fds [] [] t with
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> ()
    | ready, _, _ ->
        List.iter
          (fun c ->
            if (not c.eof) && List.mem c.rd ready then (
              match Unix.read c.rd chunk 0 (Bytes.length chunk) with
              | 0 -> c.eof <- true
              | k -> Buffer.add_subbytes c.buf chunk 0 k
              | exception Unix.Unix_error (Unix.EINTR, _, _) -> ());
            if c.ctl_open && List.mem c.ctl ready then
              match Unix.read c.ctl chunk 0 (Bytes.length chunk) with
              | 0 ->
                  (* the copy and every process that inherited the write end
                     have closed it: no release can come any more *)
                  c.ctl_open <- false
              | _ -> c.released <- true
              | exception Unix.Unix_error (Unix.EINTR, _, _) -> ())
          copies

(* [drain_copy c]: what is already in [c]'s pipe once the copy has exited;
   its own forked copies may hold the pipe open a moment longer, and anything
   they write is not the copy's answer *)
let drain_copy c =
  let chunk = Bytes.create 65536 in
  let rec go () =
    if not c.eof then
      match Unix.select [ c.rd ] [] [] 0. with
      | [], _, _ -> ()
      | _ ->
          (match Unix.read c.rd chunk 0 (Bytes.length chunk) with
          | 0 -> c.eof <- true
          | k -> Buffer.add_subbytes c.buf chunk 0 k
          | exception Unix.Unix_error (Unix.EINTR, _, _) -> ());
          go ()
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> go ()
  in
  go ()

(* [stop_copies cs]: sends every copy of [cs] SIGTERM, and SIGKILL to those
   still running [grace_s] seconds later, reading their output meanwhile;
   returns each copy with its status.  Every copy of [cs] is reaped when it
   returns. *)
let stop_copies cs =
  List.iter
    (fun c -> try Unix.kill c.pid Sys.sigterm with Unix.Unix_error _ -> ())
    cs;
  let until = now () +. grace_s in
  let rec wait pending acc =
    let acc, pending =
      List.fold_left
        (fun (acc, pending) c ->
          match observe_wait c.reaped (fun () -> waitpid_nohang c.pid) with
          | Some st -> ((c, st) :: acc, pending)
          | None -> (acc, c :: pending))
        (acc, []) pending
    in
    let pending = List.rev pending in
    if pending = [] then acc
    else if now () >= until then
      List.fold_left
        (fun acc c ->
          (try Unix.kill c.pid Sys.sigkill with Unix.Unix_error _ -> ());
          match observe_wait c.reaped (fun () -> Some (waitpid_block c.pid)) with
          | Some st -> (c, st) :: acc
          | None -> assert false)
        acc pending
    else (
      read_ready pending 0.05;
      wait pending acc)
  in
  let stopped = wait cs [] in
  List.iter (fun (c, _) -> drain_copy c) stopped;
  List.sort (fun (a, _) (b, _) -> compare a.index b.index) stopped

let close_copy c =
  (try Unix.close c.rd with Unix.Unix_error _ -> ());
  try Unix.close c.ctl with Unix.Unix_error _ -> ()

let run ~print (stages : (string * float option) list) : int =
  let n = List.length stages in
  (* installed before the first fork so that no signal falls between two
     stages unseen; each copy puts the default action back *)
  let handler = Sys.Signal_handle (fun s -> Atomic.set term_signal s) in
  Sys.set_signal Sys.sigterm handler;
  Sys.set_signal Sys.sigint handler;
  let label c = Printf.sprintf "stage %d of %d (%s)" (c.index + 1) n c.name in
  (* [start i (name, limit) running]: forks stage [i]'s copy; returns only in
     the parent, with the copy, or in the copy, with [`Copy i] *)
  let start i (name, limit) running =
    flush stdout;
    flush stderr;
    let rd, wr = Unix.pipe ~cloexec:true () in
    let ctl, ctl_wr = Unix.pipe ~cloexec:true () in
    match ForkGuard.fork () with
    | `In_the_child ->
        Sys.set_signal Sys.sigterm Sys.Signal_default;
        Sys.set_signal Sys.sigint Sys.Signal_default;
        List.iter close_copy running;
        Unix.close rd;
        Unix.close ctl;
        Unix.dup2 ~cloexec:false wr Unix.stdout;
        Unix.close wr;
        if i + 1 < n then Atomic.set release_fd (Some ctl_wr)
        else Unix.close ctl_wr;
        `Copy i
    | `In_the_parent pid ->
        Unix.close wr;
        Unix.close ctl_wr;
        `Running
          {
            index = i;
            name;
            pid = Core.Pid.to_int pid;
            rd;
            ctl;
            limit;
            started = now ();
            buf = Buffer.create 256;
            eof = false;
            ctl_open = true;
            released = false;
            reaped = ref false;
          }
  in
  (* the answer once no copy runs and no stage is left: the last non-empty
     output by stage order (an [unknown] or [MAYBE] rather than nothing),
     and the last stage's status *)
  let finish ended =
    let ended = List.sort (fun (a, _, _) (b, _, _) -> compare a b) ended in
    let fallback =
      List.fold_left
        (fun acc (_, out, _) -> if String.trim out <> "" then Some out else acc)
        None ended
    in
    let code =
      match List.rev ended with (_, _, code) :: _ -> code | [] -> 1
    in
    Option.iter print_output fallback;
    ProcessExit.exit code
  in
  (* [loop ~next ~rest ~running ~ended]: [next] is the index of the first
     stage of [rest], the stages not started; [running] the copies, newest
     first; [ended] the stages ended without a definite answer, with their
     output and status *)
  let rec loop ~next ~rest ~running ~ended =
    if Atomic.get term_signal <> 0 then (
      let stopped = stop_copies running in
      List.iter (fun (c, _) -> close_copy c) stopped;
      (* a definite output of a stopped copy if one has one, otherwise
         what the newest copy wrote, as a plain run of its stage ended by
         the signal would print; never an earlier stage's [unknown], which
         would turn a run cut by an outside limit into an answer *)
      let outs = List.map (fun (c, _) -> Buffer.contents c.buf) stopped in
      ignore (ended : (int * string * int) list);
      (match List.find_opt is_definite outs with
      | Some out -> print_output out
      | None -> (
          match List.rev outs with out :: _ -> print_output out | [] -> ()));
      let s = Atomic.get term_signal in
      ProcessExit.exit (if s = Sys.sigint then 130 else 143))
    else
      (* the copies that have ended, by exit or by their time limit, in
         stage order *)
      let finished, running =
        List.fold_left
          (fun (fin, run) c ->
            match observe_wait c.reaped (fun () -> waitpid_nohang c.pid) with
            | Some st ->
                drain_copy c;
                ((c, st, `Exited) :: fin, run)
            | None -> (
                match c.limit with
                | Some l when now () -. c.started >= l -> (
                    match stop_copies [ c ] with
                    | [ (c, st) ] -> ((c, st, `Time_limit) :: fin, run)
                    | _ -> assert false)
                | _ -> (fin, c :: run)))
          ([], []) running
      in
      let running = List.rev running in
      let finished =
        List.sort (fun (a, _, _) (b, _, _) -> compare a.index b.index) finished
      in
      List.iter (fun (c, _, _) -> close_copy c) finished;
      match
        List.find_opt (fun (c, _, _) -> is_definite (Buffer.contents c.buf))
          finished
      with
      | Some (c, st, _) ->
          print (lazy (Printf.sprintf "portfolio: %s answered" (label c)));
          if running <> [] then (
            print
              (lazy
                (Printf.sprintf "portfolio: stopping %d stage(s) beside it"
                   (List.length running)));
            List.iter (fun (c, _) -> close_copy c) (stop_copies running));
          print_output (Buffer.contents c.buf);
          ProcessExit.exit (code_of_status st)
      | None -> (
          let ended =
            List.fold_left
              (fun ended (c, st, why) ->
                let code = code_of_status st in
                print
                  (lazy
                    (Printf.sprintf
                       "portfolio: %s ended without a definite answer (%s, \
                        status %d)"
                       (label c)
                       (match why with
                       | `Time_limit -> "time limit"
                       | `Exited -> "exited")
                       code));
                (c.index, Buffer.contents c.buf, code) :: ended)
              ended finished
          in
          (* the next stage starts when the newest copy has ended or has
             released it *)
          let newest_done =
            match running with
            | [] -> true
            | c :: _ when c.index = next - 1 -> c.released
            | _ -> true
          in
          match rest with
          | stage :: rest when newest_done -> (
              if running <> [] then
                print
                  (lazy
                    (Printf.sprintf
                       "portfolio: stage %d of %d starts beside the released \
                        %s"
                       (next + 1) n
                       (label (List.hd running))));
              match start next stage running with
              | `Copy i -> i
              | `Running c ->
                  loop ~next:(next + 1) ~rest ~running:(c :: running) ~ended)
          | _ when running = [] -> finish ended
          | _ ->
              let t =
                List.fold_left
                  (fun t c ->
                    match c.limit with
                    | Some l -> Float.min t (l -. (now () -. c.started))
                    | None -> t)
                  0.1 running
              in
              read_ready running (Float.max 0. t);
              loop ~next ~rest ~running ~ended)
  in
  match stages with
  | [] -> assert false
  | stage :: rest -> (
      match start 0 stage [] with
      | `Copy i -> i
      | `Running c -> loop ~next:1 ~rest ~running:[ c ] ~ended:[])

(* [run_in_copy ~limit f]: runs [f] in a forked copy of this process and
   returns what the copy wrote to standard output, [f]'s result included (the
   copy prints it, then ends with status 0); [None] when this process was
   sent a termination signal meanwhile.  The copy is stopped as a stage is
   when [limit] seconds pass ([grace_s] after SIGTERM, then SIGKILL), and
   whatever it wrote by then is returned, so a caller recognises a finished
   answer by its own marker in the output.  Assumes, like [run], that no
   domain has been spawned and that the caller may ignore anything the copy
   writes to standard error.  Changes nothing in this process beyond reaping
   the copy. *)
let run_in_copy ~limit (f : unit -> string) : string option =
  flush stdout;
  flush stderr;
  let rd, wr = Unix.pipe ~cloexec:true () in
  match ForkGuard.fork () with
  | `In_the_child ->
      Sys.set_signal Sys.sigterm Sys.Signal_default;
      Sys.set_signal Sys.sigint Sys.Signal_default;
      Unix.close rd;
      Unix.dup2 ~cloexec:false wr Unix.stdout;
      Unix.close wr;
      let out =
        try f ()
        with e (* catch-all-ok: the copy must end here whatever [f] raises,
                  a timeout included; the parent reads no answer from it *) ->
          "run_in_copy: exception " ^ Printexc.to_string e
      in
      print_string out;
      print_newline ();
      ProcessExit.exit 0
  | `In_the_parent pid -> (
      let pid = Core.Pid.to_int pid in
      Unix.close wr;
      let reaped = ref false in
      let rec close_rd () =
        match Unix.close rd with
        | () -> ()
        | exception Unix.Unix_error (Unix.EINTR, _, _) -> close_rd ()
        | exception error when not (Timer.is_async error) -> ()
      in
      Timer.protect
        ~finally:(fun () ->
          if not !reaped then (
            ForkGuard.kill_tree pid;
            ignore
              (observe_wait reaped (fun () -> Some (waitpid_block pid))));
          close_rd ())
        (fun () ->
          let out, _st, why = collect ~pid ~rd ~limit ~reaped in
          match why with
          | `Signalled -> None
          | `Exited | `Time_limit -> Some out))
