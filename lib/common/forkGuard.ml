(* Forking a copy of this process that never outlives it.

   Contract: a process created by [fork] never outlives the process that
   forked it, whatever ends the latter -- an orderly exit, a SIGTERM with or
   without a handler, a SIGKILL, a memory-cap kill.  A forked copy in this tree
   typically asks a solver with no timer of its own, the parent's kill being its
   only bound; a copy left behind by a parent that was killed mid-question was
   reparented to the session's reaper and ran at full CPU for as long as the
   question took, observed at more than thirteen minutes after a 60 s wall-clock
   limit had stopped its run.  This changes no answer: it only removes processes
   whose answer nobody can read any more.

   How: right after the fork, the child asks the kernel for SIGKILL when its
   parent dies ([prctl (PR_SET_PDEATHSIG, SIGKILL)] on Linux), and then
   compares its parent with the pid recorded before the fork, exiting at once
   if they differ: a parent that died between the fork and the request has
   already been replaced by the reaper, and the request would never fire.

   What it relies on: the kernel sends the signal when the THREAD that forked
   exits, not the process; every fork in this tree is made by the main thread
   (a forking process has one domain, and the system threads it runs only
   watch), whose exit is the process's.  Where the request does not exist
   (not Linux) only the parent check is made, and a copy's own watchers
   ([ParallelRace]) remain the bound.  The parent's own exit paths also kill
   the copies they know of ([kill_live]): the orderly ones that leave on
   another's behalf, and the phase account's SIGTERM report. *)

external set_pdeathsig_kill : unit -> bool = "coar_set_pdeathsig_kill"
[@@noalloc]

(* [set_comm name]: the name /proc/self/comm shows for this process (Linux; at
   most 15 bytes kept); [false] where it is not set *)
external set_comm : string -> bool = "coar_set_comm"

(* this process's id (a forked copy's own, not its parent's) *)
let self_pid () = Unix.getpid ()

(* The reading of the input this code is solving for: ["main"] for the problem
   as given, a probe's name (["all-true"], ["goal-candidate"], ...) while a
   probe solves its own re-read or restricted problem.  Read only by the
   instruments that write a file per question or per stage, which put it in
   the file name ([dump_tag]): a probe raced in a forked copy dumps the same
   kinds of file as the main reading, and told apart by pid alone the
   probe's small dumps were once taken for the main reading's.  Set by the
   PCSat solver's probe entry and reset when the probe ends (probes do not nest); a
   forked copy inherits the value at the fork, a domain the value of the
   domain that spawned it.  Decides nothing. *)
let reading_key =
  Stdlib.Domain.DLS.new_key
    ~split_from_parent:(fun r -> ref !r)
    (fun () -> ref "main")

let reading () = !(Stdlib.Domain.DLS.get reading_key)
let set_reading label = Stdlib.Domain.DLS.get reading_key := label

(* ["<reading>-<pid>"]: the per-process part of an instrument's file name *)
let dump_tag () = Printf.sprintf "%s-%d" (reading ()) (self_pid ())

(* the forked copies alive now that their parent may kill wholesale *)
let live : int list Atomic.t = Atomic.make []

let rec update_live f =
  let s = Atomic.get live in
  if not (Atomic.compare_and_set live s (f s)) then update_live f

let register pid = update_live (fun s -> pid :: s)
let unregister pid = update_live (List.filter (fun p -> p <> pid))

(* COAR_COPY_REPORT set (an instrument, read once at start-up): every forked
   copy keeps a phase account of its own and prints it when it ends
   ([PhaseTime.around_fork]), and a parent that stops a copy sends it SIGTERM
   first and gives it up to [copy_report_grace] seconds to print that report
   before the SIGKILL it always sends ([term_first]).  Unset, nothing in this
   file or at any kill site behaves differently.  Set, a copy is stopped up
   to that grace later than it would be (the kill was going to happen anyway;
   no answer is read from a copy being stopped), and nothing else changes. *)
let copy_report = Option.is_some (Sys.getenv_opt "COAR_COPY_REPORT")
let copy_report_grace = 0.5

(* [Some true] when [pid] has ended (a zombie or gone), from its
   [/proc/PID/stat]; set below, where that reading is defined *)
let ended_for_grace : (int -> bool) ref = ref (fun _ -> true)

(* [term_first ?group pids]: with [copy_report], SIGTERM to each of [pids]
   (and to its process group, with [group]), then wait until each has ended
   or [grace] seconds (default [copy_report_grace]) have passed; without it, nothing.  It never
   reaps (a caller's own [waitpid] still finds the copy) and never raises
   except an asynchronous exception (a run's timeout raised at a safe point
   of the wait), and then only after it has SIGKILLed [pids] (and their
   groups), so that a caller whose own kill is skipped by that exception
   leaves no copy running. *)
let term_first ?(group = false) ?(grace = copy_report_grace) pids =
  if copy_report && pids <> [] then (
    let send sg pid =
      (if group then try Unix.kill (-pid) sg with Unix.Unix_error _ -> ());
      try Unix.kill pid sg with Unix.Unix_error _ -> ()
    in
    List.iter (send Sys.sigterm) pids;
    let deadline = Unix.gettimeofday () +. grace in
    try
      while
        List.exists (fun p -> not (!ended_for_grace p)) pids
        && Unix.gettimeofday () < deadline
      do
        Thread.delay 0.01
      done
    with e ->
      List.iter (send Sys.sigkill) pids;
      raise e)

(* Ignore only an operating-system refusal of a best-effort signal.  Process
   control and resource exceptions belong to the caller and must escape. *)
let ignore_unix_error f =
  try f () with Unix.Unix_error _ -> ()

(* SIGKILL every registered copy.  With [copy_report], after [term_first] on
   them all.  Operating-system refusals are ignored; an asynchronous exception
   is preserved, after [term_first] has killed every copy when it was raised
   during the reporting grace. *)

let kill_live () =
  term_first (Atomic.get live);
  List.iter
    (fun pid -> ignore_unix_error (fun () -> Unix.kill pid Sys.sigkill))
    (Atomic.get live)

(* Set once, when this process has handed the rest of the run to a forked
   copy (a raced copy that won its race, [ParallelRace] of PCSat): from then on
   the process answers nothing, and the thread that set it waits for the copy
   and exits the process with the copy's status.  Never set back. *)
let handed = Atomic.make false

(* Set once, in a copy forked to answer one question into its parent's pipe
   (PCSat's [ForkedQuery.run_forked]), and never in the process that runs the
   problem or in a raced copy that continues the run.  Read by a caller that
   would otherwise fork a further copy for a question asked inside such a copy:
   the copy is already killed at its parent's budget, so a second fork would
   only add a fork's cost. *)
let in_question_copy = Atomic.make false (* global-ok: a fact of this process, set once in a forked copy *)

(* [before_verdict ()]: called on the program's ordinary output path just
   before a verdict is printed.  It runs [verdict_hook], which a racing
   library sets ([ParallelRace] of PCSat: a forked copy that was given the
   computation of the run but not yet the right to print asks its parent for
   that right here, and never returns when refused).  By default it does
   nothing.  It prints nothing and must be called outside any output
   operation. *)
let verdict_hook : (unit -> unit) ref = ref (fun () -> ())
let before_verdict () = !verdict_hook ()

(* the main thread of the main domain; module initialisation runs there *)
let main_thread = Thread.id (Thread.self ())

(* [park_if_handed ()]: a safe point of the main thread.  After a hand-over
   ([handed] set) it never returns: it kills the forked questions still
   registered ([kill_live]), whose answers nobody will read, and then sleeps
   forever, so that the main thread stops computing while the copy runs the
   rest of the program.  Otherwise, and always in any other thread, it returns
   at once; the test is one atomic read.

   Why this is exact.  After a hand-over the process's only remaining output
   is the copy's exit status, given by the thread that set [handed], which
   ends the process with [ProcessExit.immediately] (an [_exit]: no C exit
   handler runs under it) at whatever instruction the main thread is then
   executing; nothing the main thread computes after the
   hand-over is ever read (the race's [finish], the only way its answer could
   leave, never returns after one).  Parking only moves the main thread's
   stop to an earlier instruction of the same computation.

   What a caller must ensure: it is called where the main thread holds no lock
   that the exit path takes -- the exit path flushes the standard channels,
   prints the phase report (its own mutex) and kills the registered copies, so
   a caller must not be inside an output operation or the report's critical
   section.  Parking prints nothing, answers nothing, and sleeps in short
   steps outside the runtime lock, so the other threads (the one exiting the
   process, the phase account's signal watcher) keep running and a signal
   handler still runs. *)
(* The stop flags of the races this domain works for: a worker domain of a
   pool ([Util.Task]) holds its pool's flag and the flags the domain that made
   the pool held, so stopping a race stops the races nested inside its tasks
   too.  Empty in the main domain and in any domain no pool spawned. *)
let race_stops : bool Atomic.t list Domain.DLS.key =
  Domain.DLS.new_key (fun () -> [])

(* [race_stopped ()]: one of the races this domain works for was stopped *)
let race_stopped () = List.exists Atomic.get (Domain.DLS.get race_stops)

(* [park_if_stopped ()]: a safe point of a worker domain of a race.  Once the
   race the domain works for has been decided and stopped ([Util.Task.stop],
   called by the domain that read the race's answer), it never returns: it
   sleeps forever, so the domain stops taking processor time.  Otherwise, and
   always in a domain that works for no race (the main domain among them), it
   returns at once; the test is a domain-local read and one atomic read per
   enclosing race.

   Why this is exact.  A race's owner stops it only after it has read the
   answer it uses; the promise a stopped task would fill is never read again,
   so nothing it computes afterwards is read as an answer, and parking only
   moves its stop to an earlier instruction of a computation whose result is
   discarded.  What parking can change is only what a stopped task would have
   written, after the stop, into state it shares with the owner (a memo of
   validity answers, a context pool): every such entry is a fact that holds
   whoever wrote it, and whether the owner met it was already a matter of
   scheduling.

   What a caller must ensure: it is called where the domain holds no lock
   another domain may take after the race -- a parked domain never releases
   one.  A phase boundary is NOT such a point: the solver interface makes a
   new context, and forces a collection, inside phases while holding its
   process-wide context mutex, and a domain parked there blocked the owner's
   certificate step for ever (a 14 s task ran to a 900 s timeout).  The safe
   points are the two this tree calls it from: right before a solver check
   ([PhaseTime.z3], which no caller enters holding a mutex of the solver
   interface, the validity memos or the context pool, all of which guard
   table operations only) and between two phases of the CEGIS iteration
   (PCSat's coordinator, at the top of a task).  A parked domain sleeps
   outside the runtime lock in short steps, so the collector's
   stop-the-world and the signal handlers go on without it. *)
let park_if_stopped () =
  if race_stopped () then
    let rec sleep () =
      Thread.delay 1.;
      sleep ()
    in
    sleep ()

(* [park_hook]: run by [park_if_handed] on the main thread after [kill_live]
   and before it sleeps; [ignore] by default.  A racing library sets it
   ([ParallelRace] of PCSat: it replaces the parked image by a small waiter
   that keeps this pid, so that the parked process stops holding its heap).
   It either returns, and the main thread sleeps as before, or never returns.
   It must not print to the standard channels outside a capture of its own,
   since the process's output after a hand-over is only its report. *)
let park_hook : (unit -> unit) ref = ref (fun () -> ()) (* global-ok: per-process hook, set once at module initialisation *)

let park_if_handed () =
  if
    Atomic.get handed
    && Domain.is_main_domain ()
    && Thread.id (Thread.self ()) = main_thread
  then (
    kill_live ();
    !park_hook ();
    let rec sleep () =
      Thread.delay 1.;
      sleep ()
    in
    sleep ())

(* A copy forked by [fork_reserving] -- a raced copy, a forked question:
   the forks whose copy answers only into its parent's pipe -- is the
   process the kernel's out-of-memory killer takes first.  A plain [fork]
   (a portfolio stage, which is the run; an external tool's launcher) is
   left as it is.

   Right after the fork, the child writes 1000 (the most) to
   [/proc/self/oom_score_adj], after reading the value it inherited
   ([adj_at_fork]).  The process that forked is left alone.  So when a memory
   cgroup (a run's cap) is out of memory, the kernel kills a copy, the largest
   copy first, and the process that runs the problem survives as long as
   killing copies frees enough.  Before this, the kernel killed the largest
   process, which was the main process when it held more than any copy (a
   run with a raced probe copy beside it was killed at its cap while the copy
   lived on); the copy could only ever have answered a race.

   Why no answer can become wrong: every copy forked through
   [fork_reserving] answers
   only through a pipe its parent reads -- a raced copy's answer, a forked
   question's value -- and a copy killed by any signal answers nothing, which
   every reader already takes as "no answer": a race reads end of file as a
   copy that found nothing and continues with the process's own answer; a
   forked question returns [None], which its callers read as undecided.  So
   an out-of-memory kill of a copy loses at most that copy's answer, as a
   wall-clock kill of it does, and never makes an answer.  It changes nothing
   until a cgroup is out of memory.

   A copy given the rest of the run ([ParallelRace]: a raced copy that won)
   is the run from then on and calls [now_the_run], which puts back the value
   it inherited; a process may lower its own score back down to the floor a
   privileged writer set (0 unless one did), so this needs no privilege.
   Where the file cannot be written (not Linux, a read-only /proc) nothing
   happens. *)
let adj_at_fork : string option ref = ref None (* global-ok: a fact of this process, set once in a forked copy *)

let write_oom_score_adj v =
  match open_out "/proc/self/oom_score_adj" with
  | oc -> (
      try
        output_string oc v;
        close_out oc
      with Sys_error _ -> close_out_noerr oc)
  | exception Sys_error _ -> ()

let make_expendable () =
  (match open_in "/proc/self/oom_score_adj" with
  | ic ->
      (try adj_at_fork := Some (String.trim (input_line ic))
       with End_of_file | Sys_error _ -> ());
      close_in_noerr ic
  | exception Sys_error _ -> ());
  write_oom_score_adj "1000"

(* [now_the_run ()]: in a copy that has been given the rest of the run, its
   out-of-memory score back to what it inherited at its fork *)
let now_the_run () =
  match !adj_at_fork with
  | Some v -> write_oom_score_adj v
  | None -> ()

(* COAR_FORK_GROWTH set (a diagnostic, read once at start-up): how large
   forked copies grow beside what was reserved for them.  A copy reports, as
   it leaves through [ProcessExit.immediately], one stderr line
   [fork-growth-copy: pid=P reserved_mb=R hwm_mb=H private_mb=V] -- its
   reservation (-1 for a fork that reserved nothing), its peak resident set
   ([VmHWM], which counts pages still shared with its parent too) and the
   pages it holds as its own then; and a parent prints
   [fork-growth: pid=P reserved_mb=R max_private_seen_mb=M] when it drops a
   copy's reservation, [M] being the largest private holding read while the
   copy lived (read only when a fork's fit is tested, so a lower bound).  A
   copy killed outright (an out-of-memory kill) prints nothing itself.
   Unset, nothing is printed; set, no computation's result changes. *)
let growth_report = Option.is_some (Sys.getenv_opt "COAR_FORK_GROWTH")

(* the reservation of the fork being made, set by [fork_reserving] before it
   forks so that the copy knows its own; -1 for a plain [fork] *)
let reserving_now = ref (-1) (* global-ok: per fork, set and read on the forking thread around one fork *)

let mb b = b / 1048576

(* set below, where [private_bytes] is defined *)
let self_private_bytes : (unit -> int option) ref = ref (fun () -> None) (* global-ok: a forward reference, set once at start-up *)

let vm_hwm_kb () =
  match open_in "/proc/self/status" with
  | exception Sys_error _ -> -1
  | ic ->
      let r = ref (-1) in
      (try
         while !r < 0 do
           let l = input_line ic in
           if String.length l > 6 && String.sub l 0 6 = "VmHWM:" then
             match
               List.filter (fun s -> s <> "")
                 (String.split_on_char ' '
                    (String.map
                       (fun c -> if c = '\t' then ' ' else c)
                       (String.sub l 6 (String.length l - 6))))
             with
             | kb :: _ -> r := Option.value ~default:(-1) (int_of_string_opt kb)
             | [] -> ()
         done
       with End_of_file | Sys_error _ -> ());
      close_in_noerr ic;
      !r

(* What a forked copy does first, before [fork] returns in it: modules that
   hold a per-process resource the copy must not share (a log a library writes
   to from both sides of the fork) register a hook at start-up.  Run in the
   child only, newest registration first; the parent runs none.  Empty unless
   a diagnostic registers one. *)
let in_child_hooks : (unit -> unit) list ref = ref [] (* global-ok: per-process hooks, registered once at module initialisation *)

(* [fork ()] is [Core_unix.fork ()] whose child dies with its parent *)
let fork () =
  let parent = Unix.getpid () in
  let reserved = !reserving_now in
  reserving_now := -1;
  match Core_unix.fork () with
  | `In_the_child ->
      ignore (set_pdeathsig_kill () : bool);
      if Unix.getppid () <> parent then ProcessExit.immediately 1;
      if growth_report then
        ProcessExit.on_immediately :=
          (fun () ->
            let priv =
              match !self_private_bytes () with Some b -> mb b | None -> -1
            in
            prerr_string
              (Printf.sprintf
                 "fork-growth-copy: pid=%d reserved_mb=%d hwm_mb=%d private_mb=%d\n"
                 (Unix.getpid ())
                 (if reserved < 0 then -1 else mb reserved)
                 (let k = vm_hwm_kb () in if k < 0 then -1 else k / 1024)
                 priv);
            flush stderr);
      (* the copies registered so far are the parent's, not this child's: a
         child that killed them on its own way out would kill its siblings *)
      Atomic.set live [];
      (* nor is a hand-over of the parent the child's: a child forked while
         the parent was being handed over must not park its own main thread *)
      Atomic.set handed false;
      List.iter (fun h -> h ()) !in_child_hooks;
      `In_the_child
  | `In_the_parent _ as p -> p

(* What a fork may cost in memory, read off this process rather than guessed.

   A forked copy shares the parent's pages until either side writes one.  An
   OCaml copy writes to every page of the live major heap soon after it starts
   working: its own collector marks every reachable block, and marking writes
   the block's header.  So a copy of a process whose major heap is [h] bytes
   may come to hold up to [h] bytes more than the parent (plus whatever it
   allocates itself), measured as a second copy of a 3.4 GB process within
   15 s.

   [cgroup_headroom_bytes ()] is the least headroom (limit less usage) over
   every cgroup on this process's path, in either cgroup version, and [None]
   when no limit is readable in either (not Linux, no limit anywhere); see
   [cgroup_headroom_bytes_at] for what is read.  Usage includes reclaimable
   page cache in both versions, so the headroom errs low.

   [fork_fits ~heap_bytes ~headroom] holds when duplicating the whole major
   heap stays within the headroom: [headroom = None] (no limit to break) or
   [heap_bytes <= h].  It is the one-copy case of [fits] below, which every
   fork of this tree now asks. *)
(* [read_first_line path]: the first line of [path], [None] when the file
   cannot be opened or read.  A [/proc/PID/...] file of a copy that exits
   between the open and the read fails the read with [Sys_error "No such
   process"]; that is an absent reading like a failed open, never an
   exception out of a fit test (which would end the run that asked it). *)
let read_first_line path =
  match open_in path with
  | ic ->
      let l = try Some (input_line ic) with End_of_file | Sys_error _ -> None in
      close_in_noerr ic;
      l
  | exception Sys_error _ -> None

(* [read_lines path]: every line of [path], [None] when the file cannot be
   opened; a read that fails part-way keeps the lines read before it *)
let read_lines path =
  match open_in path with
  | ic ->
      let rec go acc =
        match input_line ic with
        | l -> go (l :: acc)
        | exception (End_of_file | Sys_error _) -> List.rev acc
      in
      let ls = go [] in
      close_in_noerr ic;
      Some ls
  | exception Sys_error _ -> None

(* [path_prefixes rel]: every prefix of the cgroup path [rel] that names a
   cgroup below the hierarchy's root, shortest first, [rel] itself last
   ("/a/b" gives "/a" and "/a/b"; "/" gives none) *)
let path_prefixes rel =
  let parts = List.filter (fun s -> s <> "") (String.split_on_char '/' rel) in
  let rec prefixes acc cur = function
    | [] -> List.rev acc
    | p :: rest ->
        let cur = cur ^ "/" ^ p in
        prefixes (cur :: acc) cur rest
  in
  prefixes [] "" parts

(* [least_headroom ~limit_file ~usage_file ~is_limit dirs]: the least
   [limit - usage] (never negative) over the directories [dirs] whose
   [limit_file] and [usage_file] both read as integers and whose limit
   satisfies [is_limit]; [None] when there is no such directory *)
let least_headroom ~limit_file ~usage_file ~is_limit dirs =
  List.fold_left
    (fun best dir ->
      match
        ( read_first_line (dir ^ "/" ^ limit_file),
          read_first_line (dir ^ "/" ^ usage_file) )
      with
      | Some mx, Some cur -> (
          match (int_of_string_opt mx, int_of_string_opt cur) with
          | Some mx, Some cur when is_limit mx ->
              let h = max 0 (mx - cur) in
              Some (match best with Some b -> min b h | None -> h)
          | _ -> best)
      | _ -> best)
    None dirs

(* [physical_bytes_at ~root]: [MemTotal] of [root/proc/meminfo] in bytes,
   [None] when unreadable *)
let physical_bytes_at ~root =
  match read_lines (root ^ "/proc/meminfo") with
  | None -> None
  | Some ls ->
      List.find_map
        (fun l ->
          let key = "MemTotal:" in
          let n = String.length key in
          if String.length l > n && String.sub l 0 n = key then
            match
              List.filter (fun s -> s <> "")
                (String.split_on_char ' ' (String.sub l n (String.length l - n)))
            with
            | kb :: _ -> Option.map (fun k -> k * 1024) (int_of_string_opt kb)
            | [] -> None
          else None)
        ls

(* [v1_memory_dir_at ~root rel]: the directory, under [root], of the cgroup
   v1 memory hierarchy holding the cgroup path [rel], read off
   [root/proc/self/mountinfo]: the first mount of filesystem type [cgroup]
   whose super options name the [memory] controller.  A mount's own root (the
   fourth field; not "/" inside a container that sees only a subtree) is
   stripped from [rel]; [None] when no such mount exists or [rel] lies
   outside the mounted subtree.  Mountinfo's fields are "id parent dev root
   mount-point options [optional fields] - fstype source super-options". *)
let rec v1_memory_dir_at ~root rel = v1_dir_at ~controller:"memory" ~root rel

(* [v1_dir_at ~controller ~root rel]: [v1_memory_dir_at] for the hierarchy
   whose super options name [controller] *)
and v1_dir_at ~controller ~root rel =
  match read_lines (root ^ "/proc/self/mountinfo") with
  | None -> None
  | Some ls ->
      List.find_map
        (fun l ->
          let fields = String.split_on_char ' ' l in
          let rec after_dash = function
            | "-" :: rest -> Some rest
            | _ :: rest -> after_dash rest
            | [] -> None
          in
          match (fields, after_dash fields) with
          | _ :: _ :: _ :: mroot :: mpoint :: _, Some ("cgroup" :: _ :: sopts :: _)
            when List.mem controller (String.split_on_char ',' sopts) ->
              if mroot = "/" then Some (root ^ mpoint, rel)
              else
                let n = String.length mroot in
                if
                  String.length rel >= n
                  && String.sub rel 0 n = mroot
                  && (String.length rel = n || rel.[n] = '/')
                then Some (root ^ mpoint, String.sub rel n (String.length rel - n))
                else None
          | _ -> None)
        ls

(* [cgroup_headroom_bytes_at ~root ()]: the headroom of this process's
   cgroups, every absolute path read prefixed by [root] (["" ] for the real
   system; a test passes a directory holding a fake tree).

   What it reads, from the lines of [/proc/self/cgroup]:
   - cgroup v2 (the line "0::PATH"): for PATH and every ancestor below the
     root, [/sys/fs/cgroup/DIR/memory.max] less [memory.current]; a
     [memory.max] of "max" is no limit.
   - cgroup v1 (a line "N:CONTROLLERS:PATH" whose comma-separated
     controllers include [memory]): for PATH and every ancestor below the
     hierarchy's root, inside the memory hierarchy's mount point
     ([v1_memory_dir_at]), [memory.limit_in_bytes] less
     [memory.usage_in_bytes].  v1 writes "unlimited" as a huge number
     (9223372036854771712 on a 4 KB-page kernel, beyond OCaml's [int]); any
     limit above physical memory ([MemTotal] of [/proc/meminfo]) is no limit,
     since it can never be the one that is reached first.  Ancestors count
     because v1 charges a child to its ancestors (hierarchical accounting,
     the only mode of current kernels).
   Result: the least headroom over every limit found in either version
   (both are read on a hybrid system; a v2 path whose directories carry no
   [memory.max] contributes nothing), [None] when there is none.  On a system
   with only v2 the v1 reading finds no [memory] line and the result is the v2
   reading alone. *)
let cgroup_headroom_bytes_at ~root () =
  match read_lines (root ^ "/proc/self/cgroup") with
  | None -> None
  | Some lines ->
      let v2 =
        match
          List.find_opt
            (fun l -> String.length l > 3 && String.sub l 0 3 = "0::")
            lines
        with
        | Some l ->
            let rel = String.sub l 3 (String.length l - 3) in
            least_headroom ~limit_file:"memory.max"
              ~usage_file:"memory.current" ~is_limit:(fun _ -> true)
              (List.map
                 (fun d -> root ^ "/sys/fs/cgroup" ^ d)
                 (path_prefixes rel))
        | None -> None
      in
      let v1 =
        let memory_path l =
          match String.split_on_char ':' l with
          | _ :: ctrls :: (_ :: _ as rest)
            when List.mem "memory" (String.split_on_char ',' ctrls) ->
              Some (String.concat ":" rest)
          | _ -> None
        in
        match List.find_map memory_path lines with
        | None -> None
        | Some rel -> (
            match v1_memory_dir_at ~root rel with
            | None -> None
            | Some (mount, rel) ->
                let is_limit =
                  match physical_bytes_at ~root with
                  | Some phys -> fun mx -> mx <= phys
                  | None -> fun _ -> true
                in
                least_headroom ~limit_file:"memory.limit_in_bytes"
                  ~usage_file:"memory.usage_in_bytes" ~is_limit
                  (List.map (fun d -> mount ^ d) (path_prefixes rel)))
      in
      match (v2, v1) with
      | Some a, Some b -> Some (min a b)
      | (Some _ as h), None | None, (Some _ as h) -> h
      | None, None -> None

let cgroup_headroom_bytes () = cgroup_headroom_bytes_at ~root:"" ()

(* [is_systemd_slice rel]: the cgroup path [rel] names a systemd slice -- its
   last component, a trailing "/" ignored, ends in ".slice" (user.slice,
   system.slice, user-1000.slice).  A slice is a grouping unit that holds the
   cgroups of many services and sessions, never one process tree's own;
   systemd places processes only in scopes and services below it. *)
let is_systemd_slice rel =
  let n = String.length rel in
  let r = if n > 1 && rel.[n - 1] = '/' then String.sub rel 0 (n - 1) else rel in
  Filename.check_suffix r ".slice"

(* [cgroup_cpu_s_at ~root ()]: the processor seconds the cgroup holding this
   process has used, over every process it has held (its own, its siblings',
   its children's, dead or alive), every absolute path prefixed by [root] as
   in [cgroup_headroom_bytes_at].  This is what a benchmarking harness that
   limits a run's processor time through a cgroup (BenchExec) counts, where
   [Unix.times] sees only this process and the children it has waited for.

   What it reads, from the lines of [/proc/self/cgroup]:
   - cgroup v2 ("0::PATH"): [usage_usec] of [/sys/fs/cgroup/PATH/cpu.stat],
     provided that directory has a [cgroup.type] file, which every cgroup has
     but the hierarchy's root: the root's [cpu.stat] is the whole machine's.
     Inside a cgroup namespace PATH is "/" and the mounted directory is the
     namespace's root, a real cgroup with its own [cgroup.type].
   - else cgroup v1 (a line "N:CONTROLLERS:PATH" naming [cpuacct], PATH not
     "/"): [cpuacct.usage] (nanoseconds) of PATH in the [cpuacct] hierarchy.
   Neither version is read at a systemd slice ([is_systemd_slice]): a slice
   groups every service or login session below it, so its count is many
   runs' (a host whose processes sat in v1's "cpu,cpuacct:/user.slice" read
   about 34,700 s there).  A v2 slice falls through to v1, whose path may be
   a run's own cgroup on a hybrid system.
   [None] when neither is readable.  Never raises. *)
let cgroup_cpu_s_at ~root () =
  match read_lines (root ^ "/proc/self/cgroup") with
  | None -> None
  | Some lines -> (
      let v2 =
        match
          List.find_opt
            (fun l -> String.length l > 3 && String.sub l 0 3 = "0::")
            lines
        with
        | None -> None
        | Some l -> (
            let rel = String.sub l 3 (String.length l - 3) in
            let dir =
              root ^ "/sys/fs/cgroup" ^ if rel = "/" then "" else rel
            in
            if is_systemd_slice rel then None
            else if not (Sys.file_exists (dir ^ "/cgroup.type")) then None
            else
              match read_lines (dir ^ "/cpu.stat") with
              | None -> None
              | Some ls ->
                  List.find_map
                    (fun l ->
                      match String.split_on_char ' ' l with
                      | [ "usage_usec"; n ] ->
                          Option.map
                            (fun u -> float_of_int u /. 1e6)
                            (int_of_string_opt n)
                      | _ -> None)
                    ls)
      in
      match v2 with
      | Some _ -> v2
      | None -> (
          let cpuacct_path l =
            match String.split_on_char ':' l with
            | _ :: ctrls :: (_ :: _ as rest)
              when List.mem "cpuacct" (String.split_on_char ',' ctrls) ->
                Some (String.concat ":" rest)
            | _ -> None
          in
          match List.find_map cpuacct_path lines with
          | None | Some "/" -> None
          | Some rel when is_systemd_slice rel -> None
          | Some rel -> (
              match v1_dir_at ~controller:"cpuacct" ~root rel with
              | None -> None
              | Some (mount, rel) ->
                  Option.bind
                    (read_first_line (mount ^ rel ^ "/cpuacct.usage"))
                    (fun n ->
                      Option.map
                        (fun ns -> float_of_int ns /. 1e9)
                        (int_of_string_opt (String.trim n))))))

(* the cgroup's reading when this module was initialised, at the program's
   start *)
let cgroup_cpu_s_at_start = cgroup_cpu_s_at ~root:"" ()

(* The most processor seconds a cgroup may have used when this program starts
   for its count to be taken as the run's.  A harness that gives each run a
   cgroup of its own (BenchExec, systemd-run) creates it empty just before
   the run, so at this program's start it holds only what the harness and a
   wrapper script did before starting CoAR -- under a second for the SV-COMP
   wrapper's first CoAR run, which does its compiling inside CoAR.  A cgroup
   that is not a slice but is still shared (a login session's scope, a
   container's or a service's cgroup) has normally run far longer.  The same
   bound, 30 s, is what the SV-COMP wrapper applies to its own reading. *)
let cgroup_start_max_s = 30.

(* [run_cpu_used_with ~own ~at_start ~now ~limit_s]: the decision of
   [run_cpu_used_s], apart from the readings so that it can be tested: [own]
   is the process's own count, [at_start] the cgroup's reading at the
   program's start and [now ()] its reading now.  The cgroup's count is used,
   as the larger of it and [own], only when [at_start] is [Some s0] with
   [s0 <= cgroup_start_max_s] and [s0 < limit_s], and [now ()] is read only
   then; otherwise the result is [own].  So the result is never below [own]. *)
let run_cpu_used_with ~own ~at_start ~now ~limit_s =
  match at_start with
  | Some s0 when s0 <= cgroup_start_max_s && s0 < limit_s -> (
      match now () with Some n -> Float.max own n | None -> own)
  | Some _ | None -> own

(* [run_cpu_used_s ~limit_s]: the processor seconds the run this process
   belongs to has used, as close to a harness's count as the process can see:
   the larger of this process's own time (every domain) plus the children it
   has waited for ([Unix.times]), and its cgroup's count
   ([cgroup_cpu_s_at], which never reads a systemd slice).  The cgroup's count
   is believed only when at this program's start it was at most
   [cgroup_start_max_s] and below [limit_s] ([run_cpu_used_with]): a cgroup
   that had already been running a while before this program began is not a
   cgroup of one run started with it (a login session's, a service's), and its
   count would include other processes' time and bring the deadline forward.
   The price: a CoAR started late inside a run's own cgroup (a second CoAR run
   after a first one, by a wrapper) is not believed either, and counts only its
   own time, as it did before cgroups were read.  Never below the process's
   own reading, so a deadline computed from it is never later than one
   computed from [Unix.times] alone. *)
let run_cpu_used_s ~limit_s =
  let t = Unix.times () in
  let own =
    t.Unix.tms_utime +. t.Unix.tms_stime +. t.Unix.tms_cutime +. t.Unix.tms_cstime
  in
  run_cpu_used_with ~own ~at_start:cgroup_cpu_s_at_start
    ~now:(cgroup_cpu_s_at ~root:"") ~limit_s

let fork_fits ~heap_bytes ~headroom =
  match headroom with None -> true | Some h -> heap_bytes <= h

(* the bytes of this domain's major heap, as [Gc.quick_stat] reports them *)
let major_heap_bytes () = (Gc.quick_stat ()).Gc.heap_words * (Sys.word_size / 8)

(* the largest the major heap has been in this process, in bytes *)
let top_heap_bytes () =
  (Gc.quick_stat ()).Gc.top_heap_words * (Sys.word_size / 8)

(* [process_alive pid]: [pid] names a process that still holds its memory --
   it exists and is neither a zombie ([Z]) nor dead ([X]) in
   [/proc/PID/stat]; false when that file cannot be read *)
let process_alive pid =
  match read_first_line (Printf.sprintf "/proc/%d/stat" pid) with
  | None -> false
  | Some l -> (
      (* the state is the first field after the parenthesised command name,
         which may itself contain spaces and parentheses *)
      match String.rindex_opt l ')' with
      | Some i when i + 2 < String.length l -> (
          match l.[i + 2] with 'Z' | 'X' -> false | _ -> true)
      | _ -> false)

let () = ended_for_grace := fun pid -> not (process_alive pid)

(* [parent_of pid]: the parent's id, the second field after the parenthesised
   command name of [/proc/PID/stat]; [None] when that file cannot be read *)
let parent_of pid =
  match read_first_line (Printf.sprintf "/proc/%d/stat" pid) with
  | None -> None
  | Some l -> (
      match String.rindex_opt l ')' with
      | Some i when i + 2 < String.length l -> (
          match
            String.split_on_char ' '
              (String.sub l (i + 2) (String.length l - i - 2))
          with
          | _state :: ppid :: _ -> int_of_string_opt ppid
          | _ -> None)
      | _ -> None)

(* [descendants pid]: the processes whose chain of parents reaches [pid]
   ([pid] excluded), from one scan of [/proc]; [] where [/proc] cannot be
   read (not Linux) *)
let descendants pid =
  let pairs =
    match Sys.readdir "/proc" with
    | exception Sys_error _ -> []
    | entries ->
        Array.fold_left
          (fun acc e ->
            match int_of_string_opt e with
            | None -> acc
            | Some p -> (
                match parent_of p with
                | Some pp -> (p, pp) :: acc
                | None -> acc))
          [] entries
  in
  let rec close found frontier =
    if frontier = [] then found
    else
      let next =
        List.filter_map
          (fun (p, pp) ->
            if List.mem pp frontier && not (List.mem p found) then Some p
            else None)
          pairs
      in
      close (found @ next) next
  in
  close [] [ pid ]

(* [kill_tree pid]: SIGKILL to [pid] and to every process descending from it
   when called; never raises (a process that is already gone is skipped) and
   never reaps ([pid]'s own parent still waits for it).

   Why a tree and not a group: a forked copy that runs an external solver
   reaches it through a shell, and possibly GNU [timeout], which moves its
   child into a process group of its own, so killing the copy's group misses
   it; and killing the copy alone would leave its children reparented and
   running, their answers unread.  So the copy is stopped first (SIGSTOP: it
   forks nothing more), its descendants are collected and stopped, the scan is
   repeated until it finds no new process (a descendant may have forked before
   it was stopped), and then every process found is killed.  A process
   started by a descendant after the last scan and before its kill is the one
   that can escape; with every collected process stopped, none can. *)
let kill_tree pid =
  let send sg p = try Unix.kill p sg with Unix.Unix_error _ -> () in
  send Sys.sigstop pid;
  let rec gather seen =
    let now = descendants pid in
    let fresh = List.filter (fun p -> not (List.mem p seen)) now in
    if fresh = [] then seen
    else (
      List.iter (send Sys.sigstop) fresh;
      gather (seen @ fresh))
  in
  let tree = gather [] in
  (* SIGKILL ends a stopped process at once (Linux, POSIX) *)
  List.iter (send Sys.sigkill) (pid :: tree)

(* [private_bytes pid]: the memory [pid] holds as its own, the
   [Private_Clean] plus [Private_Dirty] lines of [/proc/PID/smaps_rollup]:
   the pages mapped by that process alone, which for a forked copy are the
   pages it (or its parent, writing the shared original) has copied since
   the fork.  [None] when the file cannot be read *)
let private_bytes pid =
  match open_in (Printf.sprintf "/proc/%d/smaps_rollup" pid) with
  | exception Sys_error _ -> None
  | ic ->
      let total = ref 0 and seen = ref false in
      (try
         while true do
           let l = input_line ic in
           let field name =
             let n = String.length name in
             if String.length l > n && String.sub l 0 n = name then
               match
                 List.filter (fun s -> s <> "")
                   (String.split_on_char ' '
                      (String.sub l n (String.length l - n)))
               with
               | kb :: _ -> (
                   match int_of_string_opt kb with
                   | Some k ->
                       seen := true;
                       total := !total + (k * 1024)
                   | None -> ())
               | [] -> ()
           in
           field "Private_Clean:";
           field "Private_Dirty:"
         done
       with End_of_file | Sys_error _ -> ());
      close_in_noerr ic;
      if !seen then Some !total else None

let () =
  self_private_bytes := fun () -> private_bytes (Unix.getpid ())

(* The readings the fit test takes, as functions so that a test can replace
   them by fixed figures ([readings]); [real_readings] reads this process and
   its cgroups as described above. *)
type readings = {
  headroom : unit -> int option;
  heap : unit -> int;
  top_heap : unit -> int;
  alive : int -> bool;
  charged : int -> int option;
}

let real_readings =
  {
    headroom = cgroup_headroom_bytes;
    heap = major_heap_bytes;
    top_heap = top_heap_bytes;
    alive = process_alive;
    charged = private_bytes;
  }

let readings = ref real_readings

(* The shared budget of the copies alive at once.

   Every fork made through [fork_reserving] records, in the process that
   forked, the copy's pid and the bytes the copy was expected to come to hold
   as its own when it was forked (its reservation).  A copy keeps the records
   it inherits: its siblings and cousins charge the same cgroups it does.  A
   record whose process is gone (exited, a zombie, unreadable) is dropped at
   the next reading, so no reaping site has to release it.

   [pending_bytes ()] is what the live copies may still add to the cgroups:
   the sum, over live records, of the reservation less what the copy already
   holds as its own ([charged]; the whole reservation when that cannot be
   read).  The part already held is in [memory.current], hence in the
   headroom, so the two are not counted twice. *)
let reservations : (int * int) list Atomic.t = Atomic.make []

let rec update_reservations f =
  let s = Atomic.get reservations in
  if not (Atomic.compare_and_set reservations s (f s)) then
    update_reservations f

let reserve pid bytes = update_reservations (fun s -> (pid, max 0 bytes) :: s)

(* under [growth_report]: the largest private holding read of each copy
   with a reservation, by pid *)
let max_seen : (int, int) Hashtbl.t = Hashtbl.create 16 (* global-ok: per-process diagnostic beside the per-process reservations *)

let pending_bytes () =
  let r = !readings in
  update_reservations
    (List.filter (fun (pid, bytes) ->
         let alive = r.alive pid in
         if growth_report && not alive then (
           prerr_string
             (Printf.sprintf
                "fork-growth: pid=%d reserved_mb=%d max_private_seen_mb=%d\n"
                pid (mb bytes)
                (match Hashtbl.find_opt max_seen pid with
                | Some m -> mb m
                | None -> -1));
           flush stderr;
           Hashtbl.remove max_seen pid);
         alive));
  List.fold_left
    (fun acc (pid, bytes) ->
      let held = match r.charged pid with Some c -> c | None -> 0 in
      if growth_report then (
        match Hashtbl.find_opt max_seen pid with
        | Some m when m >= held -> ()
        | _ -> Hashtbl.replace max_seen pid held);
      acc + max 0 (bytes - held))
    0 (Atomic.get reservations)

(* [peak_excess_bytes ()]: how far above its current major heap this
   process's major heap has already been ([top_heap - heap], never
   negative).  The estimate of a copy's own growth for a copy that does work
   of the kind the process has done (a probe or a pass that preprocesses and
   solves the problem again, a raced copy that may continue the whole run):
   such a copy may come to need the heap the process once needed. *)
let peak_excess_bytes () =
  let r = !readings in
  max 0 (r.top_heap () - r.heap ())

(* [copy_need ?growth ()]: the bytes a copy forked now is expected to come to
   hold as its own: the whole major heap, which its collector writes, plus
   [growth] (an estimate of what it allocates beyond that; 0 by default) *)
let copy_need ?(growth = 0) () = !readings.heap () + max 0 growth

(* [fits_figures ~headroom ~need ~pending]: the decision, from figures:
   [headroom = None] (no limit to break) or [need + pending <= h] *)
let fits_figures ~headroom ~need ~pending =
  match headroom with None -> true | Some h -> need + pending <= h

(* [fits ?growth ()]: may a copy be forked now?

   Guarantee (under no other process's growth): when it holds and the copy is
   forked at once, then even if every live copy grows to its reservation and
   the new copy holds [copy_need ?growth ()] bytes of its own, no cgroup on
   this process's path exceeds the limit read now -- the headroom is read
   after the live copies' current holding is already charged, and their
   remaining growth ([pending_bytes]) and the new copy's need are added.
   With no readable limit it holds.

   What it estimates and does not bound: a copy's own allocation beyond its
   duplicate heap is [growth], which the caller supplies (0 by default;
   [peak_excess_bytes] where the copy repeats the process's work); memory
   outside the OCaml heap (Z3's own) is not counted; the growth of the
   process that forks, and of processes outside this one's copies (a parked
   parent, another run in the same slice), is seen only through what they
   already hold.  So it errs high when a copy ends before its first major
   cycle, and low when the copy or its parent allocates beyond the estimate;
   a test that holds can still be followed by a cap kill, but a test that
   fails names a copy the readings say cannot fit. *)
let fits ?growth () =
  let r = !readings in
  fits_figures ~headroom:(r.headroom ()) ~need:(copy_need ?growth ())
    ~pending:(pending_bytes ())

(* [fits_need need]: [fits] for a copy whose own holding the caller bounds by
   [need] bytes in place of [copy_need] -- a copy that lives for one short
   question with its collector relaxed, so that it writes few of the heap
   pages it shares with this process, and is killed before it can grow past
   [need] at a rate the caller has measured.  The same guarantee as [fits],
   under that bound instead of [copy_need]'s. *)
let fits_need need =
  let r = !readings in
  fits_figures ~headroom:(r.headroom ()) ~need ~pending:(pending_bytes ())

(* forks refused by [fits] in this process, for the phase account and tests *)
let refused = Atomic.make 0

(* [fork_reserving ~bytes ()] is [fork ()] that, in the parent, records the
   copy's reservation of [bytes] in the shared budget ([reserve]) *)
let fork_reserving ~bytes () =
  reserving_now := bytes;
  match fork () with
  | `In_the_child ->
      make_expendable ();
      `In_the_child
  | `In_the_parent pid as p ->
      reserve (Core.Pid.to_int pid) bytes;
      p
