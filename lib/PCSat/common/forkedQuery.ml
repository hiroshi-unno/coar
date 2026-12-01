open Core

(* Run a computation in a forked copy of this process and give up on it after
   a wall-clock budget, killing the copy.

   Why a process: a Z3 call over a formula that binds a sequence under a
   quantifier can run in the sequence theory's own loops without reaching the
   points where Z3 checks its [timeout] parameter or a cancellation, and the
   alarm-based timer of this tree cannot interrupt a foreign call either.  One
   such validation query was observed running for minutes under a 5 s budget,
   with every sample of a profile inside the sequence theory.  Killing a
   process is the one bound that holds whatever the callee does.

   Contract: [run ~ms f] returns [Some (f ())] when a forked copy computed it
   and sent it back within [ms] milliseconds, and [None] when the copy ran out
   of time, died, raised, or could not be forked.  The copy is always killed
   and reaped before [run] returns or raises (an exception from the parent's
   own timer included).  [f] runs in the copy, so any state it changes --
   solver contexts, global tables, counters -- is changed in the copy only and
   the parent continues exactly as if [f] had not been called; the value is
   sent back with [Marshal] (closures allowed, the copy being this very
   program).  So [f] must return a value that survives marshalling, and a
   value of an EXTENSIBLE variant does not: its constructor is matched by
   the identity of a slot created at start-up, the unmarshalled value carries
   a copy of that slot, and every match on it falls to the catch-all -- a
   solver model sent back whole raised "unknown sort" on its first use.  Send
   back plain data (a verdict, an integer, a string) and recompute the rest in
   the parent.  Output buffered before the call is flushed first, so that it
   is not written twice.

   What it relies on: the copy is forked from a process with one running
   domain (OCaml refuses to fork otherwise, and [run] then answers [None]; the
   phase-time account therefore watches with a thread, not a domain, and
   [Common.PhaseTime.around_fork] switches it off in the copy);
   interval timers are not inherited by a forked process, so the parent's
   alarm cannot fire in the copy; and the copy leaves through
   [Common.ProcessExit.immediately] (an [_exit]), so no finaliser or exit
   hook of the parent, OCaml or C, runs twice;
   and the copy never outlives this process, whatever kills it
   ([Common.ForkGuard.fork]), so a run stopped mid-question leaves no solver
   running.
   A Z3 call made in the copy should not arm Z3's own timer: the thread that
   serves it does not exist in a forked process, so the timer cannot fire, and
   its teardown may wait for that thread (expected from the design of Z3's
   timer, not observed); the kill is the budget instead. *)

(* the forked copies alive now, so that a process about to exit on another's
   behalf ([ParallelRace]) or on a SIGTERM report can kill them at once; a copy
   also dies with its parent whatever kills the latter ([Common.ForkGuard]) *)
let kill_live = Common.ForkGuard.kill_live

(* [fits_or_count ?growth ()]: [Common.ForkGuard.fits ?growth ()], and when
   it fails the refusal is counted ([Common.ForkGuard.refused]) and shown in
   the phase account as the event [fork-refused/memory], so that a question
   not asked for want of memory is never silent *)
let fits_or_count ?growth ?need () =
  (match need with
   | Some n -> Common.ForkGuard.fits_need n
   | None -> Common.ForkGuard.fits ?growth ())
  || begin
       Atomic.incr Common.ForkGuard.refused;
       Common.PhaseTime.event_here "fork-refused/memory";
       false
     end

(* A named copy's standard error.  Copies raced at once share their parent's
   standard error, so a diagnostic line of one copy can be read as another's
   (a line of a raced negation's attempt was once read as the bound's own).
   For a copy given a name, [create] makes a pipe before the fork; the copy
   puts the pipe's write end in place of its file descriptor 2 ([attach]), so
   everything it writes there -- this program's traces, and the output of any
   external solver it starts, which inherits the descriptor -- goes to the
   parent; the parent reads the pipe while it waits ([read_some]) and writes
   each complete line to its own standard error behind the prefix
   ["[<name>] "], whole lines at a time, so lines of two copies no longer mix
   within a line either.

   Contract: only standard error is redirected, never standard output (an
   answer printed there is untouched), and nothing the copy computes reads
   the descriptor, so a copy computes exactly what it computes unnamed.
   A line reaches the parent's standard error when the parent reads it, not
   when it was written (the parent reads whenever it waits on its copies,
   and drains what is left once a copy is gone: [finish]); a line still in
   the pipe when the parent itself is killed is lost.  A copy writing
   while its parent is not reading (between forks, or under a stop's grace)
   blocks after the pipe's buffer, 64 KiB on Linux, until the parent reads.
   [finish] reads without blocking, since a descendant the copy started may
   still hold the write end, and is idempotent. *)
module Named_stderr = struct
  type t = {
    prefix : string;
    rd : Core_unix.File_descr.t;
    wr : Core_unix.File_descr.t;
    pending : Buffer.t;  (** the read part of an unfinished line *)
    mutable at_eof : bool;  (** every write end is closed, or a read failed *)
    mutable closed : bool;  (** [finish] has run *)
  }

  let quietly g = try g () with exn when not (Common.Timer.is_async exn) -> ()

  (* [None] when no name is given or no pipe can be made: the copy then
     writes to the shared standard error, as an unnamed copy does *)
  let create = function
    | None -> None
    | Some name -> (
        match Core_unix.pipe () with
        | exception exn when not (Common.Timer.is_async exn) -> None
        | rd, wr ->
            Some
              {
                prefix = "[" ^ name ^ "] ";
                rd;
                wr;
                pending = Buffer.create 256;
                at_eof = false;
                closed = false;
              })

  (* in the copy, right after the fork, before it runs anything *)
  let attach t =
    Core_unix.dup2 ~src:t.wr ~dst:Core_unix.stderr ();
    Core_unix.close t.wr;
    Core_unix.close t.rd

  (* in the parent, right after the fork (or when the fork failed) *)
  let parent_side t = quietly (fun () -> Core_unix.close t.wr)

  (* writes the complete lines of [pending] (all of it with [final]) *)
  let emit ~final t =
    let s = Buffer.contents t.pending in
    let upto =
      if final then String.length s
      else match String.rindex s '\n' with Some i -> i + 1 | None -> 0
    in
    if upto > 0 then (
      let lines = String.split_lines (String.prefix s upto) in
      let out = Buffer.create (upto + (List.length lines * String.length t.prefix)) in
      List.iter lines ~f:(fun l ->
          Buffer.add_string out t.prefix;
          Buffer.add_string out l;
          Buffer.add_char out '\n');
      Buffer.clear t.pending;
      Buffer.add_string t.pending (String.drop_prefix s upto);
      Out_channel.output_string stderr (Buffer.contents out);
      Out_channel.flush stderr)

  let chunk = Bytes.create 65536 (* global-ok: a scratch buffer of this process, emptied into [pending] by each read before the next *)

  (* one read, when [t.rd] is readable; end of file or a failed read
     (EAGAIN included, under [finish]) ends the reading *)
  let read_some t =
    let n =
      try Core_unix.read t.rd ~buf:chunk ~pos:0 ~len:65536
      with exn when not (Common.Timer.is_async exn) -> 0
    in
    if n = 0 then t.at_eof <- true
    else (
      Buffer.add_subbytes t.pending chunk ~pos:0 ~len:n;
      emit ~final:false t)

  (* the read end while more may come, for [select] *)
  let live t = if t.closed || t.at_eof then None else Some t.rd

  (* reads what is left without waiting, writes it out, closes the pipe *)
  let finish t =
    if not t.closed then (
      t.closed <- true;
      quietly (fun () ->
          Core_unix.set_nonblock t.rd;
          let rec drain () =
            if not t.at_eof then (
              read_some t;
              drain ())
          in
          drain ());
      quietly (fun () -> emit ~final:true t);
      quietly (fun () -> Core_unix.close t.rd))
end

(* [run_forked ?growth ~ms f] is [run] with the two ways of getting nothing
   told apart: [`Value v] when a forked copy computed [v = f ()] and sent it
   back within [ms] milliseconds; [`Lost] when a copy was forked and ran out
   of time, died or raised (it has been killed and reaped); [`Not_forked]
   when no copy could be made (no pipe, or a fork refused, as OCaml refuses
   one while other domains run, or a copy that does not fit the memory
   budget: [Common.ForkGuard.fits ?growth ()] fails, [growth] being the
   caller's estimate of what the copy allocates beyond its duplicate heap, 0
   by default; or, with [need], [Common.ForkGuard.fits_need need], for a
   short-lived copy whose own holding its caller bounds), in which case [f]
   has not run anywhere and a caller may run
   it in this process instead.  A copy that is forked reserves its expected
   size in the budget for as long as it lives, and runs [f] with
   [Common.ForkGuard.in_question_copy] set, so that a question [f] asks is not
   forked again by a caller that reads it.  With [name], every line the copy
   writes to standard error reaches this process's behind ["[<name>] "]
   ([Named_stderr]); without it, the copy writes there directly. *)
let run_forked ?growth ?need ?name ~ms (f : unit -> 'a) :
    [ `Value of 'a | `Lost | `Not_forked ] =
  Stdlib.flush_all ();
  if not (fits_or_count ?growth ?need ()) then `Not_forked
  else
  match Core_unix.pipe () with
  | exception exn when not (Common.Timer.is_async exn) -> `Not_forked
  | rd, wr -> (
      let named = Named_stderr.create name in
      (* the fork's own cost, charged in the parent only: the child leaves the
         frame open in an account that is off there *)
      let fork_tok = Common.PhaseTime.start "fork" in
      let bytes =
        match need with
        | Some n -> n
        | None -> Common.ForkGuard.copy_need ?growth ()
      in
      match
        Common.PhaseTime.around_fork
          (Common.ForkGuard.fork_reserving ~bytes)
      with
      | exception exn when not (Common.Timer.is_async exn) ->
          Common.PhaseTime.stop fork_tok;
          Core_unix.close rd;
          Core_unix.close wr;
          Option.iter named ~f:(fun t ->
              Named_stderr.parent_side t;
              Named_stderr.finish t);
          `Not_forked
      | `In_the_child ->
          Option.iter named ~f:(fun t ->
              Named_stderr.quietly (fun () -> Named_stderr.attach t));
          let started = Common.PhaseTime.now () in
          Atomic.set Common.ForkGuard.in_question_copy true;
          Core_unix.close rd;
          (try
             let payload =
               Stdlib.Marshal.to_string (f ()) [ Stdlib.Marshal.Closures ]
             in
             let oc = Core_unix.out_channel_of_descr wr in
             Stdlib.output_string oc payload;
             Stdlib.flush oc
           with exn when not (Common.Timer.is_async exn) ->
             (* the parent reads a copy that raised as one that sent nothing
                (its caller's undecided answer); with [COAR_FORK_EXN] set
                (instrument only) the exception is named on stderr, so that
                a question that fails is told apart from one that runs out *)
             if Option.is_some (Sys.getenv "COAR_FORK_EXN") then (
               prerr_endline ("forked-query-raised: " ^ Exn.to_string exn);
               Stdlib.flush stderr));
          Common.PhaseTime.child_line ~started;
          Common.ProcessExit.immediately 0
      | `In_the_parent pid ->
          Common.PhaseTime.stop fork_tok;
          Common.ForkGuard.register (Pid.to_int pid);
          Core_unix.close wr;
          Option.iter named ~f:Named_stderr.parent_side;
          let reaped = ref false in
          let buf = Buffer.create 4096 in
          let chunk = Bytes.create 65536 in
          let deadline =
            Time_float.add (Common.Clock.now_float ())
              (Time_float.Span.of_ms (Float.of_int ms))
          in
          Exn.protect
            ~f:(fun () ->
              (* [true] once the copy closed its end, i.e. sent everything *)
              let rec read_until_eof () =
                let left = Time_float.diff deadline (Common.Clock.now_float ()) in
                if Time_float.Span.(left <= zero) then false
                else
                  let ready =
                    Core_unix.select ~restart:true
                      ~read:
                        (rd
                        :: Option.to_list
                             (Option.bind named ~f:Named_stderr.live))
                      ~write:[] ~except:[]
                      ~timeout:
                        (`After
                           (Time_ns.Span.of_sec (Time_float.Span.to_sec left)))
                      ()
                  in
                  Option.iter named ~f:(fun t ->
                      if List.mem ready.read t.rd ~equal:Core_unix.File_descr.equal
                      then Named_stderr.read_some t);
                  if not (List.mem ready.read rd ~equal:Core_unix.File_descr.equal)
                  then read_until_eof ()
                  else
                    let n = Core_unix.read rd ~buf:chunk ~pos:0 ~len:65536 in
                    if n = 0 then true
                    else (
                      Buffer.add_subbytes buf chunk ~pos:0 ~len:n;
                      read_until_eof ())
              in
              if Common.PhaseTime.with_phase "wait" read_until_eof then (
                ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t);
                reaped := true;
                if Buffer.length buf = 0 then `Lost
                else `Value (Stdlib.Marshal.from_string (Buffer.contents buf) 0))
              else `Lost)
            ~finally:(fun () ->
              let quietly g =
                try g () with exn when not (Common.Timer.is_async exn) -> ()
              in
              quietly (fun () -> Core_unix.close rd);
              if not !reaped then (
                (* under COAR_COPY_REPORT the copy is first given its grace
                   to report; nothing otherwise *)
                Common.ForkGuard.term_first [ Pid.to_int pid ];
                quietly (fun () -> Signal_unix.send_i Signal.kill (`Pid pid));
                quietly (fun () ->
                    ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t)));
              Option.iter named ~f:Named_stderr.finish;
              Common.ForkGuard.unregister (Pid.to_int pid))
      )

(* A copy started now and read later, for a question whose answer is wanted
   only if another one, asked meanwhile in this process or in a copy of its
   own, leaves it undecided: [start ~ms f] forks a copy computing [f ()] and
   returns at once; [await p] waits for its value until [ms] milliseconds
   after the start; [cancel p] kills it unread.  Contract: as [run]'s, with
   the budget counted from [start]: [await] returns [Some v] when the copy
   sent [v = f ()] back within the budget, and [None] otherwise.  [await]
   may come after the budget has run out; it then reads, without waiting,
   a value the copy had already sent, and only if the copy computed it within
   the budget (the copy stamps its value with the moment it was computed;
   the clock is this machine's, shared by both processes).  After
   [await] or [cancel] the copy has been killed and reaped, and a second call
   of either does nothing ([await] then answers [None]).  [start] answers
   [None] (and runs [f] nowhere) when no copy can be made, as [run_forked]'s
   [`Not_forked]; [need] is passed to the memory test as there.  The caller
   must [await] or [cancel] every started copy on every path, exceptions
   included; a copy left unread still dies with this process. *)
type 'a pending = {
  pid : Pid.t;
  rd : Core_unix.File_descr.t;
  deadline : Time_float.t;
  mutable finished : bool;
}

let start ?need ~ms (f : unit -> 'a) : 'a pending option =
  Stdlib.flush_all ();
  if not (fits_or_count ?need ()) then None
  else
    match Core_unix.pipe () with
    | exception exn when not (Common.Timer.is_async exn) -> None
    | rd, wr -> (
        let fork_tok = Common.PhaseTime.start "fork" in
        let bytes =
          match need with
          | Some n -> n
          | None -> Common.ForkGuard.copy_need ()
        in
        match
          Common.PhaseTime.around_fork (Common.ForkGuard.fork_reserving ~bytes)
        with
        | exception exn when not (Common.Timer.is_async exn) ->
            Common.PhaseTime.stop fork_tok;
            Core_unix.close rd;
            Core_unix.close wr;
            None
        | `In_the_child ->
            let started = Common.PhaseTime.now () in
            Atomic.set Common.ForkGuard.in_question_copy true;
            Core_unix.close rd;
            (try
               let v = f () in
               (* the value with the moment it was computed, so that a
                  value read after the deadline counts only when it was
                  ready before it *)
               let payload =
                 Stdlib.Marshal.to_string
                   (Common.Clock.now_float (), v)
                   [ Stdlib.Marshal.Closures ]
               in
               let oc = Core_unix.out_channel_of_descr wr in
               Stdlib.output_string oc payload;
               Stdlib.flush oc
             with exn when not (Common.Timer.is_async exn) -> ());
            Common.PhaseTime.child_line ~started;
            Common.ProcessExit.immediately 0
        | `In_the_parent pid ->
            Common.PhaseTime.stop fork_tok;
            Common.ForkGuard.register (Pid.to_int pid);
            Core_unix.close wr;
            Some
              {
                pid;
                rd;
                deadline =
                  Time_float.add (Common.Clock.now_float ())
                    (Time_float.Span.of_ms (Float.of_int ms));
                finished = false;
              })

(* kill (unless [reaped]) and forget the copy of [p]; once only *)
let release ~reaped p =
  if not p.finished then (
    p.finished <- true;
    let quietly g =
      try g () with exn when not (Common.Timer.is_async exn) -> ()
    in
    quietly (fun () -> Core_unix.close p.rd);
    if not reaped then (
      Common.ForkGuard.term_first [ Pid.to_int p.pid ];
      quietly (fun () -> Signal_unix.send_i Signal.kill (`Pid p.pid));
      quietly (fun () ->
          ignore (Core_unix.waitpid p.pid : Core_unix.Exit_or_signal.t)));
    Common.ForkGuard.unregister (Pid.to_int p.pid))

let cancel p = release ~reaped:false p

let await (p : 'a pending) : 'a option =
  if p.finished then None
  else
    let reaped = ref false in
    Exn.protect
      ~f:(fun () ->
        let buf = Buffer.create 4096 in
        let chunk = Bytes.create 65536 in
        (* until end of file or the deadline; once the deadline has passed
           (the caller may come late), only what is already written is
           read, without waiting *)
        let rec read_until_eof () =
          let left = Time_float.diff p.deadline (Common.Clock.now_float ()) in
          let late = Time_float.Span.(left <= zero) in
          let ready =
            Core_unix.select ~restart:true ~read:[ p.rd ] ~write:[] ~except:[]
              ~timeout:
                (if late then `Immediately
                 else `After (Time_ns.Span.of_sec (Time_float.Span.to_sec left)))
              ()
          in
          if List.is_empty ready.read then if late then false else read_until_eof ()
          else
            let n = Core_unix.read p.rd ~buf:chunk ~pos:0 ~len:65536 in
            if n = 0 then true
            else (
              Buffer.add_subbytes buf chunk ~pos:0 ~len:n;
              read_until_eof ())
        in
        if Common.PhaseTime.with_phase "wait" read_until_eof then (
          ignore (Core_unix.waitpid p.pid : Core_unix.Exit_or_signal.t);
          reaped := true;
          if Buffer.length buf = 0 then None
          else
            let (finished : Time_float.t), v =
              Stdlib.Marshal.from_string (Buffer.contents buf) 0
            in
            (* a value computed after the budget ran out is one a copy
               killed at its deadline would not have sent *)
            if Time_float.( <= ) finished p.deadline then Some v else None)
        else None)
      ~finally:(fun () -> release ~reaped:!reaped p)

(* [ready ~ms ps]: the copies of [ps] that have sent their value or ended (their
   end of the pipe is readable), waiting up to [ms] milliseconds ([None]: until
   one of them is) for at least one; [[]] when none is within [ms].  It reads
   nothing and kills nothing, so a copy not yet ready keeps running and may
   still be [await]ed or [cancel]led; a copy already [await]ed or [cancel]led is
   never returned.  An [await] of a copy it returns waits at most until the
   copy has ended (a copy writes its whole value before closing its end). *)
let ready ~ms (ps : 'a pending list) : 'a pending list =
  let live = List.filter ps ~f:(fun p -> not p.finished) in
  if List.is_empty live then []
  else
    let r =
      Common.PhaseTime.with_phase "wait" (fun () ->
          Core_unix.select ~restart:true
            ~read:(List.map live ~f:(fun p -> p.rd))
            ~write:[] ~except:[]
            ~timeout:
              (match ms with
              | None -> `Never
              | Some ms -> `After (Time_ns.Span.of_int_ms (Int.max ms 0)))
            ())
    in
    List.filter live ~f:(fun p ->
        List.exists r.read ~f:(fun fd -> Core_unix.File_descr.equal fd p.rd))

let run ?growth ~ms (f : unit -> 'a) : 'a option =
  match run_forked ?growth ~ms f with
  | `Value v -> Some v
  | `Lost | `Not_forked -> None

(* [first_in_copy ~ms ~event ~ask ~here_for ~label ~lost] answers one solver
   question [ask], first in a forked copy killed after [ms] milliseconds.

   A WORKAROUND for Z3 5.1.0 (the newest z3 in opam-repository): in a context
   that has been in a scope (a push, a reset), Z3 can ignore its own
   [timeout] on a question that reads a sequence under a quantifier and grow
   without bound in this process; remove it, with the fields that select it
   ([pins.seq_lengths.fork_unreturning],
   [preprocessor.elimination.questions.fork.seq_unreturning]), when the
   reproducer row for
   [benchmarks/SMT/simple/z3_seq_pin_scoped_timeout_unsat.smt2] in
   [script/rerun_external_reproducers.sh] reports GONE for the z3 that opam
   installs.

   [ask ~timeout] is the question asked in process with that Z3 budget; the
   copy asks [ask ~timeout:copy_timeout] ([None]: no Z3 timer, the kill is the
   budget).  A caller passes its own budget as [copy_timeout] (and a kill
   [ms] beyond it) when the question must be the same computation as in
   process: Z3 chooses its strategy by whether a timeout is set, and an
   elimination question asked with no timeout ran to its kill in a copy where
   the same question with its 5 s budget was answered in milliseconds in
   process.  Z3's timer thread is not copied by [fork], so in the copy the
   timeout may not fire: the kill bounds it either way.  An answer the copy can send back ([here_for r] false: a
   verdict, a reason, no model, since a value of extensible variants does not
   survive marshalling) is returned as it is; an answer with [here_for r] (one
   carrying a model) is asked again here, [ask ~timeout:(Some ms)], from the
   state the copy was forked from, so a model is always an in-process one.  A
   copy that runs out, dies or raises gives [lost], which the caller chooses
   to be the answer it reads as a timeout; when no copy can be made (another
   domain runs, or the copy does not fit the memory budget, with the
   process's peak excess as the copy's growth) the question is asked here as
   without the copy.  Each outcome is counted as the phase event
   [<event>/<label r>], [<event>/lost] or [<event>/not-forked].
   Contract: every answer returned is one [ask] gave, in the copy or here,
   except [lost]; so a caller that reads [lost] as it reads a timeout decides
   nothing the in-process call would not have decided before the kill. *)
let first_in_copy ~copy_timeout ~ms ~event
    ~(ask : timeout:int option -> 'r) ~(here_for : 'r -> bool)
    ~(label : 'r -> string) ~(lost : 'r) : 'r =
  let note s = Common.PhaseTime.event_here (event ^ "/" ^ s) in
  match
    run_forked ~growth:(Common.ForkGuard.peak_excess_bytes ()) ~ms (fun () ->
        let r = ask ~timeout:copy_timeout in
        if here_for r then `Here (label r) else `Sent r)
  with
  | `Value (`Here l) ->
      note l;
      ask ~timeout:(Some (Option.value copy_timeout ~default:ms))
  | `Value (`Sent r) ->
      note (label r);
      r
  | `Lost ->
      note "lost";
      lost
  | `Not_forked ->
      note "not-forked";
      ask ~timeout:(Some (Option.value copy_timeout ~default:ms))

(* [kill_ms ~kill_ms ~timeout] is the wall-clock budget after which the
   validator kills a forked copy asking a counterexample query whose own budget
   is [timeout] (10 s when none is set).  With [kill_ms = None] it is that
   budget, as before.  With [kill_ms = Some k] it is the larger of the two, so
   the copy is never killed before the query's own budget and a query that
   overruns its budget but does return -- which an in-process call waits for --
   is given up to [k] ms.  The copy asks without a Z3 timer, so what it sends
   back within the kill budget is what an unbounded in-process call would
   answer. *)
let kill_ms ~kill_ms ~timeout =
  let budget = Option.value timeout ~default:10000 in
  match kill_ms with None -> budget | Some k -> Int.max budget k

(* [ladder_kill_ms ~floor ~margin ~timeout] is the wall-clock budget after
   which the zero-unknown ladder kills a forked copy asking a question whose
   own budget is [timeout] ms: with [margin = None] the larger of [floor] and
   [timeout], so that no copy is killed before [floor]; with [margin = Some m]
   the budget plus [max m 0], whatever [floor] is, so that a short budget --
   a first pass asked at a fraction of the full one -- bounds the copy as Z3's
   own timeout bounds a question asked in process, the margin covering what
   the copy does besides the solver call.  Never below [timeout] either way:
   a copy is not killed before the question's own budget runs out. *)
let ladder_kill_ms ~floor ~margin ~timeout =
  match margin with
  | None -> Int.max floor timeout
  | Some m -> timeout + Int.max m 0

(* [valid_within ~ms ask] asks a validity question [ask] (a function of no
   argument returning the answer of [Z3interface.check_valid]'s kind) in a
   forked copy killed after [ms] milliseconds, for a caller that reads only a
   proof: [`Valid] when the copy answered valid, [`Timeout] when it was killed,
   died or could not be forked, and [`Unknown reason] for every other answer, a
   refutation included (its model, a value of extensible variants, does not
   survive the trip back; see [run]).  Contract: the result is [`Valid] only if
   [ask ()] returned [`Valid] in the copy, so a caller that treats every other
   result as undecided loses only proofs [ask] would have given after [ms]. *)
(* The reason [valid_within] gives for a copy whose question was answered
   invalid: the copy's countermodel is not sent back, so the answer comes back
   undecided, and [is_invalid_reason] tells this undecided answer from the
   others (a caller may treat it as the in-process [`Invalid] it was). *)
let invalid_reason = "invalid in a forked copy (its model not sent back)"
let is_invalid_reason r = String.equal r invalid_reason

(* [fallback_unless_invalid ~skip ~fallback answer] is [fallback answer],
   except that with [skip] an answer a forked copy reported invalid is
   returned as it is, as [Z3interface.with_seq_axiom_fallback] returns an
   in-process [`Invalid]: a fallback that can only turn an undecided answer
   into a proof has nothing to prove on a question with a countermodel. *)
let fallback_unless_invalid ~skip ~fallback answer =
  match answer with
  | `Unknown r when skip && is_invalid_reason r -> answer
  | _ -> fallback answer

let valid_within ~ms ask =
  match
    run ~ms (fun () ->
        match ask () with
        | `Valid -> `V
        | `Invalid _ -> `K invalid_reason
        | `Timeout -> `T
        | `Unknown r -> `K r
        | `Sat _ | `Unsat -> `K "unexpected answer")
  with
  | Some `V -> `Valid
  | Some `T | None -> `Timeout
  | Some (`K r) -> `Unknown r

(* [race_all ?tree ~ms ~decisive fs] runs every [f] of [fs] in a forked copy
   of its own, all at once, and returns [`First (k, v)] for the first value [v]
   a copy sends back with [decisive v], [k] being its [f]'s position in [fs];
   when no copy sends a decisive value -- every one sent an undecisive value,
   died, raised, or did not finish within [ms] milliseconds -- it returns
   [`None_decisive got], where [got.(k)] is [Some v] for the undecisive value
   [v] the [k]-th copy sent back and [None] when it sent nothing (it died,
   raised, ran out, or was never forked).  Copies share the memory budget
   ([Common.ForkGuard.fits]): each is forked only if it fits beside the copies
   already forked; one that does not is asked after the race, in a copy of its
   own ([run_forked]) within what is left of [ms], once the racing copies are
   gone, and is not asked at all only when it does not fit then either
   (counted, [fits_or_count]).  So memory changes only when a question is
   asked, never which values it may return.  Contract: when [race_all] returns
   or raises, every copy it forked has been killed and reaped -- the losers at
   the moment a decisive value arrives -- so no copy outlives the call; and
   each copy also dies with this process whatever kills it
   ([Common.ForkGuard.fork]).  With [tree] (default [false]) a copy is killed
   with every process descending from it ([Common.ForkGuard.kill_tree]): an
   external solver a copy runs through a shell, or under GNU [timeout] in a
   process group of its own, would otherwise go on after its copy is gone.
   The values cross [Marshal] as in [run], with the same restriction (no
   extensible-variant value).  [on_start k pid] (default: nothing) is called
   in this process right after the [k]-th copy is forked as [pid], before the
   next copy is forked, so a later copy inherits what it records (a copy
   asked after the race, in [run_forked], is not reported).  [auxiliary]
   (default none) lists positions the race does not wait for: once every copy
   still running is at such a position, the race ends as if they had sent
   nothing (they are killed, and an auxiliary question that did not fit is
   not asked after the race).  So an auxiliary copy can only make a decisive
   value arrive sooner than the race of the other copies alone would have
   ended, never make the race last longer.  [on_only] (default none) is
   [(ks, f)]: [f ()] is called once, in this process, while the race goes on,
   as soon as every copy still running is at a position in [ks] and no
   question at a position outside [ks] waits to be asked after the race --
   that is, once every copy outside [ks] has ended without a decisive value
   (sent an undecisive one, sent nothing, or died).  It is not called when
   the race ends first (a decisive value, only auxiliary copies left, [ms]
   spent).  It changes nothing the race returns; an exception it raises,
   other than an asynchronous one, is dropped. *)
(* [chained] (default none) lists pairs [(j, k)]: the [j]-th copy is not
   forked with the others but when the [k]-th copy ends without a decisive
   value (an undecisive value, nothing, or its death), and never when the race
   ends while [k] still runs; when [k] was not forked at the start (it did not
   fit, or the fork failed) [j] is forked at the start instead.  A chained copy
   is auxiliary whether or not [auxiliary] lists it, and its trigger [k] is
   meant to be a copy the race waits for.  Once every copy still running is
   auxiliary, at a time [e] after the start, the race still waits for each
   chained copy forked at [s] until [s + e] (or its end, or [ms]): the run it
   would have had unchained, forked at the start and stopped at [e].
   Contract.  From the loop alone: a copy that is not chained is forked as
   without [chained] (memory permitting: a chained copy not forked at the
   start can leave room for one that would otherwise have been deferred);
   the race never stops waiting earlier than without [chained], so whenever
   the race without it returns a decisive value of a copy that is not
   chained, the race with it returns a decisive value too (that one, or a
   chained copy's that came first); a chained copy whose trigger runs to the
   race's end is never forked; and the race lasts longer than without
   [chained] by at most the time at which the last trigger ended.  Assumed,
   not proved: a copy's value and its time do not depend on when it is
   forked (it starts from this process's state, which the race does not
   change; a copy whose own timeouts fire, or whose host is loaded
   differently, can differ).  Under that assumption, whenever the race
   without [chained] returns the decisive value of a chained copy, the race
   with it returns a decisive value too, provided the copy's trigger ends
   and [ms] is not reached first: the copy is forked when its trigger ends,
   at most [e] after the start, and runs as long as it ran unchained. *)
(* [names] (default: none) names the copies of [race_all] by position: every
   line the [k]-th copy writes to standard error, a copy asked after the race
   included, reaches this process's behind ["[<name>] "] ([Named_stderr]); a
   copy past the end of [names] writes there directly. *)
(* diagnostic instrument, off unless the environment sets COAR_RACE_LOG:
   one line on standard error per race event (a copy forked, a copy's value
   back, the race's outcome), stamped with the wall clock and the pid *)
let race_log_on = lazy (Option.is_some (Sys.getenv "COAR_RACE_LOG"))

let race_log msg =
  if Lazy.force race_log_on then
    Stdlib.Printf.eprintf "[race-log] t=%.3f pid=%d %s\n%!"
      (Core_unix.gettimeofday ())
      (Pid.to_int (Core_unix.getpid ()))
      msg

let race_all ?(tree = false) ?(on_start = fun (_ : int) (_ : int) -> ())
    ?(names = [])
    ?(auxiliary = []) ?(chained = []) ?on_only ~ms ~decisive
    (fs : (unit -> 'a) list) :
    [ `First of int * 'a | `None_decisive of 'a option array ] =
  Stdlib.flush_all ();
  let on_only_called = ref false in
  let got = Array.create ~len:(List.length fs) None in
  let started_kids = ref [] in
  let name_of k = List.nth names k in
  (* the standard errors of the named copies forked so far *)
  let named_errs = ref [] in
  let quietly g = try g () with exn when not (Common.Timer.is_async exn) -> () in
  let kill_all () =
    (* under COAR_COPY_REPORT the copies still running are first given their
       grace to report, all at once; nothing otherwise *)
    Common.ForkGuard.term_first
      (List.filter_map !started_kids ~f:(fun (_, pid, _, reaped) ->
           if !reaped then None else Some (Pid.to_int pid)));
    List.iter !started_kids ~f:(fun (_, pid, rd, reaped) ->
        quietly (fun () -> Core_unix.close rd);
        if not !reaped then (
          quietly (fun () ->
              if tree then Common.ForkGuard.kill_tree (Pid.to_int pid)
              else Signal_unix.send_i Signal.kill (`Pid pid));
          quietly (fun () ->
              ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t));
          reaped := true);
        Common.ForkGuard.unregister (Pid.to_int pid));
    (* after the copies are gone, what they wrote and was not read yet *)
    List.iter !named_errs ~f:Named_stderr.finish
  in
  let started_at = Common.Clock.now_float () in
  (* the questions that did not fit beside the copies already racing *)
  let deferred = ref [] in
  let trigger_of j = List.Assoc.find chained ~equal:Int.equal j in
  let is_chained j = Option.is_some (trigger_of j) in
  let is_aux k = List.mem auxiliary k ~equal:Int.equal || is_chained k in
  (* the chained copies asked already (forked, or deferred for want of
     memory), and when each chained copy was forked *)
  let chained_asked = Hash_set.create (module Int) in
  let forked_at = Hashtbl.create (module Int) in
  (* [fork_copy k f]: forks the [k]-th copy and returns it, or defers it when
     it does not fit beside the copies already forked; [None] when it was not
     forked *)
  let fork_copy k f =
    if not (Common.ForkGuard.fits ()) then (
      deferred := (k, f) :: !deferred;
      None)
    else
    match Core_unix.pipe () with
    | exception exn when not (Common.Timer.is_async exn) -> None
    | rd, wr -> (
        let named = Named_stderr.create (name_of k) in
        let bytes = Common.ForkGuard.copy_need () in
        match
          Common.PhaseTime.around_fork
            (Common.ForkGuard.fork_reserving ~bytes)
        with
        | exception exn when not (Common.Timer.is_async exn) ->
            Core_unix.close rd;
            Core_unix.close wr;
            Option.iter named ~f:(fun t ->
                Named_stderr.parent_side t;
                Named_stderr.finish t);
            None
        | `In_the_child ->
            Option.iter named ~f:(fun t ->
                Named_stderr.quietly (fun () -> Named_stderr.attach t));
            let started = Common.PhaseTime.now () in
            Core_unix.close rd;
            (try
               let payload =
                 Stdlib.Marshal.to_string (f ()) [ Stdlib.Marshal.Closures ]
               in
               let oc = Core_unix.out_channel_of_descr wr in
               Stdlib.output_string oc payload;
               Stdlib.flush oc
             with exn when not (Common.Timer.is_async exn) -> ());
            Common.PhaseTime.child_line ~started;
            Common.ProcessExit.immediately 0
        | `In_the_parent pid ->
            Common.ForkGuard.register (Pid.to_int pid);
            Core_unix.close wr;
            Option.iter named ~f:(fun t ->
                Named_stderr.parent_side t;
                named_errs := t :: !named_errs);
            on_start k (Pid.to_int pid);
            race_log
              (sprintf "fork k=%d child=%d of %d" k (Pid.to_int pid)
                 (List.length fs));
            Hashtbl.set forked_at ~key:k ~data:(Common.Clock.now_float ());
            let kid = (k, pid, rd, ref false) in
            started_kids := kid :: !started_kids;
            Some kid)
  in
  (* [ask_chained_after k]: the chained copies whose trigger is [k], forked
     now ([k] has ended without a decisive value); those forked *)
  let ask_chained_after k =
    List.filter_map chained ~f:(fun (j, k') ->
        if k' <> k || Hash_set.mem chained_asked j then None
        else (
          Hash_set.add chained_asked j;
          race_log (sprintf "chained k=%d asked: k=%d ended undecided" j k);
          fork_copy j (List.nth_exn fs j)))
  in
  let raced =
  Exn.protect ~finally:kill_all ~f:(fun () ->
      List.iteri fs ~f:(fun k f ->
          if not (is_chained k) then ignore (fork_copy k f : _ option));
      (* a chained copy whose trigger was not forked is forked now, as it
         would be without the chaining: its trigger cannot end *)
      List.iter chained ~f:(fun (j, k) ->
          if
            (not (Hash_set.mem chained_asked j))
            && not
                 (List.exists !started_kids ~f:(fun (k', _, _, _) -> k' = k))
          then (
            Hash_set.add chained_asked j;
            ignore (fork_copy j (List.nth_exn fs j) : _ option)));
      let deadline =
        Time_float.add (Common.Clock.now_float ()) (Time_float.Span.of_ms (Float.of_int ms))
      in
      let bufs = Hashtbl.Poly.create () in
      let chunk = Bytes.create 65536 in
      (* the copies still running, by their read end *)
      (* when the copies the race waits for had all ended *)
      let others_ended_at = ref None in
      let rec loop open_ =
        let now = Common.Clock.now_float () in
        let left = Time_float.diff deadline now in
        let all_aux = List.for_all open_ ~f:(fun (k, _, _, _) -> is_aux k) in
        if all_aux && Option.is_none !others_ended_at then
          others_ended_at := Some now;
        (* how much longer the chained copies still running are waited for:
           each is given as long a run, counted from its own fork, as the
           copies forked at the start had before the race stopped waiting
           for them, which is the run it would have had unchained *)
        let window =
          match !others_ended_at with
          | None -> Time_float.Span.zero
          | Some t_end ->
              let e = Time_float.diff t_end started_at in
              List.fold open_ ~init:Time_float.Span.zero
                ~f:(fun acc (k, _, _, _) ->
                  match Hashtbl.find forked_at k with
                  | Some at when is_chained k ->
                      Time_float.Span.max acc
                        (Time_float.diff (Time_float.add at e) now)
                  | Some _ | None -> acc)
        in
        if
          (all_aux && Time_float.Span.(window <= zero))
          || Time_float.Span.(left <= zero)
        then (
          if not (List.is_empty open_) then
            race_log "auxiliary copies only: race ended";
          None)
        else (
          (match on_only with
          | Some (ks, f) when not !on_only_called ->
              let in_ks k = List.mem ks k ~equal:Int.equal in
              if
                List.for_all open_ ~f:(fun (k, _, _, _) -> in_ks k)
                && List.for_all !deferred ~f:(fun (k, _) -> in_ks k)
                && List.for_all chained ~f:(fun (j, _) ->
                       Hash_set.mem chained_asked j || in_ks j)
              then (
                on_only_called := true;
                race_log "only the listed copies run: on_only called";
                quietly f)
          | Some _ | None -> ());
          let ready =
            Core_unix.select ~restart:true
              ~read:
                (List.map open_ ~f:(fun (_, _, rd, _) -> rd)
                @ List.filter_map !named_errs ~f:Named_stderr.live)
              ~write:[] ~except:[]
              ~timeout:
                (`After
                  (Time_ns.Span.of_sec
                     (Time_float.Span.to_sec
                        (if all_aux then Time_float.Span.min left window
                         else left))))
              ()
          in
          let rec take open_ = function
            | [] -> loop open_
            | rd :: rest
              when List.exists !named_errs ~f:(fun t ->
                       Core_unix.File_descr.equal t.Named_stderr.rd rd) ->
                List.iter !named_errs ~f:(fun t ->
                    if Core_unix.File_descr.equal t.Named_stderr.rd rd then
                      Named_stderr.read_some t);
                take open_ rest
            | rd :: rest -> (
                let ((k, pid, _, reaped) as kid) =
                  List.find_exn open_ ~f:(fun (_, _, r, _) ->
                      Core_unix.File_descr.equal r rd)
                in
                let buf =
                  Hashtbl.find_or_add bufs pid ~default:(fun () -> Buffer.create 4096)
                in
                let n = Core_unix.read rd ~buf:chunk ~pos:0 ~len:65536 in
                if n > 0 then (
                  Buffer.add_subbytes buf chunk ~pos:0 ~len:n;
                  take open_ rest)
                else (
                  ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t);
                  reaped := true;
                  let open_ =
                    List.filter open_ ~f:(fun x -> not (phys_equal x kid))
                  in
                  if Buffer.length buf = 0 then (
                    race_log (sprintf "back k=%d child=%d nothing" k (Pid.to_int pid));
                    take (open_ @ ask_chained_after k) rest)
                  else
                    let v = Stdlib.Marshal.from_string (Buffer.contents buf) 0 in
                    race_log
                      (sprintf "back k=%d child=%d %s" k (Pid.to_int pid)
                         (if decisive v then "decisive" else "undecisive"));
                    if decisive v then Some (k, v)
                    else (
                      got.(k) <- Some v;
                      take (open_ @ ask_chained_after k) rest)))
          in
          take open_ ready.read)
      in
      Common.PhaseTime.with_phase "race-wait" (fun () -> loop !started_kids))
  in
  match raced with
  | Some (k, v) -> `First (k, v)
  | None -> (
      (* one at a time, in their order, each within what is left of [ms] *)
      let first =
        List.fold (List.rev !deferred) ~init:None ~f:(fun acc (k, f) ->
            match acc with
            | Some _ -> acc
            | None when List.mem auxiliary k ~equal:Int.equal -> None
            | None -> (
                let left =
                  ms
                  - Float.iround_down_exn
                      (Time_float.Span.to_ms
                         (Time_float.diff (Common.Clock.now_float ()) started_at))
                in
                if left <= 0 then None
                else
                  match run_forked ?name:(name_of k) ~ms:left f with
                  | `Value v when decisive v -> Some (k, v)
                  | `Value v ->
                      got.(k) <- Some v;
                      None
                  | `Lost | `Not_forked -> None))
      in
      match first with
      | Some (k, v) -> `First (k, v)
      | None -> `None_decisive got)

(* [race ~ms ~decisive fs]: [Some v] for the first decisive value [v] of
   [race_all ~ms ~decisive fs], [None] when there is none; the same copies,
   kills and memory budget *)
let race ~ms ~decisive (fs : (unit -> 'a) list) : 'a option =
  match race_all ~ms ~decisive fs with
  | `First (_, v) -> Some v
  | `None_decisive _ -> None
