(* A raced copy whose computation raises is not read as one that found nothing.
 *
 * [ParallelRace.start] runs [f] in a forked copy.  A copy whose [f] returns
 * [None] says 'N'; one whose [f] raises an exception that is not
 * [Common.Timer.is_async] says 'R' with the exception's text, and one whose [f]
 * raises an async exception (a timeout) says 'T' with its text.  The process
 * reads all three as "no answer", but records the last two on the race
 * ([copy_failure]) and reports them in the phase account as
 * [race-copy-raised/<site>] / [race-copy-timeout/<site>], plus
 * [race-uncovered/<site>] when the race was started with [skips].  Under
 * COAR_RACE_STRICT ([ParallelRace.strict]) [finish] raises [Copy_raised] for a
 * raised copy, never for a timed-out one or one that found nothing.  Held here:
 *
 *   none:      [f] returns [None]: the race ends [Copy_done], no failure, no
 *              event;
 *   raised:    [f] raises [Invalid_argument "List.init -1"] (the crash that hid
 *              for days): [Copy_done], [Raised] with that text, one
 *              [race-copy-raised/<site>] row, no [race-uncovered] row;
 *   skips:     the same with [~skips:true]: also one [race-uncovered/<site>];
 *   timeout:   [f] raises [Common.Timer.Timeout]: [Timed_out], one
 *              [race-copy-timeout/<site>] row, no raised row;
 *   text:      a multi-line message of 2,000 bytes arrives on one line, cut
 *              to 300 bytes;
 *   decide:    [decide_in_copy] whose [f] raises: [`Undecided `Answered] (read
 *              as undecided, never as decided), and the raised row;
 *   strict:    with [strict] on, [finish] raises [Copy_raised (site, text)]
 *              for a raised copy, also when called before the watcher thread
 *              has read the pipe; it returns normally for a copy that found
 *              nothing and for a timed-out one;
 *   no child:  every copy is reaped.
 *
 * Mutation check: making the copy say 'N' for a raised [f] (the old
 * [with _ -> None] reading) fails raised, skips, decide and strict (FAIL);
 * reading 'R' in the process as 'N' fails the same checks.
 *
 *   dune build test/race_copy_raised.exe && ./_build/default/test/race_copy_raised.exe *)

open Core
module R = PCSatCommon.ParallelRace

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let delay = Caml_threads.Thread.delay

(* the count of the phase account's row [name], 0 when absent *)
let rows name =
  Stdlib.Mutex.protect Common.PhaseTime.mutex (fun () ->
      match Stdlib.Hashtbl.find_opt Common.PhaseTime.table name with
      | Some a -> a.Common.PhaseTime.count
      | None -> 0)

(* the children of this process that still exist, zombies included *)
let children () =
  let dir = sprintf "/proc/%d/task" (Pid.to_int (Core_unix.getpid ())) in
  Sys_unix.ls_dir dir
  |> List.concat_map ~f:(fun tid ->
      try
        In_channel.read_all (sprintf "%s/%s/children" dir tid)
        |> String.split ~on:' '
        |> List.filter ~f:(Fn.non String.is_empty)
      with _ -> [])

let state_name t =
  match Atomic.get t.R.state with
  | R.Racing -> "Racing"
  | R.Process_won -> "Process_won"
  | R.Copy_won -> "Copy_won"
  | R.Copy_done -> "Copy_done"

(* start a race of [f] at [site], wait until the copy has said what it found
   (at most 10 s), and return the race before [finish] *)
let race ?(skips = false) ~site f =
  match R.start ~site ~skips f with
  | `Racing t ->
      R.wait_settled t ~ms:10_000;
      Some t
  | `Won (_ : int) -> Core_unix.exit_immediately 2 (* a copy never answers here *)
  | `Not_started -> None

let failure_text t =
  match R.copy_failure t with
  | Some (R.Raised s) -> Some ("raised", s)
  | Some (R.Timed_out s) -> Some ("timeout", s)
  | None -> None

let () =
  Common.PhaseTime.on := true;
  (* none *)
  (match race ~site:"t-none" (fun () -> None) with
  | None -> check "none: the copy is forked" false
  | Some t ->
      check "none: the race ends Copy_done" (String.equal (state_name t) "Copy_done");
      check "none: no failure recorded" (Option.is_none (R.copy_failure t));
      check "none: no raised or timeout row"
        (rows "race-copy-raised/t-none" = 0 && rows "race-copy-timeout/t-none" = 0);
      R.finish t);
  (* raised *)
  (match race ~site:"t-raise" (fun () -> invalid_arg "List.init -1") with
  | None -> check "raised: the copy is forked" false
  | Some t ->
      check "raised: the race ends Copy_done (no answer read)"
        (String.equal (state_name t) "Copy_done");
      check "raised: the failure is Raised with the exception's text"
        (match failure_text t with
        | Some ("raised", s) -> String.is_substring s ~substring:"List.init -1"
        | _ -> false);
      check "raised: one race-copy-raised row" (rows "race-copy-raised/t-raise" = 1);
      check "raised: no race-uncovered row without skips"
        (rows "race-uncovered/t-raise" = 0);
      R.finish t);
  (* skips *)
  (match
     race ~skips:true ~site:"t-skip" (fun () -> failwith "a crash in a skipped pass")
   with
  | None -> check "skips: the copy is forked" false
  | Some t ->
      check "skips: one race-copy-raised row" (rows "race-copy-raised/t-skip" = 1);
      check "skips: one race-uncovered row" (rows "race-uncovered/t-skip" = 1);
      R.finish t);
  (* timeout *)
  (match race ~site:"t-timeout" (fun () -> raise Common.Timer.Timeout) with
  | None -> check "timeout: the copy is forked" false
  | Some t ->
      check "timeout: the failure is Timed_out"
        (match failure_text t with Some ("timeout", _) -> true | _ -> false);
      check "timeout: one race-copy-timeout row, no raised row"
        (rows "race-copy-timeout/t-timeout" = 1
        && rows "race-copy-raised/t-timeout" = 0);
      R.finish t);
  (* text *)
  (let long =
     String.concat ~sep:"\n" (List.init 40 ~f:(fun i -> sprintf "line %02d %s" i (String.make 40 'x')))
   in
   match race ~site:"t-text" (fun () -> failwith long) with
   | None -> check "text: the copy is forked" false
   | Some t ->
       check "text: one line of at most 300 bytes, from the start of the message"
         (match failure_text t with
         | Some ("raised", s) ->
             (not (String.contains s '\n'))
             && String.length s <= 300
             && String.length s >= 250
             && String.is_substring s ~substring:"line 00"
         | _ -> false);
       R.finish t);
  (* decide *)
  (match
     R.decide_in_copy ~site:"t-decide" ~ms:10_000 ~decisive:(fun _ -> true)
       (fun () -> if true then failwith "decide raised" else 1)
   with
  | `Undecided `Answered ->
      check "decide: a raised copy reads as undecided (answered)" true
  | `Undecided `Killed -> check "decide: a raised copy reads as undecided (answered), not killed" false
  | `Decided _ -> Core_unix.exit_immediately 2
  | `Not_started -> check "decide: the copy is forked" false);
  check "decide: one race-copy-raised row" (rows "race-copy-raised/t-decide" = 1);
  (* strict *)
  R.strict := true;
  (match race ~site:"t-strict" (fun () -> invalid_arg "strict crash") with
  | None -> check "strict: the copy is forked" false
  | Some t ->
      check "strict: finish raises Copy_raised with the site and the text"
        (match R.finish t with
        | () -> false
        | exception R.Copy_raised (site, s) ->
            String.equal site "t-strict" && String.is_substring s ~substring:"strict crash"));
  (match R.start ~site:"t-strict-early" (fun () -> invalid_arg "early crash") with
  | `Racing t ->
      (* the copy has written by now, the watcher may not have read it yet *)
      delay 0.3;
      check "strict: finish takes a crash written before it, unread or not"
        (match R.finish t with
        | () -> false
        | exception R.Copy_raised (_, s) -> String.is_substring s ~substring:"early crash")
  | `Won (_ : int) -> Core_unix.exit_immediately 2
  | `Not_started -> check "strict: the copy is forked" false);
  (match race ~site:"t-strict-none" (fun () -> None) with
  | None -> check "strict: the copy is forked" false
  | Some t ->
      check "strict: finish returns for a copy that found nothing"
        (match R.finish t with () -> true | exception R.Copy_raised _ -> false));
  (match race ~site:"t-strict-timeout" (fun () -> raise Common.Timer.Timeout) with
  | None -> check "strict: the copy is forked" false
  | Some t ->
      check "strict: finish returns for a timed-out copy (a timeout is not a crash)"
        (match R.finish t with () -> true | exception R.Copy_raised _ -> false));
  R.strict := false;
  (* no child *)
  let rec settle n =
    if List.is_empty (children ()) || n = 0 then ()
    else (
      delay 0.1;
      settle (n - 1))
  in
  settle 30;
  check "no child: every copy is reaped" (List.is_empty (children ()));
  printf "race_copy_raised: %d ok, %d failed\nDONE\n%!" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
