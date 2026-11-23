(* Dropping a raced copy that solves the process's own problem
 * ([races.duplicates] of the PCSat configuration;
 * [ParallelRace.Duplicate]).  What is held:
 *
 *   off:   with the switch off, a copy and the process that report equal
 *          digests both go on: nothing is dropped and the copy runs to its
 *          end (it leaves a marker after its checkpoint);
 *   copy first: with the switch on, a copy that reaches its checkpoint first
 *          goes on, and the process, reaching an equal digest later, kills
 *          and reaps it before it can answer (its answer would have come
 *          later), leaving no child and no file;
 *   process first: a copy that reaches an equal digest after the process
 *          leaves silently, as a probe that found nothing does (no marker
 *          after its checkpoint), and the process reaps it;
 *   different digests: neither side stops the other; the copy runs to its
 *          end (here, an end with no answer);
 *   covers: a copy whose digest has the process's constraint lines and more
 *          (same first, environment, line) is dropped; one with fewer is not;
 *   reads: a race whose copy answers only [unsat] ([~reads:`Unsat]) drops
 *          a copy with fewer constraints than the process and keeps one
 *          with more; [~reads:`None] keeps a copy with an equal digest,
 *          whichever side compares first;
 *   own sides only: a process forked from the copy, or from the process,
 *          compares nothing for the race (it inherits the race's state but
 *          is neither side of it);
 *   handed the run: a copy that has been given the run compares nothing
 *          afterwards, so a later checkpoint with the process's digest does
 *          not end the run without an answer (checked in a forked
 *          sub-process, whose exit status is the winning copy's);
 *   once: the process compares each race once, at its first checkpoint
 *          after the race started -- a second checkpoint with an equal
 *          digest does not drop a copy the first did not;
 *   announced: a copy that has written its answer to its pipe, read by the
 *          watcher or not, is never killed by the duplicate check or by a
 *          process without a verdict ending the race: its answer is taken
 *          (checked in forked sub-processes, whose exit status is the
 *          copy's);
 *   no file left: every race leaves no comparison file behind -- one
 *          finished after its copy was killed outright, one handed over to
 *          its copy, one whose process exits without finishing it; a
 *          process killed outright leaves its files, and
 *          [Duplicate.sweep_dead] removes them once its pid is gone while
 *          keeping a live pid's files and names outside the scheme;
 *   digest: [RaceDigest.normalise_names] identifies two printings that
 *          differ only in fresh names (and the order those names first occur
 *          in each), and keeps apart printings that differ in a name without
 *          a digit or in structure.
 *
 * No copy here answers, so no hand-over exits the process, except in the
 * forked sub-processes of the "handed the run" and "announced" cases.
 *
 * Build and run from the repository root with
 *   dune build test/race_duplicates.exe && ./_build/default/test/race_duplicates.exe *)

open Core
module R = PCSatCommon.ParallelRace
module Dup = R.Duplicate

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let children () =
  let dir = sprintf "/proc/%d/task" (Pid.to_int (Core_unix.getpid ())) in
  Sys_unix.ls_dir dir
  |> List.concat_map ~f:(fun tid ->
      try
        In_channel.read_all (sprintf "%s/%s/children" dir tid)
        |> String.split ~on:' '
        |> List.filter ~f:(Fn.non String.is_empty)
      with _ -> [])

let delay = Caml_threads.Thread.delay

let no_children () =
  let rec go n =
    if List.is_empty (children ()) then true
    else if n = 0 then false
    else (
      delay 0.1;
      go (n - 1))
  in
  go 50

let marker name =
  Filename.concat Filename.temp_dir_name
    (sprintf "race_dup_test_%d_%s" (Pid.to_int (Core_unix.getpid ())) name)

let exists f = Sys_unix.file_exists_exn f

(* a copy that waits [before] seconds, reports [digest], writes [mark] if it
   is still alive, waits [after] seconds and ends with no answer *)
let copy ~before ~digest ~mark ~after () =
  delay before;
  Dup.checkpoint (lazy digest);
  Out_channel.write_all mark ~data:"x";
  delay after;
  None

(* The comparison files of this process: those named with its pid, minus any
   that already existed when the test started.  A killed solver leaves its
   files behind, and on a shared host the temporary directory held thousands
   of them, so a pid reused by this test made every "no file left" check fail
   before any race had run. *)
let race_prefix () = sprintf "coar_race_%d_" (Pid.to_int (Core_unix.getpid ()))

let preexisting =
  lazy
    (Sys_unix.ls_dir Filename.temp_dir_name
    |> List.filter ~f:(String.is_prefix ~prefix:(race_prefix ()))
    |> String.Set.of_list)

let race_files () =
  let pre = Lazy.force preexisting in
  Sys_unix.ls_dir Filename.temp_dir_name
  |> List.filter ~f:(fun f ->
      String.is_prefix f ~prefix:(race_prefix ()) && not (Set.mem pre f))

(* the comparison files named with [pid], a sub-process of this test *)
let files_of pid =
  let prefix = sprintf "coar_race_%d_" (Pid.to_int pid) in
  Sys_unix.ls_dir Filename.temp_dir_name
  |> List.filter ~f:(String.is_prefix ~prefix)

(* those of [files_of pid] not in [pre], taken right after the fork and
   before the sub-process could write: a reused pid's old files are not
   this run's *)
let new_files_of pid ~pre =
  List.filter (files_of pid) ~f:(fun f ->
      not (List.mem pre f ~equal:String.equal))

let rec wait_files_gone pid ~pre = function
  | 0 -> new_files_of pid ~pre
  | attempts -> (
      match new_files_of pid ~pre with
      | [] -> []
      | _ ->
          delay 0.05;
          wait_files_gone pid ~pre (attempts - 1))

let unlink_all fs =
  List.iter fs ~f:(fun f ->
      try Core_unix.unlink (Filename.concat Filename.temp_dir_name f)
      with _ -> ())

(* one scenario: start a race whose copy is [copy ...], then on the process's
   side wait [p_before] seconds and report [p_digest]; give the copy
   [settle] seconds; return (dropped count, marker written, child alive) and
   finish the race *)
let scenario ?reads ~name ~c_before ~c_digest ~c_after ~p_before ~p_digest
    ~settle () =
  let mark = marker name in
  (try Core_unix.unlink mark with _ -> ());
  let before = Atomic.get Dup.dropped in
  match
    R.start ?reads
      (copy ~before:c_before ~digest:c_digest ~mark ~after:c_after)
  with
  | `Racing t ->
      delay p_before;
      (* the process's own outermost solve, as [Preprocessor.solve] calls it *)
      Dup.checkpoint (lazy p_digest);
      delay settle;
      let dropped = Atomic.get Dup.dropped - before in
      let marked = exists mark in
      let alive = not (List.is_empty (children ())) in
      R.finish t;
      (try Core_unix.unlink mark with _ -> ());
      Some (dropped, marked, alive)
  | `Won _ -> failwith "a copy answered"
  | `Not_started -> None

let () =
  ignore (Lazy.force preexisting : String.Set.t);
  R.two_claims := false;
  Dup.drop_duplicates := false;
  Dup.early := false;
  let keep : R.policy =
    { drop_duplicates = false; early_duplicates = false; two_claims = false }
  in
  let early : R.policy =
    { drop_duplicates = true; early_duplicates = true; two_claims = true }
  in
  (try
     R.with_policy early (fun () ->
         check "policy: duplicate dropping enabled" (Dup.dropping ());
         check "policy: early duplicate check enabled" (Dup.early_on ());
         check "policy: two claims enabled" (R.two_claims_on ());
         R.with_policy keep (fun () ->
             check "policy: nested duplicate override" (not (Dup.dropping ()));
             check "policy: nested early override" (not (Dup.early_on ()));
             check "policy: nested two-claims override"
               (not (R.two_claims_on ())));
         check "policy: nested scope restored" (Dup.early_on ());
         raise Exit)
   with Exit -> ());
  check "policy: legacy duplicate fallback restored" (not (Dup.dropping ()));
  check "policy: legacy early fallback restored" (not (Dup.early_on ()));
  check "policy: legacy two-claims fallback restored" (not (R.two_claims_on ()));
  (* off *)
  (match
     scenario ~name:"off" ~c_before:0.0 ~c_digest:"A" ~c_after:0.0
       ~p_before:0.3 ~p_digest:"A" ~settle:0.5 ()
   with
  | Some (dropped, marked, _) ->
      check "off: nothing dropped" (dropped = 0);
      check "off: the copy ran past its checkpoint" marked
  | None -> check "off: a race started" false);
  check "off: no child left" (no_children ());
  check "off: no comparison file written" (List.is_empty (race_files ()));
  Dup.drop_duplicates := true;
  (* copy first: the copy reports at once and then works 5 s; the process
     reports an equal digest 0.5 s later and must kill it *)
  (match
     scenario ~name:"copyfirst" ~c_before:0.0 ~c_digest:"A" ~c_after:5.0
       ~p_before:0.5 ~p_digest:"A" ~settle:0.2 ()
   with
  | Some (dropped, marked, alive) ->
      check "copy first: dropped by the process" (dropped = 1);
      check "copy first: the copy had gone on past its checkpoint" marked;
      check "copy first: the copy is gone at once" (not alive)
  | None -> check "copy first: a race started" false);
  check "copy first: no child left" (no_children ());
  check "copy first: no comparison file left" (List.is_empty (race_files ()));
  (* process first: the process reports at once, the copy 0.3 s later *)
  (match
     scenario ~name:"processfirst" ~c_before:0.3 ~c_digest:"B" ~c_after:5.0
       ~p_before:0.0 ~p_digest:"B" ~settle:1.0 ()
   with
  | Some (_, marked, alive) ->
      check "process first: the copy left at its checkpoint" (not marked);
      check "process first: the copy is gone" (not alive)
  | None -> check "process first: a race started" false);
  check "process first: no child left" (no_children ());
  check "process first: no comparison file left"
    (List.is_empty (race_files ()));
  (* different digests, both orders *)
  (match
     scenario ~name:"diff1" ~c_before:0.0 ~c_digest:"C" ~c_after:0.0
       ~p_before:0.3 ~p_digest:"D" ~settle:0.5 ()
   with
  | Some (dropped, marked, _) ->
      check "different (copy first): nothing dropped" (dropped = 0);
      check "different (copy first): the copy went on" marked
  | None -> check "different: a race started" false);
  (match
     scenario ~name:"diff2" ~c_before:0.3 ~c_digest:"E" ~c_after:0.0
       ~p_before:0.0 ~p_digest:"F" ~settle:0.8 ()
   with
  | Some (dropped, marked, _) ->
      check "different (process first): nothing dropped" (dropped = 0);
      check "different (process first): the copy went on" marked
  | None -> check "different: a race started" false);
  check "different: no child left" (no_children ());
  (* once: the process compares a race at its first checkpoint only *)
  let mark = marker "once" in
  (match R.start (copy ~before:0.0 ~digest:"G" ~mark ~after:3.0) with
  | `Racing t ->
      delay 0.3;
      let before = Atomic.get Dup.dropped in
      Dup.checkpoint (lazy "H");
      Dup.checkpoint (lazy "G");
      delay 0.3;
      check "once: a second, equal checkpoint drops nothing"
        (Atomic.get Dup.dropped = before
        && not (List.is_empty (children ())));
      R.finish t;
      (try Core_unix.unlink mark with _ -> ())
  | _ -> check "once: a race started" false);
  check "once: no child left" (no_children ());
  check "once: no comparison file left" (List.is_empty (race_files ()));
  (* named checkpoints ([checkpoint ~at], the preprocessor's early one): a
     duplicate at the early checkpoint is dropped there, before the final one;
     a copy that differs there is compared again, and dropped, at the final
     checkpoint, which each side reaches as without the early one *)
  let two_checkpoints ~name ~early_c ~early_p ~final_c ~final_p =
    let mark = marker name in
    (try Core_unix.unlink mark with _ -> ());
    let before = Atomic.get Dup.dropped in
    let copy () =
      Dup.checkpoint ~at:"e" (lazy early_c);
      Out_channel.write_all mark ~data:"x";
      delay 0.3;
      Dup.checkpoint (lazy final_c);
      delay 3.0;
      None
    in
    match R.start copy with
    | `Racing t ->
        delay 0.15;
        Dup.checkpoint ~at:"e" (lazy early_p);
        delay 0.5;
        Dup.checkpoint (lazy final_p);
        delay 0.3;
        let dropped = Atomic.get Dup.dropped - before in
        let marked = exists mark in
        let alive = not (List.is_empty (children ())) in
        R.finish t;
        (try Core_unix.unlink mark with _ -> ());
        Some (dropped, marked, alive)
    | _ -> None
  in
  (match
     two_checkpoints ~name:"early" ~early_c:"E\nf1" ~early_p:"E\nf1"
       ~final_c:"E\nf9" ~final_p:"E\nf8"
   with
  | Some (dropped, marked, alive) ->
      check "early checkpoint: a duplicate there is dropped there"
        (dropped = 1 && marked && not alive)
  | None -> check "early checkpoint: a race started" false);
  (match
     two_checkpoints ~name:"late" ~early_c:"E\nf1" ~early_p:"E\nf2"
       ~final_c:"E\nf3" ~final_p:"E\nf3"
   with
  | Some (dropped, marked, alive) ->
      check "early checkpoint: a copy differing there is still compared at the end"
        (dropped = 1 && marked && not alive)
  | None -> check "early checkpoint: a race started" false);
  (match
     two_checkpoints ~name:"neither" ~early_c:"E\nf1" ~early_p:"E\nf2"
       ~final_c:"E\nf3" ~final_p:"E\nf4"
   with
  | Some (dropped, _, alive) ->
      check "early checkpoint: a copy differing at both is kept" (dropped = 0 && alive)
  | None -> check "early checkpoint: a race started" false);
  check "early checkpoint: no child left" (no_children ());
  check "early checkpoint: no comparison file left" (List.is_empty (race_files ()));
  (* a copy with the process's constraints and more is dropped; one with
     fewer is not *)
  check "covers: more constraints over the same environments"
    (Dup.covers ~copy:"E\nf1\nf2" ~process:"E\nf1");
  check "covers: not fewer constraints"
    (not (Dup.covers ~copy:"E\nf1" ~process:"E\nf1\nf2"));
  check "covers: not other environments"
    (not (Dup.covers ~copy:"E2\nf1\nf2" ~process:"E\nf1"));
  (match
     scenario ~name:"superset" ~c_before:0.0 ~c_digest:"E\nf1\nf2" ~c_after:5.0
       ~p_before:0.4 ~p_digest:"E\nf2" ~settle:0.2 ()
   with
  | Some (dropped, _, alive) ->
      check "a copy with more constraints: dropped" (dropped = 1 && not alive)
  | None -> check "superset: a race started" false);
  (match
     scenario ~name:"subset" ~c_before:0.0 ~c_digest:"E\nf2" ~c_after:0.0
       ~p_before:0.3 ~p_digest:"E\nf1\nf2" ~settle:0.5 ()
   with
  | Some (dropped, marked, _) ->
      check "a copy with fewer constraints: kept" (dropped = 0 && marked)
  | None -> check "subset: a race started" false);
  check "superset/subset: no child left" (no_children ());
  (* reads: an [unsat]-only copy is dropped in the reverse direction *)
  (match
     scenario ~reads:`Unsat ~name:"unsat_subset" ~c_before:0.0
       ~c_digest:"E\nf2" ~c_after:5.0 ~p_before:0.4 ~p_digest:"E\nf1\nf2"
       ~settle:0.2 ()
   with
  | Some (dropped, _, alive) ->
      check "reads unsat: a copy with fewer constraints: dropped"
        (dropped = 1 && not alive)
  | None -> check "reads unsat: a race started" false);
  (match
     scenario ~reads:`Unsat ~name:"unsat_superset" ~c_before:0.0
       ~c_digest:"E\nf1\nf2" ~c_after:0.0 ~p_before:0.3 ~p_digest:"E\nf2"
       ~settle:0.5 ()
   with
  | Some (dropped, marked, _) ->
      check "reads unsat: a copy with more constraints: kept"
        (dropped = 0 && marked)
  | None -> check "reads unsat: a race started" false);
  (match
     scenario ~reads:`Both ~name:"both_superset" ~c_before:0.0
       ~c_digest:"E\nf1\nf2" ~c_after:0.0 ~p_before:0.3 ~p_digest:"E\nf2"
       ~settle:0.5 ()
   with
  | Some (dropped, marked, _) ->
      check "reads both: a copy with more constraints: kept"
        (dropped = 0 && marked)
  | None -> check "reads both: a race started" false);
  (match
     scenario ~reads:`Both ~name:"both_equal" ~c_before:0.0 ~c_digest:"E\nf1"
       ~c_after:5.0 ~p_before:0.4 ~p_digest:"E\nf1" ~settle:0.2 ()
   with
  | Some (dropped, _, alive) ->
      check "reads both: an equal copy: dropped" (dropped = 1 && not alive)
  | None -> check "reads both: a race started" false);
  (match
     scenario ~reads:`None ~name:"none_copyfirst" ~c_before:0.0 ~c_digest:"A"
       ~c_after:0.0 ~p_before:0.3 ~p_digest:"A" ~settle:0.5 ()
   with
  | Some (dropped, marked, _) ->
      check "reads none (copy first): an equal copy kept"
        (dropped = 0 && marked)
  | None -> check "reads none: a race started" false);
  (match
     scenario ~reads:`None ~name:"none_processfirst" ~c_before:0.3
       ~c_digest:"A" ~c_after:0.0 ~p_before:0.0 ~p_digest:"A" ~settle:0.8 ()
   with
  | Some (dropped, marked, _) ->
      check "reads none (process first): an equal copy kept"
        (dropped = 0 && marked)
  | None -> check "reads none: a race started" false);
  check "reads: no child left" (no_children ());
  check "reads: no comparison file left" (List.is_empty (race_files ()));
  (* own sides only, copy side: the process reports first; the copy forks a
     plain child that reaches an equal checkpoint and must not leave in the
     copy's name; the copy itself never compares *)
  let gmark = marker "grandchild" in
  let cmark = marker "grandchild_copy" in
  List.iter [ gmark; cmark ] ~f:(fun f -> try Core_unix.unlink f with _ -> ());
  (match
     R.start (fun () ->
         delay 0.3;
         (match Core_unix.fork () with
         | `In_the_child ->
             Dup.checkpoint (lazy "G");
             Out_channel.write_all gmark ~data:"x";
             Core_unix.exit_immediately 0
         | `In_the_parent pid ->
             ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t));
         Out_channel.write_all cmark ~data:"x";
         None)
   with
  | `Racing t ->
      Dup.checkpoint (lazy "G");
      delay 1.0;
      check "own sides (copy's child): it went on past its checkpoint"
        (exists gmark);
      check "own sides (copy's child): the copy went on" (exists cmark);
      R.finish t
  | `Won _ -> failwith "a copy answered"
  | `Not_started -> check "own sides: a race started" false);
  List.iter [ gmark; cmark ] ~f:(fun f -> try Core_unix.unlink f with _ -> ());
  (* own sides only, process side: the copy reports first and works on; a
     plain child of the process reaches an equal checkpoint and must not kill
     the copy *)
  (let before = Atomic.get Dup.dropped in
   match
     R.start (fun () ->
         Dup.checkpoint (lazy "H");
         delay 1.0;
         Out_channel.write_all cmark ~data:"x";
         delay 2.0;
         None)
   with
   | `Racing t ->
       delay 0.3;
       (match Core_unix.fork () with
       | `In_the_child ->
           Dup.checkpoint (lazy "H");
           Core_unix.exit_immediately 0
       | `In_the_parent pid ->
           ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t));
       delay 1.2;
       (* a kill sent from the child would leave no trace in this process's
          state, so the copy's own marker, written after the child's
          checkpoint, says whether it lived *)
       check "own sides (process's child): the copy lived on" (exists cmark);
       check "own sides (process's child): nothing dropped here"
         (Atomic.get Dup.dropped = before);
       R.finish t
   | `Won _ -> failwith "a copy answered"
   | `Not_started -> check "own sides: a race started" false);
  (try Core_unix.unlink cmark with _ -> ());
  check "own sides: no child left" (no_children ());
  check "own sides: no comparison file left" (List.is_empty (race_files ()));
  (* handed the run: in a forked sub-process, the process writes its digest,
     the copy answers, is given the run and then reaches an equal checkpoint;
     it must go on and exit as the run with status 7 (it would leave with 0
     if it compared) *)
  (match Core_unix.fork () with
  | `In_the_child -> (
      match R.start (fun () -> delay 0.5; Some ()) with
      | `Won () ->
          Dup.checkpoint (lazy "K");
          Stdlib.exit 7
      | `Racing t ->
          Dup.checkpoint (lazy "K");
          delay 10.0;
          R.finish t;
          Core_unix.exit_immediately 3
      | `Not_started -> Core_unix.exit_immediately 4)
  | `In_the_parent pid ->
      let pre = files_of pid in
      let status = Core_unix.waitpid pid in
      check "handed the run: the winning copy exits as the run, uncompared"
        (match status with Error (`Exit_non_zero 7) -> true | _ -> false);
      (* the process wrote its digest and never finished the race: the
         hand-over removes the file *)
      let left = new_files_of pid ~pre in
      check "handed the run: the hand-over left no comparison file"
        (List.is_empty left);
      unlink_all left);
  check "handed the run: no child left" (no_children ());
  (* announced: in a forked sub-process, the copy writes its digest and
     answers at once; the process waits until the copy's answer is in its
     pipe (unread: the watcher reads every 50 ms) and only then reaches an
     equal checkpoint.  The covering copy must not be killed: its answer is
     taken and the sub-process exits as the copy, with status 8 (3 if the
     process went on after killing it).  Without [take_announced] the copy
     was killed with its answer unread, in all but the runs where the
     watcher happened to read first. *)
  let spoken (t : R.t) =
    (* polled here rather than through [R.has_spoken], so that the same test
       builds against the module without the repair *)
    let readable () =
      match
        Core_unix.select ~restart:true ~read:[ t.from_copy ] ~write:[]
          ~except:[] ~timeout:`Immediately ()
      with
      | ready -> not (List.is_empty ready.read)
      | exception _ -> false
    in
    let deadline = Core_unix.gettimeofday () +. 5. in
    while (not (readable ())) && Float.(Core_unix.gettimeofday () < deadline) do
      ()
    done
  in
  let announced ~name ~status after_spoken =
    for i = 1 to 5 do
      match Core_unix.fork () with
      | `In_the_child -> (
          match
            R.start (fun () ->
                Dup.checkpoint (lazy "M");
                Some ())
          with
          | `Won () -> Core_unix.exit_immediately status
          | `Racing t ->
              spoken t;
              after_spoken t;
              (* the main thread's safe point: parks once the run is the copy's *)
              R.park_if_lost t;
              R.finish t;
              Core_unix.exit_immediately 3
          | `Not_started -> Core_unix.exit_immediately 4)
      | `In_the_parent pid ->
          let pre = files_of pid in
          let st = Core_unix.waitpid pid in
          check
            (sprintf "announced (%s, run %d): the copy's answer is taken" name i)
            (match st with Error (`Exit_non_zero n) -> n = status | _ -> false);
          (* a sub-process that exits as its copy has finished no race:
             the hand-over removes the race's files *)
          let left = wait_files_gone pid ~pre 20 in
          check
            (sprintf "announced (%s, run %d): no comparison file left" name i)
            (List.is_empty left);
          unlink_all left
    done
  in
  announced ~name:"duplicate" ~status:8 (fun _ -> Dup.checkpoint (lazy "M"));
  (* the same through [settle_then_finish] when the process has no verdict:
     the copy's announced answer is taken rather than killed *)
  announced ~name:"no verdict" ~status:9 (fun t ->
      R.settle_then_finish ~verdict:false t);
  check "announced: no child left" (no_children ());
  check "announced: no comparison file left" (List.is_empty (race_files ()));
  (* a copy killed outright mid-race (SIGKILL, as a wall-clock limit kills)
     after both sides wrote their digests: the process's [finish] removes
     both files *)
  (match
     R.start (fun () ->
         Dup.checkpoint (lazy "K1");
         delay 10.0;
         None)
   with
  | `Racing t ->
      delay 0.3;
      Dup.checkpoint (lazy "K2");
      let written = List.length (race_files ()) in
      (try Signal_unix.send_i Signal.kill (`Pid t.pid) with _ -> ());
      delay 0.3;
      R.finish t;
      check "killed copy: both sides had written" (written >= 2);
      check "killed copy: no comparison file left"
        (List.is_empty (race_files ()))
  | `Won _ -> failwith "a copy answered"
  | `Not_started -> check "killed copy: a race started" false);
  check "killed copy: no child left" (no_children ());
  (* a process that exits (an ordinary [exit]) with a race unfinished: its
     exit removes the race's files *)
  (match Core_unix.fork () with
  | `In_the_child -> (
      delay 0.3;
      match
        R.start (fun () ->
            Dup.checkpoint (lazy "X1");
            delay 10.0;
            None)
      with
      | `Racing _ ->
          delay 0.3;
          Dup.checkpoint (lazy "X2");
          Stdlib.exit 5
      | `Won _ | `Not_started -> Core_unix.exit_immediately 4)
  | `In_the_parent pid ->
      let pre = files_of pid in
      let st = Core_unix.waitpid pid in
      check "exit mid-race: the sub-process exited"
        (match st with Error (`Exit_non_zero 5) -> true | _ -> false);
      (* its copy dies with it and wrote before the process did *)
      delay 0.3;
      let left = new_files_of pid ~pre in
      check "exit mid-race: no comparison file left" (List.is_empty left);
      unlink_all left);
  (* a process killed outright mid-race cannot remove anything: its files
     stay until a sweep, which removes them once no process has the pid,
     and leaves a live pid's files and names outside the scheme alone *)
  (match Core_unix.fork () with
  | `In_the_child -> (
      delay 0.3;
      match
        R.start (fun () ->
            Dup.checkpoint (lazy "Y1");
            delay 30.0;
            None)
      with
      | `Racing _ ->
          delay 0.3;
          Dup.checkpoint (lazy "Y2");
          delay 30.0;
          Core_unix.exit_immediately 3
      | `Won _ | `Not_started -> Core_unix.exit_immediately 4)
  | `In_the_parent pid ->
      let pre = files_of pid in
      delay 1.5;
      let before_kill = new_files_of pid ~pre in
      (try Signal_unix.send_i Signal.kill (`Pid pid) with _ -> ());
      ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t);
      (* Its copy is an independent process: it can observe the closed pipe
         and remove the real race files before this process samples them.
         Make two dead-owner files after the owner is reaped so the sweep's
         contract is tested without that scheduling race. *)
      delay 0.5;
      let in_dir f = Filename.concat Filename.temp_dir_name f in
      let stale_p = sprintf "coar_race_%d_999997.p" (Pid.to_int pid) in
      let stale_c = sprintf "coar_race_%d_999997.c" (Pid.to_int pid) in
      List.iter [ stale_p; stale_c ] ~f:(fun f ->
          Out_channel.write_all (in_dir f) ~data:"stale");
      let left = new_files_of pid ~pre in
      let live = sprintf "coar_race_%d_999999.p" (Pid.to_int (Core_unix.getpid ())) in
      let foreign = sprintf "coar_race_%d_1.x" (Pid.to_int pid) in
      List.iter [ live; foreign ] ~f:(fun f ->
          Out_channel.write_all (in_dir f) ~data:"x");
      let swept = Dup.sweep_dead () in
      (* the name outside the scheme is meant to stay *)
      let after =
        List.filter (new_files_of pid ~pre) ~f:(fun f ->
            not (String.equal f foreign))
      in
      check "killed process: it had written both sides" (List.length before_kill >= 2);
      check "killed process: its files outlive it" (List.length left >= 2);
      let removed = List.is_empty after && swept >= List.length left in
      if not removed then
        printf "     pid %d: left [%s], swept %d, after [%s], kill 0: %s\n%!"
          (Pid.to_int pid) (String.concat ~sep:" " left) swept
          (String.concat ~sep:" " after)
          (match Signal_unix.send Signal.zero (`Pid pid) with
          | `Ok -> "alive"
          | `No_such_process -> "ESRCH"
          | exception e -> Exn.to_string e);
      check "killed process: a sweep removes them" removed;
      check "killed process: a sweep keeps a live pid's file" (exists (in_dir live));
      check "killed process: a sweep keeps a name outside the scheme"
        (exists (in_dir foreign));
      unlink_all (live :: foreign :: new_files_of pid ~pre));
  check "killed process: no child left" (no_children ());
  check "killed: no comparison file left" (List.is_empty (race_files ()));
  (* the digest's renaming *)
  let n = Preprocessing.Preprocessor.RaceDigest.normalise_names in
  check "digest: fresh names identified"
    (String.equal
       (n "forall x12 #tvar7. P(x12, seq.unit #tvar7, a6) /\\ x12 = 3")
       (n "forall x99 #tvar1203. P(x99, seq.unit #tvar1203, a2) /\\ x99 = 3"));
  check "digest: numerals kept"
    (not (String.equal (n "x1 = 3") (n "x1 = 4")));
  check "digest: names without digits kept"
    (not (String.equal (n "f(x1)") (n "g(x1)")));
  check "digest: a different sharing of names kept apart"
    (not (String.equal (n "P(x1, x1)") (n "P(x1, x2)")));
  check "digest: selector indices kept"
    (not (String.equal (n "tuple_proj<a6-a5>.0 x2") (n "tuple_proj<a6-a5>.1 x2")));
  R.with_policy early (fun () ->
      check "policy: inherited by child domain"
        (Domain.join
           (Domain.spawn (fun () ->
                Dup.dropping () && Dup.early_on () && R.two_claims_on ()))));
  printf "%d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
