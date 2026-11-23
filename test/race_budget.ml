(* A raced copy that takes the run over keeps the caller's budget.
 *
 * [ParallelRace.start] forks a copy, and a copy that answers first returns to
 * the caller in the process's place and runs the rest of the program.  A fork
 * inherits no alarm, so when the race was started inside a caller's
 * [Common.Timer.enable_timeout] budget the copy that took over must re-arm
 * what is left of it ([Common.Timer.resume_budget_in_copy]), and the process,
 * having handed the run over, must not raise [Timeout] itself
 * ([Common.Timer.disarm_for_hand_over]).  Each scenario runs in a forked
 * "run" process, as one solver run would, whose exit status is the copy's
 * after a hand-over; every answer is a line appended to a marker file
 * ("<label> <pid> <seconds since the run started>").  What is held:
 *
 *   budget, the process keeps working: a 2 s budget, the copy answers at
 *          0.3 s and then computes for 60 s; the copy is stopped by
 *          [Timeout] at about 2 s, the caller's handler in the copy answers
 *          "timeout" once, and the run exits with that answer's status;
 *   budget, the process parked in [finish]: the same, the process having
 *          reached the race's [finish] (where it waits for the copy) before
 *          the budget ends; only the copy answers "timeout", never the
 *          process beside it;
 *   no budget: the copy that takes over has no budget to resume, computes
 *          its 3 s and answers "done", exactly as without the repair.
 *
 * Mutation check: removing the [resume_budget_in_copy] call leaves the
 * first two scenarios running until the driver kills them (FAIL); removing
 * [disarm_for_hand_over] makes the parked process answer "timeout" beside
 * the copy in the second (FAIL).
 *
 *   dune build test/race_budget.exe && ./_build/default/test/race_budget.exe *)

open Core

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
let now = Common.Clock.monotonic_s
let me () = Pid.to_int (Core_unix.getpid ())

let append file line =
  Out_channel.with_file file ~append:true ~f:(fun oc ->
      Out_channel.output_string oc (line ^ "\n"))

(* (label, pid, seconds) of each marker line *)
let marks file =
  (try In_channel.read_lines file with _ -> [])
  |> List.filter_map ~f:(fun l ->
      match String.split l ~on:' ' with
      | [ lab; pid; t ] -> Some (lab, Int.of_string pid, Float.of_string t)
      | _ -> None)

(* busy for [s] seconds in short steps, reaching safe points (and, in the
   process, parking after a hand-over, as the solver's loop does) *)
let work s =
  let until = now () +. s in
  while Float.(now () < until) do
    PCSatCommon.ParallelRace.park_if_handed ();
    ignore (Sys.opaque_identity (List.init 100 ~f:Fn.id) : int list);
    delay 0.02
  done

(* one run: [budget] (seconds, 0 for none) around a race whose copy answers at
   0.3 s and then computes [copy_works]; the process either keeps working
   ([`Busy]) or goes straight to the race's [finish] ([`Finish]) *)
let run ~file ~budget ~copy_works ~process =
  let t0 = now () in
  let mark label = append file (sprintf "%s %d %.3f" label (me ()) (now () -. t0)) in
  let body () =
    match
      PCSatCommon.ParallelRace.start (fun () ->
          delay 0.3;
          Some ())
    with
    | `Not_started -> mark "not-started"
    | `Won () ->
        mark
          (sprintf "took-over:%s"
             (match Common.Timer.remaining_budget () with
             | None -> "none"
             | Some r -> sprintf "%.2f" r));
        work copy_works;
        mark "done"
    | `Racing t ->
        Exn.protect
          ~finally:(fun () -> PCSatCommon.ParallelRace.finish t)
          ~f:(fun () ->
            match process with
            | `Busy -> work 60.
            | `Finish -> delay 0.8);
        mark "process-done"
  in
  let body () =
    body ();
    0
  in
  let status =
    if budget = 0 then body ()
    else
      Common.Timer.enable_timeout budget Fn.id ignore body
        (fun _ n -> n)
        (fun _ -> function
          | Common.Timer.Timeout ->
              mark "timeout";
              3
          | e -> raise e)
  in
  Core_unix.exit_immediately status

(* fork a run, wait for it at most [limit] seconds (then kill it and its
   copy), and return its exit status and wall time *)
let in_run ~limit f =
  let t0 = now () in
  match Core_unix.fork () with
  | `In_the_child ->
      (try
         let p = Core_unix.getpid () in
         Core_unix.setpgid ~of_:p ~to_:p
       with _ -> ());
      (try f () with e -> eprintf "run raised %s\n%!" (Exn.to_string e));
      Core_unix.exit_immediately 99
  | `In_the_parent pid ->
      let rec wait () =
        match Core_unix.wait_nohang (`Pid pid) with
        | Some (_, status) -> Some status
        | None ->
            if Float.(now () -. t0 > limit) then (
              (try Signal_unix.send_i Signal.kill (`Group pid) with _ -> ());
              (try Signal_unix.send_i Signal.kill (`Pid pid) with _ -> ());
              ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t);
              None)
            else (
              delay 0.05;
              wait ())
      in
      let status = wait () in
      (status, now () -. t0, Pid.to_int pid)

let exit_code = function
  | Some (Ok ()) -> Some 0
  | Some (Error (`Exit_non_zero n)) -> Some n
  | _ -> None

let labels file = List.map (marks file) ~f:(fun (l, _, _) -> l)

let took_over file =
  List.find_map (marks file) ~f:(fun (l, pid, _) ->
      if String.is_prefix l ~prefix:"took-over:" then Some (l, pid) else None)

let budget_scenario ~name ~process =
  let file = Filename_unix.temp_file "race_budget" ".marks" in
  let status, wall, run_pid =
    in_run ~limit:20. (fun () ->
        run ~file ~budget:2 ~copy_works:60. ~process)
  in
  let ms = marks file in
  let timeouts = List.filter ms ~f:(fun (l, _, _) -> String.equal l "timeout") in
  check
    (sprintf "%s: the run ends with the timed-out answer's status (%s, %.1f s)"
       name
       (match exit_code status with
       | Some n -> Int.to_string n
       | None -> "killed")
       wall)
    (Option.equal Int.equal (exit_code status) (Some 3));
  check (sprintf "%s: a copy took the run over (%s)" name
           (String.concat ~sep:"," (labels file)))
    (match took_over file with
    | Some (l, pid) ->
        pid <> run_pid
        && (match String.chop_prefix l ~prefix:"took-over:" with
           | Some r -> (
               match Float.of_string_opt r with
               | Some r -> Float.(r > 1.0 && r <= 2.0)
               | None -> false)
           | None -> false)
    | None -> false);
  check
    (sprintf "%s: exactly one timeout, answered by the copy" name)
    (match (timeouts, took_over file) with
    | [ (_, pid, _) ], Some (_, copy) -> pid = copy
    | _ -> false);
  check
    (sprintf "%s: the timeout comes at the caller's deadline" name)
    (match timeouts with
    | [ (_, _, t) ] -> Float.(t > 1.5 && t < 4.)
    | _ -> false);
  check (sprintf "%s: the copy never finished its work" name)
    (not (List.mem (labels file) "done" ~equal:String.equal))

let () =
  budget_scenario ~name:"budget, process busy" ~process:`Busy;
  budget_scenario ~name:"budget, process in finish" ~process:`Finish;
  (* ---- no budget: nothing changes ---- *)
  let file = Filename_unix.temp_file "race_budget" ".marks" in
  let status, wall, run_pid =
    in_run ~limit:20. (fun () ->
        run ~file ~budget:0 ~copy_works:3. ~process:`Busy)
  in
  check
    (sprintf "no budget: the run exits 0 (%.1f s)" wall)
    (Option.equal Int.equal (exit_code status) (Some 0));
  check
    (sprintf "no budget: the copy took over with no budget and finished (%s)"
       (String.concat ~sep:"," (labels file)))
    (match took_over file with
    | Some ("took-over:none", pid) ->
        pid <> run_pid
        && List.equal String.equal (labels file) [ "took-over:none"; "done" ]
    | _ -> false);
  check "no budget: the copy computed its whole 3 s"
    (match List.find (marks file) ~f:(fun (l, _, _) -> String.equal l "done") with
    | Some (_, _, t) -> Float.(t >= 3.2)
    | None -> false);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
