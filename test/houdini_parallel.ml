(* The Houdini-style pre-pass raced against the loop in a forked copy
 * ([houdini.schedule = Parallel _], [ParallelRace]).  What is held:
 *
 *   race:      a copy that finds nothing leaves and is reaped without the
 *              process asking; a copy still working when the process keeps
 *              its own answer ([finish]) is killed promptly with every process
 *              of its group (the forked questions it asks), and none is left;
 *              a copy that finds an answer while the process is busy becomes
 *              the run -- the process exits with the copy's status and the
 *              copy returns the answer and goes on with the program;
 *   park:      after such a hand-over the process's main thread stops working
 *              at its next phase (a counter it advances stops within 0.3 s of
 *              the copy taking over), the process still exits with the copy's
 *              status and leaves no child; only the main thread is parked, and
 *              a child forked after a hand-over starts without it;
 *   validator: with the switch on the sequential forms ask nothing; the
 *              copy's entry point answers with a fixed point that is a
 *              solution whenever it comes, takes over with the counterexamples
 *              of one that is not only when they came within the sequential
 *              budget and feedback is on, gives nothing otherwise, and runs at
 *              most once;
 *   solver:    over the whole solver the parallel mode gives the answer the
 *              sequential mode gives on small problems (a declared conjunction
 *              that is a solution, one that misses the goal of an
 *              unsatisfiable problem, nothing declared), and leaves no child
 *              process behind.
 *
 * The last check of the race is run last, because the copy that wins it is
 * the process that prints the tally.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/houdini_parallel.exe && ./_build/default/test/houdini_parallel.exe *)

open Core
open Common.Ext

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let group_alive pid =
  match Signal_unix.send Signal.zero (`Group pid) with
  | `Ok -> true
  | `No_such_process -> false

let pid_alive pid =
  Sys_unix.file_exists_exn (sprintf "/proc/%d" (Pid.to_int pid))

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

let delay = Caml_threads.Thread.delay

(* ---- the race ---- *)

let () =
  (match PCSatCommon.ParallelRace.start (fun () -> None) with
  | `Racing t ->
      let pid = t.PCSatCommon.ParallelRace.pid in
      delay 1.;
      check "race: a copy that finds nothing is reaped without being asked"
        (not (pid_alive pid));
      PCSatCommon.ParallelRace.finish t
  | `Won _ -> Core_unix.exit_immediately 2
  | `Not_started -> check "race: the copy is forked" false);
  match
    PCSatCommon.ParallelRace.start (fun () ->
        (* a forked question of the copy's own, which must die with it *)
        ignore
          (PCSatCommon.ForkedQuery.run ~ms:120_000 (fun () ->
               Core_unix.sleep 120;
               1)
            : int option);
        Some 1)
  with
  | `Racing t ->
      let pid = t.PCSatCommon.ParallelRace.pid in
      delay 0.5;
      check "race: the working copy is alive with its question"
        (pid_alive pid && group_alive pid);
      let started = Time_float.now () in
      PCSatCommon.ParallelRace.finish t;
      let secs =
        Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) started)
      in
      check
        (sprintf "race: finish kills the working copy promptly (%.2f s)" secs)
        Float.(secs < 2.);
      delay 0.2;
      check "race: neither the copy nor its forked question is left"
        ((not (pid_alive pid)) && not (group_alive pid));
      check "race: no child process left" (List.is_empty (children ()))
  | `Won _ -> Core_unix.exit_immediately 2
  | `Not_started -> check "race: the copy is forked" false

(* ---- the validator ---- *)

let parse text =
  let file = Filename_unix.temp_file "houdini_parallel" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

let one_loop ~goal decl =
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int) Bool)
%s
(assert (forall ((x Int)) (=> (= x 0) (P x))))
(assert (forall ((x Int)) (=> (and (P x) (< x 10)) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (and (P x) %s) false)))
(check-sat)
|}
    decl goal

let atoms = "(set-info :candidates (P ((x Int)) ((>= x 0) (<= x 10) (= x 0))))"
let solvable = one_loop ~goal:"(> x 10)" atoms
let missing = one_loop ~goal:"(> x 5)" atoms
let undeclared = one_loop ~goal:"(> x 10)" ""

let nce () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

module Mk (P : sig
  val problem : PCSP.Problem.t
  val feedback : bool
  val budget : int option
  val parallel_budget : int option
  val unbounded : bool
end) =
  Validation.Validator.Make
    (struct
      let config = PCSatCommon.RLConfig.disabled
    end)
    (struct
      let config =
        {
          (nce ()) with
          Validation.Validator.Config.houdini =
            (let h = (nce ()).Validation.Validator.Config.houdini in
             {
               h with
               feedback_counterexamples = P.feedback;
               budget_ms = P.budget;
               schedule = HoudiniConfig.Switch.schedule_of ~before_synthesis:true ~in_parallel:true ~declared_atoms:(HoudiniConfig.Switch.declared_atoms h) ~after_ms:(HoudiniConfig.Switch.after_ms h) ~parallel_unbounded:P.unbounded ~parallel_budget_ms:P.parallel_budget;
             });
        }
    end)
    (struct
      let problem = P.problem
    end)

let fresh_state pcsp =
  PCSatCommon.VersionSpace.init None
  |> PCSatCommon.VersionSpace.set_fenv (PCSP.Problem.fenv_of pcsp)
  |> PCSatCommon.State.of_version_space

let continues = function
  | Some (PCSatCommon.State.Continue (vs, ())) ->
      not (Set.is_empty (PCSatCommon.VersionSpace.examples_of vs))
  | _ -> false

let () =
  let spcsp = PCSP.Problem.to_cnf @@ parse solvable in
  let module S = Mk (struct
    let problem = spcsp
    let feedback = true
    let budget = Some 30000
    let parallel_budget = Some 60000
    let unbounded = false
  end) in
  check "validator: the switch is read" S.houdini_in_parallel;
  check "validator: the eager form asks nothing"
    (Option.is_none (S.houdini_before_synthesis (fresh_state spcsp)));
  check "validator: the lazy form asks nothing"
    (Option.is_none
       (S.houdini_at_round_boundary ~elapsed_s:1e9 (fresh_state spcsp)));
  check "validator: a fixed point that is a solution is the copy's answer"
    (match S.houdini_parallel_prepass (fresh_state spcsp) with
    | Some (PCSatCommon.State.Sat _) -> true
    | _ -> false);
  check "validator: and the copy's pre-pass runs once"
    (Option.is_none (S.houdini_parallel_prepass (fresh_state spcsp)));
  (* [houdini.schedule.budget]: a copy budget of 0 ms spends the pre-pass
     at once, and the unbounded form ignores it and still finds the solution *)
  let module Z = Mk (struct
    let problem = spcsp
    let feedback = true
    let budget = Some 30000
    let parallel_budget = Some 0
    let unbounded = false
  end) in
  check "validator: a spent copy budget gives no solution"
    (match Z.houdini_parallel_prepass (fresh_state spcsp) with
    | Some (PCSatCommon.State.Sat _) -> false
    | _ -> true);
  let module U = Mk (struct
    let problem = spcsp
    let feedback = true
    let budget = Some 30000
    let parallel_budget = Some 0
    let unbounded = true
  end) in
  check "validator: unbounded, the copy's budget is ignored and it finds the solution"
    (match U.houdini_parallel_prepass (fresh_state spcsp) with
    | Some (PCSatCommon.State.Sat _) -> true
    | _ -> false);
  (* unbounded must hold below the round too: with the sequential budget at
     0 ms, a fixed point that re-reads [houdini.budget_ms] is spent at once *)
  let module U0 = Mk (struct
    let problem = spcsp
    let feedback = true
    let budget = Some 0
    let parallel_budget = None
    let unbounded = true
  end) in
  check
    "validator: unbounded, a 0 ms sequential budget does not reach the copy's \
     fixed point"
    (match U0.houdini_parallel_prepass (fresh_state spcsp) with
    | Some (PCSatCommon.State.Sat _) -> true
    | _ -> false);
  check
    "validator: unbounded, the copy's fixed point still runs inside a \
     pre-pass window (forked questions, memo)"
    !U0.houdini_last_windowed;
  let module L = Mk (struct
    let problem = spcsp
    let feedback = true
    let budget = Some 0
    let parallel_budget = Some 60000
    let unbounded = false
  end) in
  check
    "validator: a solution found after the sequential budget is still the \
     answer"
    (match L.houdini_parallel_prepass (fresh_state spcsp) with
    | Some (PCSatCommon.State.Sat _) -> true
    | _ -> false);
  let mpcsp = PCSP.Problem.to_cnf @@ parse missing in
  let module M = Mk (struct
    let problem = mpcsp
    let feedback = true
    let budget = Some 30000
    let parallel_budget = Some 60000
    let unbounded = false
  end) in
  check
    "validator: a failed fixed point within the sequential budget takes over \
     with its counterexamples"
    (continues (M.houdini_parallel_prepass (fresh_state mpcsp)));
  let module N = Mk (struct
    let problem = mpcsp
    let feedback = false
    let budget = Some 30000
    let parallel_budget = Some 60000
    let unbounded = false
  end) in
  check
    "validator: without feedback a failed fixed point gives the copy nothing"
    (Option.is_none (N.houdini_parallel_prepass (fresh_state mpcsp)));
  let module O = Mk (struct
    let problem = mpcsp
    let feedback = true
    let budget = Some 0
    let parallel_budget = Some 60000
    let unbounded = false
  end) in
  check
    "validator: a failed fixed point after the sequential budget gives nothing"
    (Option.is_none (O.houdini_parallel_prepass (fresh_state mpcsp)))

(* ---- the whole solver ---- *)

let solver ~parallel () =
  let path = "config/solver/pcsat.json" in
  let cfg =
    match Yojson.Safe.from_file path with
    | `List [ `String _; obj ] -> (
        match PCSat.Config.of_yojson obj with
        | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
        | Error msg -> failwith msg)
    | _ -> failwith (path ^ ": not a [name, config] pair")
  in
  let coord =
    match cfg.PCSat.Config.coordinator with
    | Common.Util.ExtFile.Instance c -> c
    | Common.Util.ExtFile.Filename _ -> failwith "coordinator not loaded"
  in
  let phase_list =
    List.map coord.Coordination.Coordinator.Config.phase_list ~f:(function
      | Coordination.Coordinator.Config.V (Common.Util.ExtFile.Instance v) ->
          Coordination.Coordinator.Config.V
            (Common.Util.ExtFile.Instance
               {
                 v with
                 Validation.Validator.Config.houdini =
                   (let h = v.Validation.Validator.Config.houdini in
                    {
                      h with
                      schedule = HoudiniConfig.Switch.schedule_of ~before_synthesis:(HoudiniConfig.Switch.before_synthesis h) ~in_parallel:parallel ~declared_atoms:(HoudiniConfig.Switch.declared_atoms h) ~after_ms:(HoudiniConfig.Switch.after_ms h) ~parallel_unbounded:(HoudiniConfig.Switch.parallel_unbounded h) ~parallel_budget_ms:(HoudiniConfig.Switch.parallel_budget_ms h);
                    });
               })
      | Coordination.Coordinator.Config.V _ -> failwith "validator not loaded"
      | p -> p)
  in
  PCSat.Solver.make
    {
      cfg with
      PCSat.Config.coordinator =
        Common.Util.ExtFile.Instance { coord with phase_list };
      check_solution = false;
    }

let solve ~parallel text =
  let (module S : PCSat.Solver.SolverType) = solver ~parallel () in
  match S.solve (parse text) with
  | Ok (PCSP.Problem.Sat _, _) -> "sat"
  | Ok (PCSP.Problem.Unsat _, _) -> "unsat"
  | Ok _ -> "other"
  | Error _ -> "error"

let () =
  List.iter
    [ ("solvable", solvable); ("missing", missing); ("undeclared", undeclared) ]
    ~f:(fun (name, text) ->
      let seq = solve ~parallel:false text in
      let me = Core_unix.getpid () in
      let par = solve ~parallel:true text in
      let who =
        if Pid.equal me (Core_unix.getpid ()) then "the loop" else "the copy"
      in
      check
        (sprintf "solver %s: parallel %s, sequential %s (answered by %s)" name
           par seq who)
        (String.equal par seq && not (String.equal seq "error"));
      check
        (sprintf "solver %s: no child process left" name)
        (List.is_empty (children ())))

(* ---- after a hand-over the process's main thread stops working ---- *)

(* the bytes a forked harness writes to [rd] until end of file, each with the
   time it was read *)
let read_stamped rd =
  let buf = Bytes.create 1 in
  let rec go acc =
    match Core_unix.read rd ~buf ~pos:0 ~len:1 with
    | 1 -> go ((Bytes.get buf 0, Core_unix.gettimeofday ()) :: acc)
    | _ | (exception _) -> List.rev acc
  in
  let r = go [] in
  Core_unix.close rd;
  r

let () =
  (* a harness process races a copy that answers after 0.3 s and then works
     1.5 s as the run before exiting with status 7; the harness's main thread
     meanwhile works in steps, writing 'w' and passing a phase (a safe point)
     at each.  Without parking it would write until the copy exits. *)
  let rd, wr = Core_unix.pipe () in
  match Core_unix.fork () with
  | `In_the_child ->
      Core_unix.close rd;
      let say c = ignore (Core_unix.single_write_substring wr ~buf:c : int) in
      (match
         PCSatCommon.ParallelRace.start (fun () ->
             delay 0.3;
             Some 0)
       with
      | `Won _ ->
          say "C";
          delay 1.5;
          Core_unix.exit_immediately 7
      | `Racing _ ->
          let rec work n =
            if n > 0 then (
              say "w";
              Common.PhaseTime.with_phase "work" (fun () -> delay 0.01);
              work (n - 1))
          in
          work 500;
          say "E";
          Core_unix.exit_immediately 3
      | `Not_started -> Core_unix.exit_immediately 4)
  | `In_the_parent pid ->
      Core_unix.close wr;
      let stamped = read_stamped rd in
      let status = Core_unix.waitpid pid in
      let at c =
        List.filter_map stamped ~f:(fun (c', t) ->
            if Char.equal c c' then Some t else None)
      in
      (match (at 'C', List.last (at 'w')) with
      | [ tc ], Some tw ->
          check
            (sprintf
               "park: after the hand-over the main thread stops working (last \
                step %.3f s after the copy took over, %d steps in all)"
               (tw -. tc) (List.length (at 'w')))
            Float.(tw -. tc < 0.3)
      | _ -> check "park: the copy took over and the main thread worked" false);
      check "park: the main thread never reaches its end"
        (List.is_empty (at 'E'));
      check "park: the process exits with the copy's status"
        (match status with Error (`Exit_non_zero 7) -> true | _ -> false);
      check "park: no child process left" (List.is_empty (children ()))

let () =
  (* the safe point parks the main thread only: with [handed] set by hand in
     a harness, a forked child starts with it unset, another thread passes the
     safe point, and the main thread stops there (killed after 1 s) *)
  let rd, wr = Core_unix.pipe () in
  match Core_unix.fork () with
  | `In_the_child ->
      Core_unix.close rd;
      let say c = ignore (Core_unix.single_write_substring wr ~buf:c : int) in
      Atomic.set Common.ForkGuard.handed true;
      (match Common.ForkGuard.fork () with
      | `In_the_child ->
          Core_unix.exit_immediately
            (if Atomic.get Common.ForkGuard.handed then 1 else 0)
      | `In_the_parent c -> (
          match Core_unix.waitpid c with
          | Ok () -> say "f"
          | Error _ -> ()));
      let th =
        Caml_threads.Thread.create
          (fun () ->
            Common.ForkGuard.park_if_handed ();
            say "t")
          ()
      in
      Caml_threads.Thread.join th;
      Common.PhaseTime.with_phase "work" (fun () -> say "m");
      say "E";
      Core_unix.exit_immediately 3
  | `In_the_parent pid ->
      Core_unix.close wr;
      delay 1.;
      Signal_unix.send_i Signal.kill (`Pid pid);
      let stamped = read_stamped rd |> List.map ~f:fst |> String.of_char_list in
      ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t);
      check "park: a child forked after a hand-over starts without it"
        (String.mem stamped 'f');
      check "park: a thread other than the main one is not parked"
        (String.mem stamped 't');
      check
        (sprintf "park: the main thread is parked at its next phase (%S)"
           stamped)
        (not (String.mem stamped 'm' || String.mem stamped 'E'))

(* ---- the race won by the copy: last, as the copy prints the tally ---- *)

let () =
  let me = Core_unix.getpid () in
  match PCSatCommon.ParallelRace.start (fun () -> Some 42) with
  | `Racing t ->
      (* busy, as a loop inside a long phase: only the watcher can hand over *)
      let rec busy n =
        if n > 0 then (
          delay 0.1;
          busy (n - 1))
      in
      busy 100;
      check "race: the process handed over to the copy that answered" false;
      PCSatCommon.ParallelRace.finish t
  | `Won v ->
      check "race: the copy that answered returns its answer" (v = 42);
      check "race: and is a different process"
        (not (Pid.equal me (Core_unix.getpid ())))
  | `Not_started -> check "race: the copy is forked" false

let () =
  printf "houdini_parallel: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
