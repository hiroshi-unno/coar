(* The finite instantiation of quantified sorts raced against the rest of the
 * run in a forked copy ([finite_forall_sorts.parallel] of the preprocessor;
 * [ParallelRace]).  The pass is refutation-only, so the copy answers only with
 * a refutation and the process goes on with the problem as given.  What is
 * held:
 *
 *   off:        no race is started, and the verdicts are the sequential ones
 *               (an input refuted at two elements of its sort is [unsat], its
 *               twin with a bound in place of the one-element goal [sat]);
 *   satisfiable: with the switch on a race is started, the process answers
 *               the sequential [sat] itself, and no child process is left;
 *   no place:   [preprocess] called without a place to leave the race (as the
 *               printer and the backends that only simplify call it) runs the
 *               pass in order, starting no race, and returns the problem the
 *               switch-off call returns; inside a solve bounded by a
 *               deadline likewise;
 *   copy left:  with the switch on and the process waiting, the copy of a
 *               satisfiable input answers nothing (only a refutation is an
 *               answer), so this process keeps the run;
 *   refuted:    with the switch on, the refuted input gets the sequential
 *               [unsat], from the copy or from the process, a race having
 *               been started, and no child process is left.
 *
 * The refuted check comes last: when the copy answers it continues as the
 * run and prints the tally.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/finite_race.exe && ./_build/default/test/finite_race.exe *)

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

(* a copy that found nothing may still be on its way out when the process
   answers; give it a moment before asking *)
let no_children () =
  let rec go n =
    if List.is_empty (children ()) then true
    else if n = 0 then false
    else (
      Caml_threads.Thread.delay 0.1;
      go (n - 1))
  in
  go 30

let with_file text f =
  let file = Filename_unix.temp_file "finite_race" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

(* [X x n] holds from [n = 0] up to 5 for each [x]; the unfolding refutation
   of the preprocessor, which would refute the first input before the finite
   instantiation, is switched off below *)
let header =
  "(set-logic DQHORN)\n\
   (declare-forall-sort T)\n\
   (declare-fun X (T Int) Bool)\n\
   (assert (forall ((x T)) (X x 0)))\n\
   (assert (forall ((x T) (n Int)) (=> (and (X x n) (< n 5)) (X x (+ n 1)))))\n"

(* [X] holds of every element of [T] and of at most one: no solution once [T]
   has two elements, which the finite instantiation reads off *)
let refuted =
  header
  ^ "(assert (forall ((x T) (y T) (n Int) (m Int)) (=> (and (X x n) (X y m)) \
     (= x y))))\n(check-sat)\n"

(* a bound on the counter instead: [X x n := 0 <= n] *)
let satisfiable =
  header ^ "(assert (forall ((x T) (n Int)) (=> (X x n) (>= n 0))))\n(check-sat)\n"

let base () =
  let path = "config/solver/pcsat.json" in
  match Yojson.Safe.from_file path with
  | `List [ `String _; obj ] -> (
      match PCSat.Config.of_yojson obj with
      | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
      | Error msg -> failwith msg)
  | _ -> failwith (path ^ ": not a [name, config] pair")

let preprocessor_of cfg =
  match cfg.PCSat.Config.preprocessor with
  | Common.Util.ExtFile.Instance p -> p
  | Common.Util.ExtFile.Filename _ -> failwith "preprocessor not loaded"

(* the Houdini pre-pass and the probes are not raced, so that every race
   started here is the finite instantiation's *)
let solver_config ~parallel =
  let cfg = base () in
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
               { v with Validation.Validator.Config.houdini = (let h = v.Validation.Validator.Config.houdini in { h with schedule = HoudiniConfig.Switch.(schedule_of ~before_synthesis:(before_synthesis h) ~in_parallel:false ~declared_atoms:(declared_atoms h) ~after_ms:(after_ms h) ~parallel_unbounded:(parallel_unbounded h) ~parallel_budget_ms:(parallel_budget_ms h)) }) })
      | Coordination.Coordinator.Config.V _ -> failwith "validator not loaded"
      | p -> p)
  in
  let pre = preprocessor_of cfg in
  {
    cfg with
    PCSat.Config.coordinator =
      Common.Util.ExtFile.Instance { coord with phase_list };
    preprocessor =
      Common.Util.ExtFile.Instance
        {
          pre with
          Preprocessing.Preprocessor.Config.finite_forall_sorts =
            (match pre.finite_forall_sorts with
            | Instantiate r -> Instantiate { r with parallel }
            | f -> f);
          refute_by_unfolding = No_unfolding;
        };
    PCSat.Config.probes =
      {
        cfg.PCSat.Config.probes with
        witness_seed =
          {
            cfg.PCSat.Config.probes.witness_seed with
            mode =
              PCSat.Config.probe_mode_of
                ~on:
                  (PCSat.Config.probe_runs
                     cfg.PCSat.Config.probes.witness_seed.mode)
                ~raced:false;
          };
        lower_bound =
          {
            cfg.PCSat.Config.probes.lower_bound with
            mode =
              PCSat.Config.probe_mode_of
                ~on:
                  ((not
                      (List.is_empty cfg.PCSat.Config.probes.lower_bound.names))
                  || cfg.PCSat.Config.probes.lower_bound.witness_causing)
                ~raced:false;
          };
        true_precondition =
          {
            cfg.PCSat.Config.probes.true_precondition with
            mode =
              PCSat.Config.probe_mode_of
                ~on:
                  ((not
                      (List.is_empty
                         cfg.PCSat.Config.probes.true_precondition.names))
                  || cfg.PCSat.Config.probes.true_precondition.witness_causing)
                ~raced:false;
          };
        least_definition =
          {
            cfg.PCSat.Config.probes.least_definition with
            mode =
              PCSat.Config.probe_mode_of
                ~on:
                  (PCSat.Config.probe_runs
                     cfg.PCSat.Config.probes.least_definition.mode)
                ~raced:false;
          };
      };
    check_solution = false;
  }

let parse file =
  (* each input is read from empty process-wide environments (no solver
     domain exists here, so resetting them is safe) *)
  Ast.LogicOld.init_dtenv ();
  Ast.LogicOld.init_fenv ();
  PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true ~skolem_pred:true
    file

let races () = Atomic.get Preprocessing.Preprocessor.finite_races_started

(* the verdict, whether a finite race was started, and whether this process
   answered *)
let solve ~parallel text =
  let (module S : PCSat.Solver.SolverType) =
    PCSat.Solver.make (solver_config ~parallel)
  in
  with_file text @@ fun file ->
  let me = Core_unix.getpid () in
  let before = races () in
  let verdict =
    match S.solve ~filename:(Some file) (parse file) with
    | Ok (PCSP.Problem.Sat _, _) -> "sat"
    | Ok (PCSP.Problem.Unsat _, _) -> "unsat"
    | Ok _ -> "other"
    | Error _ -> "error"
  in
  let mine = Pid.equal me (Core_unix.getpid ()) in
  (* a copy counts its race only in the process that started it, so a copy
     answering is itself the evidence of the race *)
  (verdict, races () > before || not mine, mine)

let who mine = if mine then "the process" else "a copy"

(* ---- off: the sequential order ---- *)

let seq_refuted =
  let v, raced, mine = solve ~parallel:false refuted in
  check
    (sprintf "off: refuted input %s, no race, answered by %s" v (who mine))
    (String.equal v "unsat" && (not raced) && mine);
  v

let seq_sat =
  let v, raced, mine = solve ~parallel:false satisfiable in
  check
    (sprintf "off: satisfiable input %s, no race, answered by %s" v (who mine))
    (String.equal v "sat" && (not raced) && mine);
  v

(* ---- on, satisfiable: the process answers ---- *)

let () =
  let v, raced, mine = solve ~parallel:true satisfiable in
  check
    (sprintf
       "on, satisfiable: %s (sequential %s), a race started, answered by %s" v
       seq_sat (who mine))
    (String.equal v seq_sat && raced && mine);
  check "on, satisfiable: no child process left" (no_children ())

(* ---- on, no place to leave the race, and inside a deadline ---- *)

let () =
  let raced parallel (pre : Preprocessing.Preprocessor.Config.t) =
    match pre.finite_forall_sorts with
    | Instantiate r -> Preprocessing.Preprocessor.Config.Instantiate { r with parallel }
    | f -> f
  in
  let pre_on =
    let pre = preprocessor_of (base ()) in
    {
      pre with
      Preprocessing.Preprocessor.Config.finite_forall_sorts = raced true pre;
      refute_by_unfolding = No_unfolding;
    }
  in
  let pre_off =
    { pre_on with Preprocessing.Preprocessor.Config.finite_forall_sorts = raced false pre_on }
  in
  let run pre ?finite_race () =
    let (module P : Preprocessing.Preprocessor.PreprocessorType) =
      Preprocessing.Preprocessor.make pre
    in
    let (module S : PCSat.Solver.SolverType) =
      PCSat.Solver.make (solver_config ~parallel:false)
    in
    with_file refuted @@ fun file ->
    let pcsp = parse file in
    let solver p = S.solve p in
    snd (P.preprocess ~solver:(Some solver) ?finite_race pcsp)
  in
  let before = races () in
  let off = run pre_off () in
  let on = run pre_on () in
  (* the pass ran: the refuted input is preprocessed to the constraint false *)
  check
    "no place: the pass ran in order and refuted the input"
    (String.is_substring (PCSP.Problem.str_of off) ~substring:"false");
  check
    (sprintf "no place: no race started (%d), the switch-off result"
       (races () - before))
    (races () = before
    && String.equal (PCSP.Problem.str_of off) (PCSP.Problem.str_of on));
  let place = ref [] in
  let within =
    PCSatCommon.SolveDeadline.within ~strict_budget:false ~seconds:60.
      (fun () -> run pre_on ~finite_race:place ())
  in
  check
    (sprintf "inside a deadline: no race started (%d), the switch-off result"
       (List.length !place))
    (List.is_empty !place
    && races () = before
    && String.equal (PCSP.Problem.str_of off) (PCSP.Problem.str_of within));
  check "no place and inside a deadline: no child process left"
    (no_children ())

(* ---- on, satisfiable, the copy left to finish: it answers nothing ---- *)

(* The process does not go on to solve here, so the copy has all the time it
   needs: a copy that answered with the problem it was given (no refutation)
   would be handed the run, and would come back here as this process with
   another process id. *)
let () =
  let pre =
    let pre = preprocessor_of (base ()) in
    {
      pre with
      Preprocessing.Preprocessor.Config.finite_forall_sorts =
        (match pre.finite_forall_sorts with
        | Instantiate r -> Instantiate { r with parallel = true }
        | f -> f);
      refute_by_unfolding = No_unfolding;
    }
  in
  let (module P : Preprocessing.Preprocessor.PreprocessorType) =
    Preprocessing.Preprocessor.make pre
  in
  let (module S : PCSat.Solver.SolverType) =
    PCSat.Solver.make (solver_config ~parallel:false)
  in
  let me = Core_unix.getpid () in
  let baseline = Atomic.get PCSatCommon.ParallelRace.racing in
  let place = ref [] in
  let out =
    with_file satisfiable @@ fun file ->
    snd
      (P.preprocess ~solver:(Some (fun p -> S.solve p)) ~finite_race:place
         (parse file))
  in
  let rec wait n =
    PCSatCommon.ParallelRace.park_if_handed ();
    if Atomic.get PCSatCommon.ParallelRace.racing > baseline && n > 0 then (
      Caml_threads.Thread.delay 0.1;
      wait (n - 1))
  in
  wait 600;
  let mine = Pid.equal me (Core_unix.getpid ()) in
  check
    (sprintf
       "on, copy left to finish: a race started (%d), the copy answered nothing, this process kept the run (%s), the problem unrefuted"
       (List.length !place) (who mine))
    (List.length !place = 1
    && mine
    && not (String.is_substring (PCSP.Problem.str_of out) ~substring:"false"));
  List.iter !place ~f:PCSatCommon.ParallelRace.finish;
  check "on, copy left to finish: no child process left" (no_children ())

(* ---- on, refuted: the sequential verdict, from either side ---- *)

let () =
  let v, raced, mine = solve ~parallel:true refuted in
  check
    (sprintf "on, refuted: %s (sequential %s), a race started, answered by %s"
       v seq_refuted (who mine))
    (String.equal v seq_refuted && raced);
  check "on, refuted: no child process left" (no_children ())

let () =
  printf "finite_race: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
