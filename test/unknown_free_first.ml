(* Does deciding the unknown-free clauses first ([unknown_free_clauses.prove_first]
 * of the coordinator) keep its contract?  While unknowns remain, the clauses
 * that mention none of them are decided alone by the zero-unknown verdict;
 * proved valid they are dropped (they hold under every interpretation of the
 * unknowns, so the solutions are unchanged), refuted they refute the problem,
 * undecided they stay.  What is held, over the whole solver:
 *   - an invalid unknown-free clause: [unsat] by the zero-unknown verdict's
 *     countermodel, before any synthesis or validation phase, with the switch
 *     on; [unsat] from the loop's examples with it off (so the switch is what
 *     answered);
 *   - a valid unknown-free clause beside a satisfiable rest: [sat] on and off;
 *   - a valid unknown-free clause beside an UNSATISFIABLE rest: [unsat] on and
 *     off (dropping the valid clause keeps every other clause);
 *   - no unknown-free clause: the same answers on and off;
 *   - with [unknown_free_clauses.prove_first]'s [budget_ms] spent at once (1 ms),
 *     the answers of the switch off (the invalid clause not refuted by its
 *     countermodel); with an ample one, those of the unbounded pass, the
 *     countermodel rebuilt in this process.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/unknown_free_first.exe && ./_build/default/test/unknown_free_first.exe *)

open Core

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

(* ---- the whole solver ---- *)

let parse text =
  let file = Filename_unix.temp_file "unknown_free_first" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

(* [bound] is the goal's: [P] reaches exactly 0..10, so the problem without
   [extra] is satisfiable for a bound of 10 and unsatisfiable for 5; [extra]
   is a clause that mentions no unknown, or nothing *)
let problem ?(bound = 10) extra =
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (P x))))
(assert (forall ((x Int)) (=> (and (P x) (< x 10)) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (and (P x) (> x %d)) false)))
%s
(check-sat)
|}
    bound
    (if String.is_empty extra then ""
     else sprintf "(assert (forall ((y Int)) %s))" extra)

let solver ?(budget = None) ~on () =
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
  let prep =
    match cfg.PCSat.Config.preprocessor with
    | Common.Util.ExtFile.Instance c -> c
    | Common.Util.ExtFile.Filename _ -> failwith "preprocessor not loaded"
  in
  PCSat.Solver.make
    {
      cfg with
      PCSat.Config.preprocessor =
        Common.Util.ExtFile.Instance
          {
            prep with
            (* no preprocessing: the predicate elimination would either remove
               [P] (leaving no unknown, where the switch does not apply) or
               decide the unknown-free clause itself *)
            Preprocessing.Preprocessor.Config.enable = false;
            unknown_free_clauses =
              {
                sweep_before_finite_instances = false;
                sweep_before_elimination = false;
                sweep_case_split_equation_binders = false;
                sweep_fork_margin_ms = None;
                sweep_fresh_context = false;
                sweep_fork_seq_unreturning = false;
              };
          };
      coordinator =
        Common.Util.ExtFile.Instance
          {
            coord with
            Coordination.Coordinator.Config.unknown_free_clauses =
              {
                sweep = false;
                prove_first =
                  (if not on then Coordination.Coordinator.Config.No_prove_first
                   else
                     match coord.unknown_free_clauses.prove_first with
                     | Prove_first pf -> Prove_first { pf with budget_ms = budget }
                     | No_prove_first ->
                         Prove_first
                           {
                             beyond_arithmetic = false;
                             budget_ms = budget;
                             in_process_when_large = false;
                             within_deadline = true;
                           });
              };
          };
      check_solution = false;
      witness = { cfg.PCSat.Config.witness with PCSatCommon.WitnessConfig.unsat = PCSatCommon.WitnessConfig.Recorded { substitutions = true } };
    }

let solve ?budget ~on text =
  let (module S : PCSat.Solver.SolverType) = solver ?budget ~on () in
  PCSatCommon.PhaseCount.reset ();
  let answer =
    match S.solve (parse text) with
    | Ok (PCSP.Problem.Sat _, _) -> `Sat
    | Ok (PCSP.Problem.Unsat _, info) -> (
        (* the zero-unknown verdict certifies a refutation by a countermodel
           of the clause; the loop, by the examples behind its refutation *)
        match info.PCSatCommon.State.unsat_witness with
        | Some
            {
              PCSatCommon.UnsatWitness.body =
                PCSatCommon.UnsatWitness.Countermodel _;
              _;
            } ->
            `Unsat_countermodel
        | _ -> `Unsat)
    | Ok _ -> `Other
    | Error _ -> `Error
  in
  ( answer,
    Atomic.get PCSatCommon.PhaseCount.synthesis
    + Atomic.get PCSatCommon.PhaseCount.validation )

let () =
  (* the bad clause is false at y = 0; the good one holds (instantiate [s] at
     [seq.unit y]); both bind a sequence, so a plain solver query is not
     enough and the zero-unknown verdict's instantiation is what decides *)
  let bad_clause =
    "(=> (forall ((s (Seq Int))) (=> (= s (seq.unit y)) (= (seq.nth s 0) \
     y))) (> y 0))"
  in
  let good_clause =
    "(=> (forall ((s (Seq Int))) (=> (= s (seq.unit y)) (> (seq.nth s 0) \
     0))) (> y 0))"
  in
  let is a b = Stdlib.( = ) a b in
  let a, syn = solve ~on:true (problem bad_clause) in
  check
    "on: invalid unknown-free clause -> unsat by its countermodel, before any \
     loop phase"
    (is a `Unsat_countermodel && syn = 0);
  let a, syn = solve ~on:false (problem bad_clause) in
  ignore syn;
  check "off: invalid unknown-free clause -> unsat, not by a countermodel"
    (is a `Unsat);
  let a, _ = solve ~on:true (problem good_clause) in
  check "on: valid unknown-free clause, satisfiable rest -> sat" (is a `Sat);
  let a, _ = solve ~on:false (problem good_clause) in
  check "off: valid unknown-free clause, satisfiable rest -> sat" (is a `Sat);
  let a, _ = solve ~on:true (problem ~bound:5 good_clause) in
  check "on: valid unknown-free clause, unsatisfiable rest -> unsat"
    (is a `Unsat);
  let a, _ = solve ~on:false (problem ~bound:5 good_clause) in
  check "off: valid unknown-free clause, unsatisfiable rest -> unsat"
    (is a `Unsat);
  let a, _ = solve ~on:true (problem "") in
  check "on: no unknown-free clause, satisfiable -> sat" (is a `Sat);
  let a, _ = solve ~on:true (problem ~bound:5 "") in
  check "on: no unknown-free clause, unsatisfiable -> unsat" (is a `Unsat);
  (* the budget: spent at once, the pass decides nothing and the answers are
     those of the switch off; ample, those of the unbounded pass *)
  let spent = Some 1 and ample = Some 60000 in
  let a, _ = solve ~budget:spent ~on:true (problem bad_clause) in
  check "budget spent: invalid unknown-free clause -> unsat, not by a countermodel"
    (is a `Unsat);
  let a, _ = solve ~budget:spent ~on:true (problem good_clause) in
  check "budget spent: valid unknown-free clause, satisfiable rest -> sat"
    (is a `Sat);
  let a, _ = solve ~budget:spent ~on:true (problem ~bound:5 good_clause) in
  check "budget spent: valid unknown-free clause, unsatisfiable rest -> unsat"
    (is a `Unsat);
  let a, syn = solve ~budget:ample ~on:true (problem bad_clause) in
  check
    "budget ample: invalid unknown-free clause -> unsat by its countermodel \
     (rebuilt in process), before any loop phase"
    (is a `Unsat_countermodel && syn = 0);
  let a, _ = solve ~budget:ample ~on:true (problem good_clause) in
  check "budget ample: valid unknown-free clause, satisfiable rest -> sat"
    (is a `Sat);
  let a, _ = solve ~budget:ample ~on:true (problem ~bound:5 good_clause) in
  check "budget ample: valid unknown-free clause, unsatisfiable rest -> unsat"
    (is a `Unsat);
  printf "unknown_free_first: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
