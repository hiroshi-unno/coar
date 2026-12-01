(* Does [zero_unknown.budgets.reads_strict_deadline] of the coordinator keep its
 * contract?  Inside a solve bounded by a strict deadline
 * ([PCSatCommon.SolveDeadline.within ~strict_budget:true]) that has passed,
 * the zero-unknown verdict asks no validity question and answers [unknown];
 * everywhere else it answers as without the switch.  What is held, over the
 * whole solver, on a problem with no unknown whose one clause is valid, and on
 * one whose clause is invalid:
 *   - switch off, inside a passed strict deadline: [sat] and [unsat] (the
 *     ladder runs whatever the deadline -- the behaviour the switch changes);
 *   - switch on, inside a passed strict deadline: [unknown] for both, never
 *     [sat] or [unsat];
 *   - switch on, outside any deadline, inside an ample strict one, and inside
 *     a passed deadline that is not strict: [sat] and [unsat], as off.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/zero_unknown_deadline.exe && ./_build/default/test/zero_unknown_deadline.exe *)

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

let parse text =
  let file = Filename_unix.temp_file "zero_unknown_deadline" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

let problem clause =
  sprintf
    {|(set-logic HORN)
(assert (forall ((y Int)) %s))
(check-sat)
|}
    clause

(* no unknown is declared, so the problem goes straight to the zero-unknown
   verdict: valid, and false at y = 1.  The valid clause must survive the
   normalisation the solver applies to the problem as given: one that
   normalises to [true] leaves no clause, so no question is asked and [sat]
   is the right answer even past a strict deadline.  [y > 0 => 2y > y] was
   such a clause ([2y > y] normalises to [y > 0], and [not A \/ A] to
   [true]); [y > 1 => y > 0] keeps its two literals. *)
let valid_clause = "(=> (> y 1) (> y 0))"
let invalid_clause = "(=> (> y 0) (> y (* 2 y)))"

let solver ~on () =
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
            (* no preprocessing pass may decide the clause first: the
               zero-unknown verdict is what is tested *)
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
            Coordination.Coordinator.Config.zero_unknown =
              {
                coord.zero_unknown with
                budgets = { coord.zero_unknown.budgets with reads_strict_deadline = on };
              };
          };
      (* the probes re-read a file and solve within their own deadlines *)
      PCSat.Config.probes =
        {
          cfg.PCSat.Config.probes with
          lower_bound =
            {
              cfg.PCSat.Config.probes.lower_bound with
              mode =
                PCSat.Config.probe_mode_of
                  ~on:
                    ((not
                        (List.is_empty cfg.PCSat.Config.probes.lower_bound.names))
                    || false)
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.lower_bound.mode);
              witness_causing = false;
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
                    || false)
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.true_precondition.mode);
              witness_causing = false;
            };
        };
      check_solution = false;
    }

let solve ~on ?deadline text =
  let (module S : PCSat.Solver.SolverType) = solver ~on () in
  let run () =
    match S.solve (parse text) with
    | Ok (PCSP.Problem.Sat _, _) -> `Sat
    | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
    | Ok (PCSP.Problem.Unknown, _) -> `Unknown
    | Ok _ -> `Other
    | Error _ -> `Error
  in
  let a =
    match deadline with
    | None -> run ()
    | Some (strict, seconds) ->
        PCSatCommon.SolveDeadline.within ~strict_budget:strict ~seconds run
  in
  printf "     answer: %s\n"
    (match a with
    | `Sat -> "sat"
    | `Unsat -> "unsat"
    | `Unknown -> "unknown"
    | `Other -> "other"
    | `Error -> "error");
  a

let () =
  let is a b = Stdlib.( = ) a b in
  let passed_strict = (true, 0.) and ample_strict = (true, 600.) in
  let passed_loose = (false, 0.) in
  let v = problem valid_clause and i = problem invalid_clause in
  check "off, passed strict deadline: valid -> sat"
    (is (solve ~on:false ~deadline:passed_strict v) `Sat);
  check "off, passed strict deadline: invalid -> unsat"
    (is (solve ~on:false ~deadline:passed_strict i) `Unsat);
  check "on, passed strict deadline: valid -> unknown"
    (is (solve ~on:true ~deadline:passed_strict v) `Unknown);
  check "on, passed strict deadline: invalid -> unknown"
    (is (solve ~on:true ~deadline:passed_strict i) `Unknown);
  check "on, no deadline: valid -> sat" (is (solve ~on:true v) `Sat);
  check "on, no deadline: invalid -> unsat" (is (solve ~on:true i) `Unsat);
  check "on, ample strict deadline: valid -> sat"
    (is (solve ~on:true ~deadline:ample_strict v) `Sat);
  check "on, ample strict deadline: invalid -> unsat"
    (is (solve ~on:true ~deadline:ample_strict i) `Unsat);
  check "on, passed deadline not strict: valid -> sat"
    (is (solve ~on:true ~deadline:passed_loose v) `Sat);
  check "on, passed deadline not strict: invalid -> unsat"
    (is (solve ~on:true ~deadline:passed_loose i) `Unsat);
  check "no deadline left set afterwards"
    (not (PCSatCommon.SolveDeadline.active ()));
  printf "zero_unknown_deadline: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
