(* Do the stage boundaries outside the predicate eliminator read a probe's
 * strict deadline exactly when asked ([probes.deadline_at_stages])?
 *
 * A probe's nested solve runs under [SolveDeadline.within ~strict_budget:true],
 * and without the switch nothing between the preprocessing's passes, the
 * building of the CEGIS loop's phases (template initialisation included) or
 * the qualifier generator's loops reads it.  Checked here:
 *   - [check_at_stage] raises only when the switch is set AND a strict deadline
 *     has passed: not with the switch off, not with no deadline, not under a
 *     non-strict deadline that has passed, not before a strict one passes;
 *   - [with_stage_check] restores the switch on return and on raise, and a
 *     nested [false] does not clear an enclosing [true];
 *   - [Expired_at_stage] is not asynchronous, so the probes' handlers (which
 *     catch every exception [Common.Timer.is_async] rejects) catch it;
 *   - over the whole solver, on a satisfiable problem with one unknown, under a
 *     strict deadline that has passed: with the switch on the solve is cut by
 *     [Expired_at_stage] both with the preprocessing on (its first stage
 *     boundary) and with it off (the phase builds, the synthesizer's
 *     initialisation or the qualifier generator); with the switch off it is
 *     never cut that way (the CEGIS loop's own boundary stops it as before);
 *     with the switch on and no deadline, an ample strict one or a passed one
 *     that is not strict, it answers [sat] as without the switch.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/stage_deadline.exe && ./_build/default/test/stage_deadline.exe *)

open Core
open PCSatCommon

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let raises f =
  match f () with () -> false | exception SolveDeadline.Expired_at_stage -> true

let sleep s = ignore (Core_unix.nanosleep s)

let unit_checks () =
  let open SolveDeadline in
  check "switch off, no deadline: no raise" (not (raises check_at_stage));
  check "switch on, no deadline: no raise"
    (not (with_stage_check true (fun () -> raises check_at_stage)));
  check "switch off, strict deadline passed: no raise"
    (not
       (within ~strict_budget:true ~seconds:0.001 (fun () ->
            sleep 0.01;
            raises check_at_stage)));
  check "switch on, non-strict deadline passed: no raise"
    (not
       (with_stage_check true (fun () ->
            within ~seconds:0.001 (fun () ->
                sleep 0.01;
                raises check_at_stage))));
  check "switch on, strict deadline not yet passed: no raise"
    (not
       (with_stage_check true (fun () ->
            within ~strict_budget:true ~seconds:60. (fun () ->
                raises check_at_stage))));
  check "switch on, strict deadline passed: raises"
    (with_stage_check true (fun () ->
         within ~strict_budget:true ~seconds:0.001 (fun () ->
             sleep 0.01;
             raises check_at_stage)));
  check "restored on return" (not (at_stages ()));
  (try with_stage_check true (fun () -> failwith "x") with Failure _ -> ());
  check "restored on raise" (not (at_stages ()));
  check "a nested false keeps an enclosing true"
    (with_stage_check true (fun () ->
         with_stage_check false (fun () -> at_stages ())));
  check "not asynchronous (the probes' handlers catch it)"
    (not (Common.Timer.is_async Expired_at_stage));
  check "independent of the eliminator's switch"
    (with_preprocessing_check true (fun () ->
         within ~strict_budget:true ~seconds:0.001 (fun () ->
             sleep 0.01;
             not (raises check_at_stage))))

let parse text =
  let file = Filename_unix.temp_file "stage_deadline" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

(* satisfiable (P(x) := x >= 0); the two-premise step keeps P from being a
   chain the eliminator would take away in one step, which does not matter
   when the preprocessing is off *)
let problem =
  {|(set-logic HORN)
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (P x))))
(assert (forall ((x Int) (y Int)) (=> (and (P x) (P y) (< x 10)) (P (+ x y 1)))))
(assert (forall ((x Int)) (=> (P x) (>= x 0))))
(check-sat)
|}

let solver ~preprocess () =
  let path = "config/solver/pcsat.json" in
  let cfg =
    match Yojson.Safe.from_file path with
    | `List [ `String _; obj ] -> (
        match PCSat.Config.of_yojson obj with
        | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
        | Error msg -> failwith msg)
    | _ -> failwith (path ^ ": not a [name, config] pair")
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
          { prep with Preprocessing.Preprocessor.Config.enable = preprocess };
      (* no probe: the deadline is set here, as a probe sets it *)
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
          witness_seed =
            {
              cfg.PCSat.Config.probes.witness_seed with
              mode =
                PCSat.Config.probe_mode_of ~on:false
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.witness_seed.mode);
            };
          least_definition =
            {
              cfg.PCSat.Config.probes.least_definition with
              mode =
                PCSat.Config.probe_mode_of ~on:false
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.least_definition.mode);
            };
        };
      check_solution = false;
    }

let solve ~preprocess ~on ?deadline () =
  let (module S : PCSat.Solver.SolverType) = solver ~preprocess () in
  let run () =
    SolveDeadline.with_stage_check on @@ fun () ->
    match S.solve (parse problem) with
    | Ok (PCSP.Problem.Sat _, _) -> `Sat
    | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
    | Ok (PCSP.Problem.Unknown, _) -> `Unknown
    | Ok _ -> `Other
    | Error e
      when String.is_substring (Error.to_string_hum e)
             ~substring:"Expired_at_stage" ->
        `Cut
    | Error _ -> `Error
    | exception SolveDeadline.Expired_at_stage -> `Cut
  in
  let a =
    match deadline with
    | None -> run ()
    | Some (strict, seconds) ->
        SolveDeadline.within ~strict_budget:strict ~seconds run
  in
  printf "     answer: %s\n"
    (match a with
    | `Sat -> "sat"
    | `Unsat -> "unsat"
    | `Unknown -> "unknown"
    | `Other -> "other (timeout)"
    | `Cut -> "cut at a stage boundary"
    | `Error -> "error");
  a

let () =
  unit_checks ();
  let is a b = Stdlib.( = ) a b in
  let passed_strict = (true, 0.) and ample_strict = (true, 600.) in
  let passed_loose = (false, 0.) in
  check "on, preprocessing on, passed strict deadline: cut"
    (is (solve ~preprocess:true ~on:true ~deadline:passed_strict ()) `Cut);
  check "on, preprocessing off, passed strict deadline: cut"
    (is (solve ~preprocess:false ~on:true ~deadline:passed_strict ()) `Cut);
  check "off, preprocessing on, passed strict deadline: not cut, no answer"
    (match solve ~preprocess:true ~on:false ~deadline:passed_strict () with
    | `Cut | `Sat | `Unsat -> false
    | _ -> true);
  check "off, preprocessing off, passed strict deadline: not cut, no answer"
    (match solve ~preprocess:false ~on:false ~deadline:passed_strict () with
    | `Cut | `Sat | `Unsat -> false
    | _ -> true);
  check "on, no deadline: sat" (is (solve ~preprocess:true ~on:true ()) `Sat);
  check "on, preprocessing off, no deadline: sat"
    (is (solve ~preprocess:false ~on:true ()) `Sat);
  check "on, ample strict deadline: sat"
    (is (solve ~preprocess:true ~on:true ~deadline:ample_strict ()) `Sat);
  check "on, passed deadline not strict: not cut"
    (not
       (is (solve ~preprocess:false ~on:true ~deadline:passed_loose ()) `Cut));
  check "no deadline left set afterwards" (not (SolveDeadline.active ()));
  check "switch left off afterwards" (not (SolveDeadline.at_stages ()));
  printf "stage_deadline: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
