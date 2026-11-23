(* The upper-bound definition probe not tried on a large input
 * ([probes.upper_bound_definition.max_input_bytes] of the PCSat configuration,
 * read only with [probes.upper_bound_definition] on).  What is held, solving
 * sequentially an input whose witness-causing unknown is not forced true (so
 * that the probe has a target and the no-target skip does not apply):
 *
 *   below:     with the bound at the file's size the probe reads the input
 *              (a file exactly at the bound is not over it), taking one
 *              reading more than with the probe off;
 *   over:      with the bound one byte below the file's size the probe takes
 *              no reading, so the solve takes exactly the readings of the
 *              probe-off solve, and the verdict is unchanged;
 *   default:   the default bound is the lower-bound probe's.
 *
 * Mutation (by hand): with the comparison [>=], the solve at the bound equal
 * to the file's size takes no probe reading and fails the first check.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/ub_max_input_bytes.exe && ./_build/default/test/ub_max_input_bytes.exe *)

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

let fresh () =
  Ast.LogicOld.init_dtenv ();
  Ast.LogicOld.init_fenv ()

(* [p] is assumed beneath a universal in a premise (witness-causing) and is
   not forced true: the probe has [p] to build candidates for *)
let witness_causing =
  {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun inv (Int) Bool)
(assert (forall ((a Int)) (=> (= a 0)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 3)) (p y))))))
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (and (inv x) (< x 3)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 3)) (p y)))) (inv (+ x 1)))))
(assert (forall ((x Int)) (=> (and (inv x) (> x 3)) false)))
(check-sat)
|}

let base_config () =
  let path = "config/solver/pcsat.json" in
  match Yojson.Safe.from_file path with
  | `List [ `String _; obj ] -> (
      match PCSat.Config.of_yojson obj with
      | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
      | Error msg -> failwith msg)
  | _ -> failwith (path ^ ": not a [name, config] pair")

let solver ~probe ~max_bytes =
  let cfg = base_config () in
  PCSat.Solver.make
    {
      cfg with
      PCSat.Config.probes =
        {
          cfg.PCSat.Config.probes with
          upper_bound_definition =
            {
              cfg.PCSat.Config.probes.upper_bound_definition with
              mode = PCSat.Config.probe_mode_of ~on:probe ~raced:false;
              max_input_bytes = max_bytes;
            };
          lower_bound =
            {
              cfg.PCSat.Config.probes.lower_bound with
              mode =
                PCSat.Config.probe_mode_of
                  ~on:((not (List.is_empty [])) || false)
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.lower_bound.mode);
              names = [];
              witness_causing = false;
              skip_unrelaxable = false;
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
          true_precondition =
            {
              cfg.PCSat.Config.probes.true_precondition with
              mode =
                PCSat.Config.probe_mode_of
                  ~on:((not (List.is_empty [])) || false)
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.true_precondition.mode);
              names = [];
              witness_causing = false;
            };
        };
      (* the other probes would read the input too, or answer first; off *)
      check_solution = false;
    }

(* the verdict and the readings the solve took (the reader's stage line
   "problem made" ends every reading) *)
let solve ~probe ~max_bytes file =
  let (module S : PCSat.Solver.SolverType) = solver ~probe ~max_bytes in
  fresh ();
  let given =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true ~skolem_pred:true file
  in
  let reads = ref 0 in
  let saved = !PCSP.Parser.stage_trace in
  PCSP.Parser.stage_trace :=
    (fun l -> if String.is_substring l ~substring:"problem made" then incr reads);
  let verdict =
    Exn.protect
      ~finally:(fun () -> PCSP.Parser.stage_trace := saved)
      ~f:(fun () ->
        match S.solve ~filename:(Some file) given with
        | Ok (PCSP.Problem.Sat _, _) -> "sat"
        | Ok (PCSP.Problem.Unsat _, _) -> "unsat"
        | Ok _ -> "other"
        | Error _ -> "error")
  in
  (verdict, !reads)

let () =
  let file = Filename_unix.temp_file "ub_max_input_bytes" ".smt2" in
  Out_channel.write_all file ~data:witness_causing;
  Exn.protect ~finally:(fun () -> Sys_unix.remove file) ~f:(fun () ->
      let size = Int64.to_int_exn (Core_unix.stat file).st_size in
      (* the first solve of the process sets the reader switches the
         configuration names and so re-reads the input once for them; a solve
         before the counted ones keeps that reading out of the comparison *)
      ignore (solve ~probe:false ~max_bytes:size file);
      let v_off, r_off = solve ~probe:false ~max_bytes:size file in
      let v_at, r_at = solve ~probe:true ~max_bytes:size file in
      let v_over, r_over = solve ~probe:true ~max_bytes:(size - 1) file in
      check
        (sprintf "below: bound %d = size, probe off %s (%d readings), on %s (%d readings)"
           size v_off r_off v_at r_at)
        (String.equal v_off "sat" && String.equal v_at v_off && r_at > r_off);
      check
        (sprintf "over: bound %d < size %d, %s with %d readings (probe off %d)"
           (size - 1) size v_over r_over r_off)
        (String.equal v_over v_off && r_over = r_off);
      let cfg = base_config () in
      check
        (sprintf "default: upper %d = lower %d"
           cfg.PCSat.Config.probes.upper_bound_definition.max_input_bytes
           cfg.probes.lower_bound.max_input_bytes)
        (cfg.probes.upper_bound_definition.max_input_bytes
         = cfg.probes.lower_bound.max_input_bytes
        && cfg.probes.upper_bound_definition.max_input_bytes = 4_000_000));
  printf "%d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 then exit 1
