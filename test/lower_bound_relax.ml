(* Does the lower-bound probe ([probes.lower_bound] of the PCSat configuration)
 * keep its contract?  The input is read again with the named unknowns --
 * ordinary and Boolean -- replaced by [true] where they are demanded and by a
 * lower bound derived from the input's constraints where they are assumed
 * (the reader's [lower_bound_relax]); that problem is solved, and only an
 * [unsat] of it is read.  What is held:
 *   - the bound: for an unknown demanded on [0, 3) beneath a forall in a head
 *     the bound is equivalent to [0 <= y < 3] (asked of Z3); demanded under a
 *     premise [r(a)] with the fact [r(5)], the bound is [false] after one
 *     round and [0 <= y < 5] after two;
 *   - the relaxation: the unknown leaves the signature, and nothing it
 *     occurred under is skolemised; one occurring beneath an [iff] stays;
 *   - an unsatisfiable problem whose refutation needs the unknown to hold
 *     where it is demanded (a loop that assumes it of its range) is answered
 *     [unsat] by the probe, also when the bound needs two rounds;
 *   - a satisfiable problem is never answered by the probe: neither one that
 *     [p := true] solves, nor one that [p := true] makes unsatisfiable because
 *     the loop assumes [p] of its counter (the shape a wrong bound -- [true]
 *     where it is assumed -- would refute), and the final answer is [sat];
 *   - with the switch off nothing is probed; the witness-causing selection
 *     selects the unknown assumed beneath a forall.
 *
 * With file arguments it prints each file's relaxed unknowns and bounds and
 * stops (an instrument).
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/lower_bound_relax.exe && ./_build/default/test/lower_bound_relax.exe *)

open Core
open Ast
open Ast.LogicOld
module TP = PCSatCommon.TruePrecondition

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let with_file text f =
  let file = Filename_unix.temp_file "lower_bound_relax" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

let parse ?(names = []) ?(auto = false) ?(rounds = 2) ?relaxed ?lower_bounds
    file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true ~lower_bound_names:names
    ~lower_bound_witness_causing:auto ~lower_bound_rounds:rounds ?relaxed
    ?lower_bounds file

let plain file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true file

(* [p] is demanded of every [y] in [0, 3) beneath an inner forall and assumed
   by the loop of its whole range beneath a forall in the body (which the
   reader skolemises because [p] occurs under it); [goal] is the goal *)
let loop goal =
  sprintf
    {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun inv (Int) Bool)
(assert (forall ((a Int)) (=> (= a 0)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 3)) (p y))))))
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (and (inv x) (< x 3)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 3)) (p y)))) (inv (+ x 1)))))
%s
(check-sat)
|}
    goal

(* unsatisfiable: whatever [p] is, it holds on [0, 3), so the loop reaches 3 *)
let loop_unsat =
  loop "(assert (forall ((x Int)) (=> (and (inv x) (>= x 3)) false)))"

(* satisfiable, with [p := true] a solution component *)
let loop_sat =
  loop "(assert (forall ((x Int)) (=> (and (inv x) (> x 3)) false)))"

(* satisfiable only with [p] false at 5: the loop assumes [p] of its counter,
   so [p := true] lets it run to 10 *)
let counter_sat =
  {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun inv (Int) Bool)
(assert (forall ((a Int)) (=> (= a 0)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 3)) (p y))))))
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (and (inv x) (< x 10) (p x)) (inv (+ x 1)))))
(assert (forall ((x Int)) (=> (and (inv x) (>= x 5)) false)))
(check-sat)
|}

(* the demand needs a premise [r(a)], with the fact [r(5)]: two rounds *)
let premise_unsat =
  {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun r (Int) Bool)
(declare-fun inv (Int) Bool)
(assert (r 5))
(assert (forall ((a Int)) (=> (r a)
  (forall ((y Int)) (=> (and (<= 0 y) (< y a)) (p y))))))
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (and (inv x) (< x 5)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 5)) (p y)))) (inv (+ x 1)))))
(assert (forall ((x Int)) (=> (and (inv x) (>= x 5)) false)))
(check-sat)
|}

(* [p] beneath an [iff]: its polarity is not definite *)
let iff_text =
  {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun q (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (p x))))
(assert (forall ((x Int)) (=> (= (p x) (q x)) (> x 0))))
(check-sat)
|}

let solver ~names ?(auto = false) ?(rounds = 2) () =
  let path = "config/solver/pcsat.json" in
  let cfg =
    match Yojson.Safe.from_file path with
    | `List [ `String _; obj ] -> (
        match PCSat.Config.of_yojson obj with
        | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
        | Error msg -> failwith msg)
    | _ -> failwith (path ^ ": not a [name, config] pair")
  in
  PCSat.Solver.make
    {
      cfg with
      PCSat.Config.probes =
        {
          cfg.PCSat.Config.probes with
          lower_bound =
            {
              cfg.PCSat.Config.probes.lower_bound with
              mode =
                PCSat.Config.probe_mode_of
                  ~on:((not (List.is_empty names)) || auto)
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.lower_bound.mode);
              names;
              witness_causing = auto;
              rounds;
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
          least_definition =
            {
              cfg.PCSat.Config.probes.least_definition with
              mode =
                PCSat.Config.probe_mode_of ~on:false
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.least_definition.mode);
            };
          fn_assumption =
            {
              cfg.PCSat.Config.probes.fn_assumption with
              mode =
                PCSat.Config.probe_mode_of ~on:false
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.fn_assumption.mode);
            };
          upper_bound_definition =
            {
              cfg.PCSat.Config.probes.upper_bound_definition with
              mode =
                PCSat.Config.probe_mode_of ~on:false
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.upper_bound_definition.mode);
            };
        };
      (* the probes that run before this one by default answer a satisfiable
         input first, and then this one is never reached; off, so the
         lower-bound probe is measured.  Two of them do so on [loop_sat],
         which [p := true] solves: the true-precondition probe with its
         witness-causing selection (on by default) selects [p] and answers
         [sat], and the least-definition probe (on by default) defines [p] by
         its lower bound and answers [sat] too, and so does the
         upper-bound-definition probe (on by default since 2026-10-27), which
         defines [p] by its upper bound, [true] here, and so does the
         function-assumption probe (raced in [pcsat.json] since 2026-11-16),
         whose copy answers [sat] and is handed the process; any one of them
         leaves this probe untried *)
      reader = { cfg.PCSat.Config.reader with define_forced_true = false };
      check_solution = false;
    }

let solve ~names ?auto ?rounds text =
  let (module S : PCSat.Solver.SolverType) = solver ~names ?auto ?rounds () in
  TP.set_last_lower_bound_probe `Not_tried;
  with_file text @@ fun file ->
  let answer =
    match S.solve ~filename:(Some file) (plain file) with
    | Ok (PCSP.Problem.Sat _, _) -> `Sat
    | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
    | Ok _ -> `Other
    | Error e -> `Error (Error.to_string_hum e)
  in
  (answer, TP.last_lower_bound_probe_here ())

let bound_of ?rounds text =
  with_file text @@ fun file ->
  let lower_bounds = ref [] in
  let pcsp = parse ~names:[ "p" ] ?rounds ~lower_bounds file in
  (pcsp, List.Assoc.find !lower_bounds ~equal:Stdlib.( = ) (Ident.Tvar "p"))

(* [l(y) <=> 0 <= y < n], asked of Z3 *)
let equiv_range (params, body) n =
  match params with
  | [ (x, s) ] ->
      let y = Term.mk_var x s in
      let range =
        Formula.and_of
          [
            Formula.leq (T_int.zero ()) y;
            Formula.lt y (T_int.mk_int (Z.of_int n));
          ]
      in
      Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty
        (Formula.mk_iff body range)
  | _ -> false

let () =
  match List.tl (Array.to_list (Sys.get_argv ())) with
  | Some (_ :: _ as files) ->
      List.iter files ~f:(fun file ->
          let relaxed = ref [] and lower_bounds = ref [] in
          let pcsp = parse ~auto:true ~relaxed ~lower_bounds file in
          printf "%s: relaxed %s; %d unknowns left\n" file
            (String.concat ~sep:" " (List.map !relaxed ~f:Ident.name_of_tvar))
            (Map.Poly.length (PCSP.Problem.senv_of pcsp));
          List.iter !lower_bounds ~f:(fun (x, (params, body)) ->
              printf "  %s(%s) >= %s\n" (Ident.name_of_tvar x)
                (String.concat ~sep:","
                   (List.map params ~f:(fun (y, _) -> Ident.name_of_tvar y)))
                (Formula.str_of body)));
      exit 0
  | _ -> ()

let () =
  (* the bound *)
  (match bound_of loop_sat with
  | pcsp, Some b ->
      check "bound: demanded on [0, 3) gives 0 <= y < 3" (equiv_range b 3);
      let senv = PCSP.Problem.senv_of pcsp in
      check "relax: p leaves the signature"
        (not (Map.Poly.mem senv (Ident.Tvar "p")));
      check "relax: nothing is skolemised for p" (Map.Poly.length senv = 1)
  | _, None -> check "bound: demanded on [0, 3) gives a bound" false);
  (match bound_of ~rounds:1 premise_unsat with
  | _, None -> check "bound: one round through a premise is false" true
  | _, Some b ->
      check "bound: one round through a premise is false"
        (Formula.is_false (snd b)));
  (match bound_of ~rounds:2 premise_unsat with
  | _, Some b ->
      check "bound: two rounds through a premise give 0 <= y < 5"
        (equiv_range b 5)
  | _, None -> check "bound: two rounds through a premise give a bound" false);
  ( with_file iff_text @@ fun file ->
    let pcsp = parse ~names:[ "p" ] file in
    check "relax: an unknown beneath an iff stays"
      (Map.Poly.mem (PCSP.Problem.senv_of pcsp) (Ident.Tvar "p")) );
  (* the probe *)
  let answer, probe = solve ~names:[ "p" ] loop_unsat in
  check "probe: unsat needing the demand, answered by the probe"
    (Stdlib.( = ) answer `Unsat && Stdlib.( = ) probe `Answered);
  let answer, probe = solve ~names:[ "p" ] premise_unsat in
  check "probe: unsat through a premise, answered by the probe (two rounds)"
    (Stdlib.( = ) answer `Unsat && Stdlib.( = ) probe `Answered);
  let answer, probe = solve ~names:[ "p" ] loop_sat in
  let status = function
    | `Not_tried -> "not tried"
    | `Answered -> "answered"
    | `Discarded -> "discarded"
  in
  check
    (sprintf "probe: sat, the probe discarded (probe %s)" (status probe))
    (Stdlib.( = ) answer `Sat && Stdlib.( = ) probe `Discarded);
  let answer, probe = solve ~names:[ "p" ] counter_sat in
  check "probe: sat that p := true refutes, the probe discarded"
    (Stdlib.( = ) answer `Sat && Stdlib.( = ) probe `Discarded);
  let answer, probe = solve ~names:[] ~auto:true loop_unsat in
  check "probe: witness-causing selection answers"
    (Stdlib.( = ) answer `Unsat && Stdlib.( = ) probe `Answered);
  (* off: on the unsatisfiable input the solver alone does not answer in
     reasonable time (the refutation needs the demand), so the satisfiable
     one is asked *)
  let answer, probe = solve ~names:[] loop_sat in
  check "probe: off, nothing probed"
    (Stdlib.( = ) answer `Sat && Stdlib.( = ) probe `Not_tried);
  printf "%d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
