(* Does the sweep of unknown-free clauses ([unknown_free_clauses.sweep] of the
 * coordinator) keep its contract?  While unknowns remain, a clause that
 * mentions none of them and is shown invalid refutes the problem: no
 * interpretation of the unknowns changes its truth value, so a model of the
 * theory falsifying it is one in which no interpretation satisfies the problem.
 * What is held:
 *   - [unknown_free] is decided on every part of a clause: an unknown in a body
 *     atom, in a head atom or applied only inside the pure part makes the
 *     clause not unknown-free;
 *   - [formulas] keeps exactly the unknown-free clauses;
 *   - [sweep] returns a refutation only from an [Invalid] answer, with a model
 *     that falsifies the piece it was asked about, says nothing on valid
 *     clauses, and asks nothing once its deadline has passed;
 *   - the preprocessor's sweep (before the finite instances) answers the same
 *     invalid clause [unsat] by the constraint [false] it leaves, before any
 *     synthesis, and leaves the valid variant [sat];
 *   - so does its sweep before the predicate elimination
 *     ([unknown_free_clauses.sweep_before_elimination]) with both later sweeps
 *     off -- without it that problem is refuted by the loop, so the early
 *     sweep is what answered -- and with all three on;
 *   - over the whole solver, with the switch on, a problem with an unknown left
 *     and an invalid unknown-free clause is answered [unsat] before any
 *     synthesis phase; with a valid unknown-free clause instead, the answer is
 *     [sat] with the switch on and off alike; with the switch off the first
 *     problem is still [unsat], refuted by the loop (its certificate is not a
 *     countermodel), so the sweep is what answered with the switch on;
 *   - the preprocessor also sweeps right before its post-elimination hook,
 *     which is passed when the recursive-function encoding runs after
 *     elimination ([After_elimination], on by default); that
 *     sweep has no switch of its own, refutes the invalid clause by the
 *     constraint [false] before synthesis and leaves the valid one [sat].
 *     Every other solver case turns the encoding after elimination off, since
 *     that sweep would otherwise answer first and the coordinator's sweep and
 *     the loop would never be reached.
 *   - the preprocessor's sweeps do not ask, in this process, a clause that
 *     quantifies over a sequence (the solver may not return on that shape);
 *     the solver cases ask such a clause in a killed copy
 *     ([sweep_fork_margin_ms = Some _]) so that they measure refutation, and
 *     one case pins the default ([None]): the sweep before the finite
 *     instances then refutes nothing and the loop answers.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/unknown_free_sweep.exe && ./_build/default/test/unknown_free_sweep.exe *)

open Core
open Ast
open Ast.LogicOld
module Sweep = Coordination.Coordinator.UnknownFreeSweep

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let x = Ident.Tvar "x"
let xv = Term.mk_var x T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let p = Ident.Tvar "P"
let papp t = Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar "P") [ T_int.SInt ] [ t ])
let lterm phi = Logic.ExtTerm.of_old_formula phi
let uni = Map.Poly.singleton x Logic.IntTerm.SInt
let senv = Map.Poly.singleton p (Logic.Sort.mk_arrow Logic.IntTerm.SInt Logic.BoolTerm.SBool)

let clause ?(ps = []) ?(ns = []) phi : Clause.t =
  ( uni,
    Set.Poly.of_list (List.map ps ~f:lterm),
    Set.Poly.of_list (List.map ns ~f:lterm),
    lterm phi )

let ask phi =
  Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~fresh_solver:true ~id:None
    (get_fenv ()) phi

let () =
  let invalid = clause (Formula.geq (T_int.mk_mul xv xv) (int 1)) in
  let valid = clause (Formula.geq (T_int.mk_mul xv xv) (int 0)) in
  let in_body = clause ~ns:[ papp xv ] (Formula.mk_false ()) in
  let in_head = clause ~ps:[ papp xv ] (Formula.mk_false ()) in
  let in_pure =
    clause (Formula.mk_or (papp xv) (Formula.geq xv (int 0)))
  in
  check "unknown_free: a pure invalid clause" (Sweep.unknown_free senv invalid);
  check "unknown_free: not with an unknown in the body"
    (not (Sweep.unknown_free senv in_body));
  check "unknown_free: not with an unknown in the head"
    (not (Sweep.unknown_free senv in_head));
  check "unknown_free: not with an unknown only in the pure part"
    (not (Sweep.unknown_free senv in_pure));
  let fs =
    Sweep.formulas senv
      (Set.Poly.of_list [ invalid; valid; in_body; in_head; in_pure ])
  in
  check "formulas: exactly the two unknown-free clauses" (List.length fs = 2);
  (match Sweep.sweep ~split:true ~expired:(fun () -> false) ~ask fs with
  | None -> check "sweep: the invalid clause is refuted" false
  | Some (_, piece, model) ->
      check "sweep: the invalid clause is refuted" true;
      let sub =
        Map.Poly.of_alist_exn
        @@ List.filter_map model ~f:(fun ((y, _), v) ->
            Option.map v ~f:(fun v -> (y, v)))
      in
      check "sweep: the model falsifies the piece"
        (match ask (Formula.negate (Formula.subst sub piece)) with
        | `Valid -> true
        | _ -> false));
  let vs = Sweep.formulas senv (Set.Poly.singleton valid) in
  check "sweep: nothing on a valid clause"
    (Option.is_none (Sweep.sweep ~split:true ~expired:(fun () -> false) ~ask vs));
  let asked = ref 0 in
  check "sweep: nothing asked past the deadline"
    (Option.is_none
       (Sweep.sweep ~split:true
          ~expired:(fun () -> true)
          ~ask:(fun phi ->
            incr asked;
            ask phi)
          fs)
    && !asked = 0)

(* ---- the whole solver ---- *)

let parse text =
  let file = Filename_unix.temp_file "unknown_free_sweep" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

let problem extra =
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (P x))))
(assert (forall ((x Int)) (=> (and (P x) (< x 10)) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (and (P x) (> x 10)) false)))
(assert (forall ((y Int)) %s))
(check-sat)
|}
    extra

let solver ?(pre = false) ?(early = false) ?(post_elim_hook = false)
    ?(fork_margin = Some 4500) ~sweep () =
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
            Preprocessing.Preprocessor.Config.unknown_free_clauses =
              {
                sweep_before_finite_instances = pre;
                sweep_before_elimination = early;
                sweep_case_split_equation_binders = false;
                (* the bad clause below quantifies over a sequence, a shape
                   the preprocessor's sweeps do not ask about in this process
                   (the solver may not return on it); [Some m] asks it in a
                   copy killed after 500 + m ms, so these cases measure
                   refutation, not that gate, which the one case passing
                   [None] pins.  The margin is wide because with [Some 0] the
                   copy was killed before it answered in 4 of 10 runs
                   on a machine running some 25 jobs at once *)
                sweep_fork_margin_ms = fork_margin;
                sweep_fresh_context = false;
                sweep_fork_seq_unreturning = false;
              };
            (* both default passes below refute an invalid unknown-free
               clause on their own; off, so the sweeps are what is measured *)
            refute_by_unfolding = No_unfolding;
            (* the eliminator asks its validity questions after the exact
               one-point elimination of a binder fixed by an equation, which
               turns the sequence binder of the clause below into a
               quantifier-free question it decides, and the clause becomes
               [false] there; off, so that the clause still reaches the solve
               undecided, as its comment below needs *)
            elimination =
              {
                prep.elimination with
                questions =
                  {
                    prep.elimination.questions with
                    rewrites =
                      {
                        prep.elimination.questions.rewrites with
                        onepoint = false;
                      };
                  };
              };
          };
      coordinator =
        Common.Util.ExtFile.Instance
          {
            coord with
            Coordination.Coordinator.Config.unknown_free_clauses =
              { sweep; prove_first = Coordination.Coordinator.Config.No_prove_first };
          };
      (* the preprocessor sweeps the unknown-free clauses right before its
         post-elimination hook whenever a hook is passed, and refutes the
         invalid clause there.  Two passes each pass the hook: the
         recursive-function graph encoding placed after elimination, and the
         function reconstruction run again after elimination (on by
         default).  Both off unless asked, so that the coordinator's sweep
         and the loop are what answer in the cases that measure them; with
         the reconstruction left on, the clause was refuted before the hook
         in every case, whatever the case's own switches *)
      recursive_functions =
        (let rf = cfg.recursive_functions in
         let rf =
           match rf.reconstruction with
           | Reconstruct r ->
               {
                 rf with
                 reconstruction =
                   Reconstruct { r with after_elimination = post_elim_hook };
               }
           | No_reconstruction -> rf
         in
         match rf.graph with
         | Graph { placement = After_elimination a | After_preprocessing a } ->
             {
               rf with
               graph =
                 Graph
                   {
                     placement =
                       (if post_elim_hook then After_elimination a
                        else After_preprocessing a);
                   };
             }
         | Graph { placement = As_read _ | Dynamic_only } | Off -> rf);
      check_solution = false;
      witness = { cfg.PCSat.Config.witness with PCSatCommon.WitnessConfig.unsat = PCSatCommon.WitnessConfig.Recorded { substitutions = true } };
    }

let solve ?pre ?early ?post_elim_hook ?fork_margin ~sweep text =
  let (module S : PCSat.Solver.SolverType) =
    solver ?pre ?early ?post_elim_hook ?fork_margin ~sweep ()
  in
  PCSatCommon.PhaseCount.reset ();
  let answer =
    match S.solve (parse text) with
    | Ok (PCSP.Problem.Sat _, _) -> `Sat
    | Ok (PCSP.Problem.Unsat _, info) -> (
        (* the countermodel certificate is what the sweep records; the loop
           records the examples behind its refutation instead *)
        match info.PCSatCommon.State.unsat_witness with
        | Some
            {
              PCSatCommon.UnsatWitness.body =
                PCSatCommon.UnsatWitness.Countermodel { formula; _ };
              problem;
              _;
            }
          when Option.exists problem ~f:(fun p ->
                   Option.exists
                     (PCSP.Problem.params_of p).PCSP.Params.refuted_leaf
                     ~f:(fun (leaf, _) -> phys_equal leaf formula)) ->
            (* the [false] a preprocessing step left carries the formula it
               refuted and that step's countermodel; the coordinator builds
               the countermodel witness from that record, so a witness whose
               formula is the problem's refuted leaf is the constraint
               [false] left by preprocessing (the witness checker tells the
               two apart the same way), not the coordinator's own sweep *)
            `Unsat_false
        | Some { PCSatCommon.UnsatWitness.body = PCSatCommon.UnsatWitness.Countermodel _; _ } ->
            `Unsat_countermodel
        | Some
            {
              PCSatCommon.UnsatWitness.body =
                PCSatCommon.UnsatWitness.FalseConstraint _;
              _;
            } ->
            `Unsat_false
        | _ -> `Unsat)
    | Ok _ -> `Other
    | Error _ -> `Error
  in
  (answer, Atomic.get PCSatCommon.PhaseCount.synthesis)

let string_of_answer = function
  | `Sat -> "sat"
  | `Unsat -> "unsat"
  | `Unsat_countermodel -> "unsat by a countermodel"
  | `Unsat_false -> "unsat by the constraint false"
  | `Other -> "other"
  | `Error -> "error"

let () =
  (* false at y = 0; its premise binds a sequence, which the predicate
     eliminator's own validity check declines to ask about (a solver may not
     return on such a binder), so the clause reaches the solve undecided --
     an integer clause would be decided there and become [false]; so would
     this one with the one-point rewrite of the eliminator's questions,
     which every solver case turns off *)
  let bad_clause =
    problem
      "(=> (forall ((s (Seq Int))) (=> (= s (seq.unit y)) (= (seq.nth s 0) \
       y))) (> y 0))"
  in
  let good_clause =
    problem
      "(=> (forall ((s (Seq Int))) (=> (= s (seq.unit y)) (= (seq.nth s 0) \
       y))) (>= (* y y) 0))"
  in
  let a, syn = solve ~sweep:true bad_clause in
  check
    (sprintf
       "solver, on: invalid unknown-free clause -> unsat by its countermodel, \
        before synthesis (got %s, %d synthesis rounds)"
       (string_of_answer a) syn)
    (Stdlib.( = ) a `Unsat_countermodel && syn = 0);
  let a, _ = solve ~sweep:false bad_clause in
  check
    (sprintf "solver, off: still unsat, but not from a countermodel (the loop's) (got %s)"
       (string_of_answer a))
    (Stdlib.( = ) a `Unsat);
  let a, syn = solve ~pre:true ~sweep:false bad_clause in
  check
    (sprintf
       "solver, before the finite instances: unsat by the constraint false it \
        leaves, before synthesis (got %s, %d synthesis rounds)"
       (string_of_answer a) syn)
    (Stdlib.( = ) a `Unsat_false && syn = 0);
  let a, _ = solve ~pre:true ~sweep:false good_clause in
  check "solver, before the finite instances: valid clause -> sat"
    (Stdlib.( = ) a `Sat);
  (* the default [sweep_fork_margin_ms = None]: the bad clause binds a
     sequence, so the sweep does not ask it in this process and refutes
     nothing; the loop refutes the problem instead *)
  let a, _ = solve ~pre:true ~fork_margin:None ~sweep:false bad_clause in
  check
    (sprintf
       "solver, before the finite instances, default fork margin: the \
        sequence-binding clause is not asked, so unsat from the loop, not by \
        the constraint false (got %s)"
       (string_of_answer a))
    (Stdlib.( = ) a `Unsat);
  let a, syn = solve ~early:true ~sweep:false bad_clause in
  check
    (sprintf
       "solver, before the elimination (later sweeps off): unsat by the \
        constraint false it leaves, before synthesis (got %s, %d synthesis \
        rounds)"
       (string_of_answer a) syn)
    (Stdlib.( = ) a `Unsat_false && syn = 0);
  let a, _ = solve ~early:true ~sweep:false good_clause in
  check "solver, before the elimination: valid clause -> sat"
    (Stdlib.( = ) a `Sat);
  let a, syn = solve ~early:true ~pre:true ~sweep:true bad_clause in
  check
    (sprintf
       "solver, all three sweeps on: unsat by the constraint false, before \
        synthesis (got %s, %d synthesis rounds)"
       (string_of_answer a) syn)
    (Stdlib.( = ) a `Unsat_false && syn = 0);
  let a, _ = solve ~early:true ~pre:true ~sweep:true good_clause in
  check "solver, all three sweeps on: valid clause -> sat" (Stdlib.( = ) a `Sat);
  let a, syn = solve ~post_elim_hook:true ~sweep:false bad_clause in
  check
    (sprintf
       "solver, before the post-elimination hook (other sweeps off): unsat by \
        the constraint false it leaves, before synthesis (got %s, %d \
        synthesis rounds)"
       (string_of_answer a) syn)
    (Stdlib.( = ) a `Unsat_false && syn = 0);
  let a, _ = solve ~post_elim_hook:true ~sweep:false good_clause in
  check "solver, before the post-elimination hook: valid clause -> sat"
    (Stdlib.( = ) a `Sat);
  let a, _ = solve ~sweep:true good_clause in
  check "solver, on: valid unknown-free clause -> sat" (Stdlib.( = ) a `Sat);
  let a, _ = solve ~sweep:false good_clause in
  check "solver, off: valid unknown-free clause -> sat" (Stdlib.( = ) a `Sat);
  printf "unknown_free_sweep: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
