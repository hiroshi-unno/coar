(* The Houdini-style pre-pass over declared candidate atoms, run before the
 * first synthesis ([houdini.schedule = Before_synthesis _]), and the feedback of its failed
 * final check ([houdini.feedback_counterexamples]).  What is held:
 *
 *   feedback:  when the fixed point is not a solution, the examples the
 *              pre-pass adds to an empty version space are exactly the final
 *              check's counterexamples, normalised as a validation round's
 *              are; nothing is added when the switch is off, when the fixed
 *              point is a solution (the answer comes back instead) or when no
 *              atom is declared; and with both switches off the pre-pass asks
 *              nothing before the first synthesis;
 *   budget:    with a budget of 0 or 1 ms the pre-pass reports nothing to
 *              try, promptly, and adds no example; one that suffices
 *              changes nothing;
 *   ordering:  over the whole solver, a declared conjunction whose inductive
 *              subset is a solution is answered [sat] before any synthesis
 *              phase has run when the pre-pass runs first, while inside the
 *              first validation (the earlier behaviour) one synthesis phase
 *              runs before it; and a problem whose inductive subset misses the
 *              goal (an unsatisfiable problem) is still refuted with the
 *              feedback on;
 *   lazy:      with [houdini.schedule.after_ms = Some t] nothing is asked before
 *              the first round; [houdini_at_round_boundary] runs the pre-pass
 *              exactly when the elapsed time given (a mock clock) is at least
 *              [t], and once only; with [None] the boundary asks nothing and
 *              the eager form is unchanged; over the whole solver a lazy
 *              pre-pass (threshold 0 or 10^6) answers after at least one
 *              synthesis phase, and still refutes the unsatisfiable problem.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/houdini_first.exe && ./_build/default/test/houdini_first.exe *)

open Core
open Ast
open Common.Ext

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
  let file = Filename_unix.temp_file "houdini_first" ".smt2" in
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

(* the inductive subset [0 <= x <= 10] refutes [x > 10] and misses [x > 5] *)
let solvable = one_loop ~goal:"(> x 10)" atoms
let missing = one_loop ~goal:"(> x 5)" atoms
let undeclared = one_loop ~goal:"(> x 5)" ""

(* ---- the validator's side ---- *)

let nce () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> Houdini_old_defaults.pin c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

(* the validator config with every generated candidate class off, so the
   pre-pass sees only the declared atoms *)
let no_generation c =
  {
    c with
    Validation.Validator.Config.houdini_extracted_qualifiers = None;
    Validation.Validator.Config.houdini =
      (let h = (c).Validation.Validator.Config.houdini in
       {
         h with
         candidates =
           {
             h.candidates with
             defined_body_atoms = 0;
             frame_equations = 0;
             contract_memberships = 0;
             oriented_inequalities = 0;
             quantified_facts = 0;
             relation_inclusions = 0;
           };
       });
  }

(* The schedules below are built with the pin's sequential, bounded copy
   ([in_parallel] and [parallel_unbounded] false), which an [Off] base cannot
   carry. *)
module Mk (P : sig
  val before : bool
  val feedback : bool
  val problem : PCSP.Problem.t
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
               schedule = HoudiniConfig.Switch.schedule_of ~before_synthesis:P.before ~in_parallel:false ~declared_atoms:(HoudiniConfig.Switch.declared_atoms h) ~after_ms:(HoudiniConfig.Switch.after_ms h) ~parallel_unbounded:false ~parallel_budget_ms:(HoudiniConfig.Switch.parallel_budget_ms h);
             });
        }
    end)
    (struct
      let problem = P.problem
    end)

let fresh_vs pcsp =
  PCSatCommon.VersionSpace.init None
  |> PCSatCommon.VersionSpace.set_fenv (PCSP.Problem.fenv_of pcsp)

let examples_of vs = PCSatCommon.VersionSpace.examples_of vs

let normalized pcsp cexs =
  let unknowns = Map.key_set @@ PCSP.Problem.senv_of pcsp in
  Set.Poly.map cexs ~f:(fun (ex, _) ->
      ExClause.normalize_params unknowns @@ ExClause.normalize ex)

let () =
  let pcsp = PCSP.Problem.to_cnf @@ parse missing in
  let fenv = PCSP.Problem.fenv_of pcsp and clauses = PCSP.Problem.clauses_of pcsp in
  let module V = Mk (struct let before = true let feedback = true let problem = pcsp end) in
  (match V.houdini_outcome fenv clauses with
  | `Counterexamples cexs as outcome -> (
      check "feedback: the fixed point missing the goal has counterexamples"
        (not (Set.is_empty cexs));
      let vs = fresh_vs pcsp in
      check "feedback: the version space starts empty"
        (Set.is_empty (examples_of vs));
      match V.state_of_houdini_outcome vs outcome with
      | Some (PCSatCommon.State.Continue (vs', ())) ->
          check
            "feedback: the examples added are exactly the final check's \
             counterexamples, normalised"
            (Set.equal (examples_of vs') (normalized pcsp cexs))
      | _ -> check "feedback: a continuing state comes back" false)
  | _ -> check "feedback: the fixed point missing the goal has counterexamples" false);
  let module Off = Mk (struct let before = true let feedback = false let problem = pcsp end) in
  (match Off.houdini_outcome fenv clauses with
  | `Counterexamples _ as outcome ->
      let vs = fresh_vs pcsp in
      check "feedback off: nothing comes back and nothing is added"
        (Option.is_none (Off.state_of_houdini_outcome vs outcome)
        && Set.is_empty (examples_of vs))
  | _ -> check "feedback off: nothing comes back and nothing is added" false);
  (* the whole pre-pass, as the coordinator asks it *)
  let module W = Mk (struct let before = true let feedback = true let problem = pcsp end) in
  let vs = fresh_vs pcsp in
  (match W.houdini_before_synthesis (PCSatCommon.State.of_version_space vs) with
  | Some (PCSatCommon.State.Continue (vs', ())) ->
      check "pre-pass: counterexamples reach the version space"
        (not (Set.is_empty (examples_of vs')))
  | _ -> check "pre-pass: counterexamples reach the version space" false);
  check "pre-pass: asked once per solve"
    (Option.is_none
       (W.houdini_before_synthesis
          (PCSatCommon.State.of_version_space (fresh_vs pcsp))));
  let module N = Mk (struct let before = false let feedback = true let problem = pcsp end) in
  check "pre-pass: nothing before the first synthesis with the switch off"
    (Option.is_none
       (N.houdini_before_synthesis
          (PCSatCommon.State.of_version_space (fresh_vs pcsp))));
  let spcsp = PCSP.Problem.to_cnf @@ parse solvable in
  let module S = Mk (struct let before = true let feedback = true let problem = spcsp end) in
  let vs = fresh_vs spcsp in
  (match S.houdini_before_synthesis (PCSatCommon.State.of_version_space vs) with
  | Some (PCSatCommon.State.Sat _) ->
      check "pre-pass: a solution comes back as the answer, no example added"
        (Set.is_empty (examples_of vs))
  | _ ->
      check "pre-pass: a solution comes back as the answer, no example added"
        false);
  let upcsp = PCSP.Problem.to_cnf @@ parse undeclared in
  (* the pre-pass generates candidates by default, so "nothing to try" needs
     every generated class switched off as well *)
  let module U =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = no_generation (nce ())
      end)
      (struct
        let problem = upcsp
      end)
  in
  check "pre-pass: nothing to try with no declared and no generated atom"
    (Option.is_none
       (U.houdini_before_synthesis
          (PCSatCommon.State.of_version_space (fresh_vs upcsp))));
  let module D = Mk (struct let before = true let feedback = true let problem = upcsp end) in
  check
    "pre-pass: with the default generated candidates, something is tried with \
     no declared atom"
    (Option.is_some
       (D.houdini_before_synthesis
          (PCSatCommon.State.of_version_space (fresh_vs upcsp))))

(* ---- the budget: a spent one reports nothing and adds nothing ---- *)

module MkBudget (P : sig
  val budget : int
  val problem : PCSP.Problem.t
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
               feedback_counterexamples = true;
               budget_ms = Some P.budget;
               schedule = HoudiniConfig.Switch.schedule_of ~before_synthesis:true ~in_parallel:false ~declared_atoms:(HoudiniConfig.Switch.declared_atoms h) ~after_ms:(HoudiniConfig.Switch.after_ms h) ~parallel_unbounded:false ~parallel_budget_ms:(HoudiniConfig.Switch.parallel_budget_ms h);
             });
        }
    end)
    (struct
      let problem = P.problem
    end)

let () =
  let pcsp = PCSP.Problem.to_cnf @@ parse missing in
  let fenv = PCSP.Problem.fenv_of pcsp and clauses = PCSP.Problem.clauses_of pcsp in
  List.iter [ 0; 1 ] ~f:(fun budget ->
      let module V = MkBudget (struct let budget = budget let problem = pcsp end) in
      let started = Time_float.now () in
      let outcome = V.houdini_outcome fenv clauses in
      let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) started) in
      check
        (sprintf "budget %d ms: nothing to report, promptly (%.3f s)" budget secs)
        ((match outcome with `Not_applicable -> true | _ -> false) && Float.(secs < 5.));
      let vs = fresh_vs pcsp in
      check (sprintf "budget %d ms: no state and no example" budget)
        (Option.is_none (V.state_of_houdini_outcome vs outcome)
        && Set.is_empty (examples_of vs));
      let module W = MkBudget (struct let budget = budget let problem = pcsp end) in
      let vs = fresh_vs pcsp in
      check (sprintf "budget %d ms: the pre-pass leaves the loop as it was" budget)
        (Option.is_none
           (W.houdini_before_synthesis (PCSatCommon.State.of_version_space vs))
        && Set.is_empty (examples_of vs)));
  (* a budget that suffices changes nothing *)
  let module G = MkBudget (struct let budget = 60000 let problem = pcsp end) in
  check "budget 60 s: the fixed point missing the goal still has counterexamples"
    (match G.houdini_outcome fenv clauses with
    | `Counterexamples cexs -> not (Set.is_empty cexs)
    | _ -> false)

(* ---- the lazy pre-pass: [houdini.schedule.after_ms] ---- *)

module MkLazy (P : sig
  val after : int option
  val problem : PCSP.Problem.t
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
               feedback_counterexamples = true;
               schedule = HoudiniConfig.Switch.schedule_of ~before_synthesis:true ~in_parallel:false ~declared_atoms:(HoudiniConfig.Switch.declared_atoms h) ~after_ms:(Option.map (P.after) ~f:(fun s -> s * 1000)) ~parallel_unbounded:false ~parallel_budget_ms:(HoudiniConfig.Switch.parallel_budget_ms h);
             });
        }
    end)
    (struct
      let problem = P.problem
    end)

let () =
  let pcsp = PCSP.Problem.to_cnf @@ parse missing in
  let st () = PCSatCommon.State.of_version_space (fresh_vs pcsp) in
  let continues = function
    | Some (PCSatCommon.State.Continue (vs', ())) ->
        not (Set.is_empty (examples_of vs'))
    | _ -> false
  in
  let module Z = MkLazy (struct let after = Some 0 let problem = pcsp end) in
  check "lazy 0 s: nothing before the first round"
    (Option.is_none (Z.houdini_before_synthesis (st ())));
  check "lazy 0 s: the pre-pass runs at a round boundary, its counterexamples fed back"
    (continues (Z.houdini_at_round_boundary ~elapsed_s:0. (st ())));
  check "lazy 0 s: and only once"
    (Option.is_none (Z.houdini_at_round_boundary ~elapsed_s:100. (st ())));
  let module M = MkLazy (struct let after = Some 1_000_000 let problem = pcsp end) in
  check "lazy 10^6 s: nothing before the first round"
    (Option.is_none (M.houdini_before_synthesis (st ())));
  check "lazy 10^6 s: nothing at a boundary before the threshold"
    (Option.is_none (M.houdini_at_round_boundary ~elapsed_s:5. (st ()))
    && Option.is_none (M.houdini_at_round_boundary ~elapsed_s:999_999.9 (st ())));
  check "lazy 10^6 s: the pre-pass runs at the first boundary past the threshold"
    (continues (M.houdini_at_round_boundary ~elapsed_s:1_000_000. (st ())));
  let spcsp = PCSP.Problem.to_cnf @@ parse solvable in
  let module S = MkLazy (struct let after = Some 0 let problem = spcsp end) in
  check "lazy 0 s: a solution comes back as the answer at the boundary"
    (match
       S.houdini_at_round_boundary ~elapsed_s:1.
         (PCSatCommon.State.of_version_space (fresh_vs spcsp))
     with
    | Some (PCSatCommon.State.Sat _) -> true
    | _ -> false);
  let module E = MkLazy (struct let after = None let problem = pcsp end) in
  check "None: the boundary never asks"
    (Option.is_none (E.houdini_at_round_boundary ~elapsed_s:1e9 (st ())));
  check "None: the eager pre-pass is unchanged"
    (continues (E.houdini_before_synthesis (st ())))

(* ---- the whole solver ---- *)

let solver ?(after = None) ~declared ~before ~feedback () =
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
                 (Houdini_old_defaults.pin v) with
                 Validation.Validator.Config.houdini =
                   (let h = (Houdini_old_defaults.pin v).Validation.Validator.Config.houdini in
                    {
                      h with
                      feedback_counterexamples = feedback;
                      schedule = HoudiniConfig.Switch.schedule_of ~before_synthesis:before ~in_parallel:false ~declared_atoms:declared ~after_ms:(Option.map (after) ~f:(fun s -> s * 1000)) ~parallel_unbounded:false ~parallel_budget_ms:(HoudiniConfig.Switch.parallel_budget_ms h);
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

let solve ?after ~declared ~before ~feedback text =
  let (module S : PCSat.Solver.SolverType) =
    solver ?after ~declared ~before ~feedback ()
  in
  PCSatCommon.PhaseCount.reset ();
  let answer =
    match S.solve (parse text) with
    | Ok (PCSP.Problem.Sat _, _) -> `Sat
    | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
    | Ok _ -> `Other
    | Error _ -> `Error
  in
  (answer, Atomic.get PCSatCommon.PhaseCount.synthesis)

let () =
  let answer, syn = solve ~declared:false ~before:true ~feedback:false solvable in
  check "ordering: before synthesis, sat with no synthesis phase run"
    (Stdlib.( = ) answer `Sat && syn = 0);
  let answer, syn = solve ~declared:true ~before:false ~feedback:false solvable in
  check "ordering: inside the first validation, sat after one synthesis phase"
    (Stdlib.( = ) answer `Sat && syn = 1);
  let answer, _ = solve ~declared:false ~before:true ~feedback:true missing in
  check
    "ordering: with the feedback, a problem whose fixed point misses the goal \
     is still refuted"
    (Stdlib.( = ) answer `Unsat);
  List.iter [ 0; 1_000_000 ] ~f:(fun t ->
      let answer, syn =
        solve ~after:(Some t) ~declared:false ~before:true ~feedback:true solvable
      in
      check
        (sprintf "lazy %d s: sat, after at least one synthesis phase" t)
        (Stdlib.( = ) answer `Sat && syn >= 1);
      let answer, _ =
        solve ~after:(Some t) ~declared:false ~before:true ~feedback:true missing
      in
      check
        (sprintf "lazy %d s: the problem whose fixed point misses the goal is refuted" t)
        (Stdlib.( = ) answer `Unsat))

let () =
  printf "houdini_first: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
