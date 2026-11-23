(* Does [houdini.questions.fixed_point_verdict_only] keep its contract?  In the Houdini
 * pre-pass's fixed point, a question a forked copy answered satisfiable is not
 * asked again in this process for its model; the fixed point and the
 * questions it asks must be what they are without the field.
 *
 * The problem: one unknown [P] over an integer, the candidate atoms
 * [x >= 0] and [x >= 1], a fact clause [x = 0] whose premise also holds a
 * universal over a sequence (so every question about it binds a sequence
 * under a quantifier, the shape asked in a forked copy), and a goal clause
 * [P x /\ x < 0 => false].  The fact refutes [x >= 1] (a satisfiable
 * question) and keeps [x >= 0] (an unsatisfiable one), so the fixed point is
 * [x >= 0], a solution.
 *
 * Two routes that come before the forked copy are off here, since each
 * answers the satisfiable question in this process, and then no question
 * reaches the copy and the field has nothing to act on: the weakened
 * question ([houdini.questions.weaken_unreturnable]) and the clause body held once per
 * clause ([houdini.questions.shared_body_session]), both on by default.
 *
 * What is held, with the field off and on: the same questions in the same
 * order, the same outcome (a solution); with it off at least one satisfiable
 * forked answer is asked again in this process, with it on none is.
 *
 * Mutation checks: returning [`Unsat] for a forked [`Sat] under the field
 * keeps [x >= 1] and fails the outcome, question and count checks (the final
 * check then refutes it and asks again); ignoring the field fails the count
 * check.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/houdini_verdict_only.exe && ./_build/default/test/houdini_verdict_only.exe *)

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
  let file = Filename_unix.temp_file "houdini_verdict_only" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

let problem =
  {|(set-logic HORN)
(declare-fun P (Int) Bool)
(set-info :candidates (P ((x Int)) ((>= x 0) (>= x 1))))
(assert (forall ((x Int) (t (Seq Int)))
  (=> (and (= x 0) (forall ((s (Seq Int))) (>= (seq.len (seq.++ s t)) (seq.len t)))) (P x))))
(assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
(check-sat)
|}

let nce () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> Houdini_old_defaults.pin c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let config ~verdict_only =
  {
    (nce ()) with
    Validation.Validator.Config.houdini_extracted_qualifiers = None;
    Validation.Validator.Config.houdini =
      (let h = (nce ()).Validation.Validator.Config.houdini in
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
             rec_fun_apps = 0;
           };
         budget_ms = Some 60000;
         questions =
           {
             h.questions with
             fixed_point_verdict_only = verdict_only;
             weaken_unreturnable = false;
             shared_body_session = false;
           };
       });
    (* the satisfiable question must reach the forked copy: each of these,
       on by default, answers it in this process first, and then no forked
       answer exists to be asked again *)
  }

(* the outcome's kind, the questions asked (printed), and the in-process
   re-asks of a forked satisfiable answer *)
let run ~verdict_only pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = config ~verdict_only
      end)
      (struct
        let problem = pcsp
      end)
  in
  V.houdini_question_log := [];
  let outcome =
    match
      V.houdini_outcome (PCSP.Problem.fenv_of pcsp) (PCSP.Problem.clauses_of pcsp)
    with
    | `Solution _ -> "solution"
    | `Counterexamples _ -> "counterexamples"
    | `Not_applicable -> "not applicable"
  in
  let questions =
    List.rev_map !V.houdini_question_log ~f:(fun (p, a) ->
        Ast.Ident.name_of_tvar p ^ ": " ^ Ast.LogicOld.Formula.str_of a)
  in
  printf "  verdict_only %b: %s, %d questions, %d re-asked\n" verdict_only
    outcome (List.length questions) !V.forked_sat_reasks;
  (outcome, questions, !V.forked_sat_reasks)

let () =
  let pcsp = PCSP.Problem.to_cnf @@ parse problem in
  let o_off, q_off, r_off = run ~verdict_only:false pcsp in
  let o_on, q_on, r_on = run ~verdict_only:true pcsp in
  check "off: the fixed point is a solution" (String.equal o_off "solution");
  check "on: the same outcome" (String.equal o_on o_off);
  check "on: the same questions in the same order"
    (List.equal String.equal q_on q_off);
  check "off: a forked satisfiable answer is asked again" (r_off >= 1);
  check "on: none is asked again" (r_on = 0);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
