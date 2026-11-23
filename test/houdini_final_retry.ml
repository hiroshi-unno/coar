(* Does the retry of the Houdini pre-pass's final check
 * ([houdini.final_check.retry_ms]) keep its contract?  A clause of the final
 * check whose question timed out is asked once more, in a forked copy with no
 * solver timer killed after the field's budget, and only a proof is read.
 * What is held, on hand-built problems whose one goal clause is
 * "P x and a pigeonhole formula imply false" -- a question no inductive step
 * of the fixed point asks, so the fixed point keeps P's atom and only the final
 * check meets the pigeonhole -- under a 1 ms solver budget that every
 * pigeonhole question runs out of:
 *
 *   - seven pigeons in six holes (unsatisfiable, so the goal clause is valid):
 *     with the field off the final check times out and the fixed point is not
 *     a solution; with it on (30 s) the retry proves the clause and the fixed
 *     point is the solution; with it on at 1 ms the copy is killed first and
 *     nothing changes;
 *   - twelve pigeons in twelve holes (satisfiable, so the goal clause is
 *     invalid; large enough that its question runs out of the 1 ms budget,
 *     where six in six was sometimes refuted within it): with the field on
 *     the clause is retried, no retry reports a proof -- the copy's
 *     refutation is not read as a proof -- and the fixed point is never a
 *     solution;
 *   - a problem whose final check decides at once (no pigeonhole): the field
 *     asks nothing more and the outcome is the same as with it off.
 *
 * Mutation checks: reading every answer of the copy as a proof fails the
 * second group; dropping the retry fails the first.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/houdini_final_retry.exe && ./_build/default/test/houdini_final_retry.exe *)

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
  let file = Filename_unix.temp_file "houdini_final_retry" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

(* [pigeons] pigeons in [holes] holes, as a conjunction over Boolean variables
   [p_i_j] (pigeon i in hole j), with their declarations *)
let pigeonhole ~pigeons ~holes =
  let v i j = sprintf "p_%d_%d" i j in
  let decls =
    List.concat_map (List.range 0 pigeons) ~f:(fun i ->
        List.map (List.range 0 holes) ~f:(fun j -> sprintf "(%s Bool)" (v i j)))
  in
  let some_hole =
    List.map (List.range 0 pigeons) ~f:(fun i ->
        sprintf "(or %s)"
          (String.concat ~sep:" " (List.map (List.range 0 holes) ~f:(v i))))
  in
  let one_each =
    List.concat_map (List.range 0 holes) ~f:(fun j ->
        List.concat_map (List.range 0 pigeons) ~f:(fun i ->
            List.filter_map (List.range 0 pigeons) ~f:(fun k ->
                if k <= i then None
                else Some (sprintf "(not (and %s %s))" (v i j) (v k j)))))
  in
  (String.concat ~sep:" " decls, String.concat ~sep:" " (some_hole @ one_each))

let problem goal =
  let decls, body =
    match goal with
    | `Pigeons (pigeons, holes) -> pigeonhole ~pigeons ~holes
    | `Easy -> ("(q Bool)", "q (not q)")
  in
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int) Bool)
(set-info :candidates (P ((x Int)) ((= x 1))))
(assert (forall ((x Int)) (=> (= x 1) (P x))))
(assert (forall ((x Int) %s) (=> (and (P x) %s) false)))
(check-sat)
|}
    decls body

let nce () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> Houdini_old_defaults.pin c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let config ~retry =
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
           };
         budget_ms = Some 60000;
         final_check =
           {
             h.final_check with
             retry_ms = retry;
           };
       });
    Validation.Validator.Config.questions =
      (let c = nce () in
       let q = c.Validation.Validator.Config.questions in
       {
         q with
         timeout_ms = Some 1;
         quantified_timeout_ms = Some 1;
       });
  }

(* the outcome's kind and the retries (asked, proved) *)
let run ~retry pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = config ~retry
      end)
      (struct
        let problem = pcsp
      end)
  in
  let outcome =
    match
      V.houdini_outcome (PCSP.Problem.fenv_of pcsp) (PCSP.Problem.clauses_of pcsp)
    with
    | `Solution _ -> "solution"
    | `Counterexamples _ -> "counterexamples"
    | `Not_applicable -> "not applicable"
  in
  let asked, proved = V.houdini_final_retries in
  printf "  retry %s: %s, retries asked %d, proved %d\n"
    (match retry with None -> "off" | Some ms -> sprintf "%d ms" ms)
    outcome !asked !proved;
  (outcome, !asked, !proved)

let () =
  let unsat = PCSP.Problem.to_cnf @@ parse (problem (`Pigeons (7, 6))) in
  printf "seven pigeons, six holes (the goal clause is valid)\n";
  let o_off, a_off, _ = run ~retry:None unsat in
  let o_on, a_on, p_on = run ~retry:(Some 30000) unsat in
  let o_short, a_short, p_short = run ~retry:(Some 1) unsat in
  check "off: no retry asked" (a_off = 0);
  check "off: the final check's timeout leaves no solution"
    (not (String.equal o_off "solution"));
  check "on: one retry asked and it proves the clause" (a_on = 1 && p_on = 1);
  check "on: the fixed point is the solution" (String.equal o_on "solution");
  check "on at 1 ms: the copy is killed, nothing proved" (a_short = 1 && p_short = 0);
  check "on at 1 ms: the outcome is the one with the field off"
    (String.equal o_short o_off);
  let sat = PCSP.Problem.to_cnf @@ parse (problem (`Pigeons (12, 12))) in
  printf "twelve pigeons, twelve holes (the goal clause is invalid)\n";
  let o_sat, a_sat, p_sat = run ~retry:(Some 30000) sat in
  check "invalid: the timed-out clause is retried" (a_sat = 1);
  check "invalid: no retry reports a proof" (p_sat = 0);
  check "invalid: never a solution" (not (String.equal o_sat "solution"));
  let easy = PCSP.Problem.to_cnf @@ parse (problem `Easy) in
  printf "a final check that decides at once\n";
  let e_off, _, _ = run ~retry:None easy in
  let e_on, e_asked, _ = run ~retry:(Some 30000) easy in
  check "decided: nothing retried" (e_asked = 0);
  check "decided: the same outcome" (String.equal e_on e_off);
  check "decided: the fixed point is the solution" (String.equal e_on "solution");
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
