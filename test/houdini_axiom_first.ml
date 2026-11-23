(* Does the sequence-axiom-first final check of the Houdini pre-pass
 * ([houdini.final_check.seq_axiom_first]) keep its contract?  In the final check of
 * the fixed point, a clause over sequences is asked first in the axiom form and
 * a proof there is read as the clause's validity; anything else asks the
 * ordinary question.  What is held, on two problems over [Seq Int] whose
 * declared candidate the fixed point keeps:
 *
 *   - a goal clause that the candidate makes valid: with the field on, the
 *     axiom form is asked and proves it, and the fixed point is the solution,
 *     as with the field off;
 *   - a goal clause the candidate does not make valid: with the field on, the
 *     axiom form is asked and does not prove it, the ordinary question refutes
 *     the clause, and the fixed point is never a solution, as with the field
 *     off;
 *   - with the field off, the final check asks the axiom form only when an
 *     ordinary question was undecided (never here).
 *
 * Mutation checks: reading every axiom answer as a proof fails the second
 * group; never asking the axiom form first fails the first.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/houdini_axiom_first.exe && ./_build/default/test/houdini_axiom_first.exe *)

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
  let file = Filename_unix.temp_file "houdini_axiom_first" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  PCSP.Problem.to_cnf res

let problem ~valid =
  sprintf
    {|(set-logic HORN)
(declare-fun P ((Seq Int)) Bool)
(set-info :candidates (P ((s (Seq Int))) (%s)))
(assert (forall ((s (Seq Int))) (=> (= s (as seq.empty (Seq Int))) (P s))))
(assert (forall ((s (Seq Int)) (x Int)) (=> (and (P s) (> (seq.len (seq.++ s (seq.unit x))) 1)) false)))
(check-sat)
|}
    (if valid then "(= (seq.len s) 0)" else "(>= (seq.len s) 0)")

let nce () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let config ~first =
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
             seq_axiom_first = first;
           };
       });
  }

(* the outcome's kind and the axiom-form questions it asked and proved *)
let run ~first pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = config ~first
      end)
      (struct
        let problem = pcsp
      end)
  in
  let asked0 = Atomic.get Z3Smt.Z3interface.seq_axiom_asked
  and proved0 = Atomic.get Z3Smt.Z3interface.seq_axiom_proved in
  let outcome =
    match
      V.houdini_outcome (PCSP.Problem.fenv_of pcsp) (PCSP.Problem.clauses_of pcsp)
    with
    | `Solution _ -> "solution"
    | `Counterexamples _ -> "counterexamples"
    | `Not_applicable -> "not applicable"
  in
  let asked = Atomic.get Z3Smt.Z3interface.seq_axiom_asked - asked0
  and proved = Atomic.get Z3Smt.Z3interface.seq_axiom_proved - proved0 in
  printf "  first %b: %s, axiom questions %d, proved %d\n" first outcome asked
    proved;
  (outcome, asked, proved)

let () =
  Z3Smt.Z3interface.set_seq_axiom_fallback 10000;
  let valid = parse (problem ~valid:true) in
  printf "a goal clause the candidate makes valid\n";
  let o_off, a_off, _ = run ~first:false valid in
  let o_on, a_on, p_on = run ~first:true valid in
  check "valid, off: the fixed point is the solution" (String.equal o_off "solution");
  check "valid, off: no axiom question" (a_off = 0);
  check "valid, on: the axiom form is asked and proves the clause"
    (a_on >= 1 && p_on >= 1);
  check "valid, on: the same outcome" (String.equal o_on o_off);
  let invalid = parse (problem ~valid:false) in
  printf "a goal clause the candidate does not make valid\n";
  let i_off, _, _ = run ~first:false invalid in
  let i_on, ia_on, ip_on = run ~first:true invalid in
  check "invalid, on: the axiom form is asked and leaves a clause unproved"
    (ia_on >= 1 && ip_on < ia_on);
  check "invalid: never a solution, on or off"
    ((not (String.equal i_on "solution")) && not (String.equal i_off "solution"));
  check "invalid: the same outcome" (String.equal i_on i_off);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
