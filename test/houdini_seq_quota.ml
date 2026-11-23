(* Two switches of the Houdini pre-pass: [houdini.quotas.membership]
 * (the contract memberships get a quota of their own instead of ranking
 * under [houdini.quotas.candidates]) and [houdini.questions.seq_plain_first_ms] (with
 * [houdini.questions.seq_instantiation], a sequence-existential question is asked first
 * as the plain question under a short budget, and goes to the witness
 * instantiation only when that leaves it undecided).  What is held:
 *
 *   membership quota (no solver asked), on a problem whose unknown carries a
 *   relation [r : Int -> Int -> Bool] beside three integers, under a cap
 *   small enough that the oriented inequalities fill it:
 *     - with the field at 0 no membership [R(..)] is kept, and the kept
 *       atoms are those of the problem without the field;
 *     - with it at q > 0, between 1 and q memberships are kept, and every
 *       atom kept with the field at 0 is still kept (the family's own quota
 *       only adds);
 *
 *   plain first, on a problem over a sequence [s] that grows by one element
 *   per step while [n] counts the steps, whose declared candidates are the
 *   existential atoms [exists t. len t = n /\ len s = n] (inductive, the
 *   witness being [s] itself) and [exists t. len t + 1 = n] (false at the
 *   fact [s = empty, n = 0]):
 *     - with the field off, no plain-first question is asked, and the
 *       pre-pass reports a solution;
 *     - with it on, plain-first questions are asked and some decide, and the
 *       outcome is the one with the field off;
 *     - with it on, a problem whose goal clause is invalid ([n >= 1] after
 *       the fact at the empty sequence) is never reported solved: a plain question's
 *       undecided or refuting answer is never read as a proof.
 *
 * Mutation checks: reading every plain-first answer as a proof fails the
 * third plain-first check (the invalid goal is then reported solved);
 * putting the memberships back under the cap with the field on fails the
 * membership checks.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/houdini_seq_quota.exe && ./_build/default/test/houdini_seq_quota.exe *)

open Core
open Ast
open Ast.LogicOld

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
  let file = Filename_unix.temp_file "houdini_seq_quota" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

let nce () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> Houdini_old_defaults.pin c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

(* ---- the membership quota ---- *)

let membership_problem =
  {|(set-logic HORN)
(declare-fun P ((Array Int (Array Int Bool)) Int Int Int) Bool)
(assert (forall ((r (Array Int (Array Int Bool))) (x Int) (y Int) (z Int)) (=> (and (= x 0) (select (select r y) z)) (P r x y z))))
(assert (forall ((r (Array Int (Array Int Bool))) (x Int) (y Int) (z Int)) (=> (P r x y z) (P r (+ x 1) y z))))
(assert (forall ((r (Array Int (Array Int Bool))) (x Int) (y Int) (z Int)) (=> (and (P r x y z) (not (select (select r y) z))) false)))
(check-sat)
|}

let kept_atoms ~quota pcsp =
  let cfg =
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
               contract_memberships = 24;
               oriented_inequalities = 96;
               quantified_facts = 0;
               relation_inclusions = 0;
               (* on by default; its quantified atoms read the relation
                  parameter too and would be counted as memberships *)
               guarded_inclusions = 0;
             };
           quotas =
             {
               h.quotas with
               candidates = 6;
               membership = quota;
             };
         });
    }
  in
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = cfg
      end)
      (struct
        let problem = pcsp
      end)
  in
  let cands =
    V.houdini_candidates
      (PCSP.Problem.senv_of pcsp)
      (PCSP.Problem.params_of pcsp)
  in
  match Map.Poly.find cands (Ident.Tvar "P") with
  | Some (_, atoms) -> List.map atoms ~f:Formula.str_of
  | None -> []

(* a membership of the relation parameter reads it: [(r[t1])[t2]] *)
let is_membership str = String.is_substring str ~substring:"["

let () =
  let pcsp = parse membership_problem in
  let off = kept_atoms ~quota:0 pcsp in
  let on = kept_atoms ~quota:4 pcsp in
  printf "  quota 0: %s\n  quota 4: %s\n"
    (String.concat ~sep:" | " off)
    (String.concat ~sep:" | " on);
  let mems l = List.filter l ~f:is_membership in
  check "membership off: no membership kept" (List.is_empty (mems off));
  check "membership on: between 1 and the quota kept"
    (let n = List.length (mems on) in
     n >= 1 && n <= 4);
  check "membership on: every atom kept off is kept on"
    (List.for_all off ~f:(fun a -> List.mem on a ~equal:String.equal))

(* ---- plain first ---- *)

let seq_problem ~goal =
  sprintf
    {|(set-logic HORN)
(declare-fun P ((Seq Int) Int) Bool)
(set-info :candidates (P ((s (Seq Int)) (n Int)) ((exists ((t (Seq Int))) (and (= (seq.len t) n) (= (seq.len s) n))) (exists ((t (Seq Int))) (= (+ (seq.len t) 1) n)))))
(assert (forall ((s (Seq Int)) (n Int)) (=> (= n (seq.len s)) (P s n))))
(assert (forall ((s (Seq Int)) (n Int)) (=> (P s n) (P (seq.++ s (seq.unit 0)) (+ n 1)))))
(assert (forall ((s (Seq Int)) (n Int)) (=> (P s n) %s)))
(check-sat)
|}
    goal

let run ~plain pcsp =
  let cfg =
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
           questions =
             {
               h.questions with
               seq_instantiation = true;
               seq_plain_first_ms = plain;
             };
         });
    }
  in
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = cfg
      end)
      (struct
        let problem = pcsp
      end)
  in
  let outcome =
    match
      V.houdini_outcome (PCSP.Problem.fenv_of pcsp)
        (PCSP.Problem.clauses_of pcsp)
    with
    | `Solution _ -> "solution"
    | `Counterexamples _ -> "counterexamples"
    | `Not_applicable -> "not applicable"
  in
  let asked, decided = V.houdini_plain_first_counts in
  printf "  plain first %s: %s, asked %d, decided %d\n"
    (match plain with None -> "off" | Some ms -> sprintf "%d ms" ms)
    outcome !asked !decided;
  (outcome, !asked, !decided)

let () =
  let valid = PCSP.Problem.to_cnf @@ parse (seq_problem ~goal:"(>= n 0)") in
  printf "a goal the existential history atom proves\n";
  let o_off, a_off, _ = run ~plain:None valid in
  let o_on, a_on, d_on = run ~plain:(Some 5000) valid in
  check "plain off: nothing asked first" (a_off = 0);
  check "plain off: the pre-pass solves it" (String.equal o_off "solution");
  check "plain on: questions asked first, some decided" (a_on > 0 && d_on > 0);
  check "plain on: the outcome is the one with the field off"
    (String.equal o_on o_off);
  let invalid = PCSP.Problem.to_cnf @@ parse (seq_problem ~goal:"(>= n 1)") in
  printf "a goal that does not hold\n";
  let o_inv, a_inv, _ = run ~plain:(Some 5000) invalid in
  check "invalid: questions asked first" (a_inv > 0);
  check "invalid: never a solution" (not (String.equal o_inv "solution"));
  printf "houdini_seq_quota: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
