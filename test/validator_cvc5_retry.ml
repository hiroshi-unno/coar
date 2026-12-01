(* Does the validator's cvc5 retry ([clause_check_cvc5_retry_ms]) read only a
 * proof?
 *
 * With [Some ms], a clause's counterexample question still undecided after
 * the Z3 asks (and the sequence-axiom fallback, off here) is asked of cvc5 as
 * the validity of the clause ([PCSatCommon.Cvc5Proof.valid_within]) and read
 * as [unsat] only on cvc5's [unsat].  To make Z3 leave questions undecided the
 * validator's budget is 1 ms; which ones it leaves is a draw of its timing, so
 * the checks that need an undecided question are asked over several draws
 * (below).
 *
 * Checks, in one process:
 * - unset: nothing is asked of cvc5;
 * - a valid clause (a step over a quantified integer premise) that Z3 leaves
 *   undecided at 1 ms: asked of cvc5 and proved, so no counterexample
 *   remains, where without the retry the undecided question gives one
 *   (whether Z3 leaves it undecided in some draw is unchecked where it never
 *   does; that nothing is left and every question asked is proved, checked in
 *   every draw);
 * - an invalid clause: never proved (cvc5's [sat] is never read), the same
 *   counterexamples with and without the retry;
 * - four valid clauses (sequences among them): none refuted (every
 *   counterexample comes from a question asked and not proved), some proved
 *   (unchecked where Z3 left no provable question undecided);
 * - the invalid clause asked directly of [Cvc5Proof.valid_within] is not
 *   proved, and the valid one is.
 * Prints one line per check and exits 1 on any failure.
 *
 * Build and run from the repository root ([./cvc5] is looked up there) with
 *   dune build test/validator_cvc5_retry.exe && ./_build/default/test/validator_cvc5_retry.exe *)

open Core
open Ast
open Ast.LogicOld

let failures = ref 0

let check name ok detail =
  printf "%-62s %s  %s\n%!" name (if ok then "ok" else "FAIL") detail;
  if not ok then incr failures

(* a check whose premise did not hold in any draw: printed, not counted *)
let unchecked name detail = printf "%-62s %s  %s\n%!" name "UNCHECKED" detail

(* [ok] when [exercised]; otherwise reported as unchecked *)
let check_exercised name ~exercised ok detail =
  if exercised then check name ok detail else unchecked name detail

let parse_problem text =
  let file = Filename_unix.temp_file "validator_cvc5_retry" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  PCSP.Problem.to_cnf res

let valid_problem =
  {|(set-logic HORN)
(declare-fun P ((Seq Int)) Bool)
(declare-fun Q (Int) Bool)
(assert (P (as seq.empty (Seq Int))))
(assert (forall ((s (Seq Int)) (x Int)) (=> (and (P s) (forall ((w Int)) (>= (+ w 1) w)) (>= x 0)) (P (seq.++ s (seq.unit x))))))
(assert (forall ((y Int)) (=> (> y 3) (Q y))))
(assert (forall ((y Int) (z Int)) (=> (and (Q y) (forall ((w Int)) (>= (+ w 1) w)) (= z (+ y 1))) (Q z))))
(check-sat)
|}

(* one valid clause under the candidate *)
let step_problem =
  {|(set-logic HORN)
(declare-fun Q (Int) Bool)
(assert (forall ((y Int) (z Int)) (=> (and (Q y) (forall ((w Int)) (>= (+ w 1) w)) (= z (+ y 1))) (Q z))))
(check-sat)
|}

(* one invalid clause under the candidate (y = 0) *)
let invalid_problem =
  {|(set-logic HORN)
(declare-fun Q (Int) Bool)
(assert (forall ((y Int)) (=> (and (Q y) (forall ((w Int)) (>= (+ w 1) w))) (> y 2))))
(check-sat)
|}

let nce () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

(* candidate: P s := len s >= 0 /\ forall i. 0 <= i < len s => s[i] >= 0,
   Q y := y >= 0 *)
let p_body sv =
  let i = Ident.Tvar "i" in
  let iv = Term.mk_var i T_int.SInt in
  Formula.mk_and
    (Formula.mk_atom (T_int.mk_geq (T_seq.mk_len T_int.SInt sv) (T_int.zero ())))
  @@ Formula.forall
       [ (i, T_int.SInt) ]
       (Formula.or_of
          [
            Formula.mk_atom (T_int.mk_lt iv (T_int.zero ()));
            Formula.mk_atom (T_int.mk_geq iv (T_seq.mk_len T_int.SInt sv));
            Formula.mk_atom
              (T_int.mk_geq (T_seq.mk_nth T_int.SInt sv iv) (T_int.zero ()));
          ])

let candidate pcsp =
  let s = Ident.Tvar "s" and y = Ident.Tvar "y" in
  let sq = T_seq.SSeq T_int.SInt in
  let q =
    Formula.mk_atom (T_int.mk_geq (Term.mk_var y T_int.SInt) (T_int.zero ()))
  in
  let senv = PCSP.Problem.senv_of pcsp in
  let binds =
    List.filter_map
      [
        ("P", ([ (s, sq) ], p_body (Term.mk_var s sq)));
        ("Q", ([ (y, T_int.SInt) ], q));
      ]
      ~f:(fun (n, b) ->
        if Map.Poly.mem senv (Ident.Tvar n) then Some (Ident.Pvar n, b)
        else None)
  in
  CandSol.of_old (Map.Poly.empty, Set.Poly.of_list binds)

(* (counterexamples, asked of cvc5, proved by cvc5) *)
let run ~retry pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config =
          {
            (nce ()) with
            Validation.Validator.Config.questions =
              (let c = nce () in
               let q = c.Validation.Validator.Config.questions in
               {
                 q with
                 timeout_ms = Some 1;
                 quantified_timeout_ms = Some 1;
                 clause_check =
                   {
                     seq_axiom_fallback = Validation.Validator.Config.No_fallback;
                     cvc5_retry_ms = retry;
                     fp_cvc5_race = true;
                     fp_relaxation_ms = None;
                     rejoin_binders_retry = false;
                     rejoin_concurrent = false;
                     affine_array_slopes = [];
                     polarity_pin_retry = false;
                     inductive_facts_retry = false;
                     finite_universe_sizes = [];
                     quorum_instance_sizes = [];
                     quorum_instance_ms = 2000;
                     finite_support_stores = None;
                     finite_support_ms = 1000;
                     seed_retry = [];
                     seed_retry_ms = 2000;
                     mbqi_only_retry = false;
                     mbqi_only_concurrent = false;
                   };
                 unreturnable = Validation.Validator.Config.QuestionsSwitch.unreturnable_of ~fork:(false) ~quantified:(Validation.Validator.Config.QuestionsSwitch.fork_quantified_queries c) ~kill_ms:(Validation.Validator.Config.QuestionsSwitch.fork_unreturnable_kill_ms c);
               });
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  let cexs =
    V.find_all_counterexamples (PCSP.Problem.clauses_of pcsp)
      (PCSP.Problem.fenv_of pcsp) (candidate pcsp)
  in
  (Set.length cexs, !V.cvc5_retry_asked, !V.cvc5_retry_proved)

(* Whether Z3 leaves a question undecided within the 1 ms budget is a draw of
   its timing, not a property of the question: with the retry set, the valid
   step clause was decided by Z3 in three runs of six and left to cvc5 in the
   other three, and in the four-clause problem the integer step was left
   undecided in one run of nine, the sequence step (which cvc5 answers
   [unknown]) in all nine (Z3 5.1.0).  So every check that depends only on the retry's
   reading holds in each draw and is checked in each, and the checks that need
   Z3 to have left a provable question undecided ask for it in some draw of at
   most [draws], stopping at the first.  How often Z3 decides within 1 ms
   depends on the host: on one EC2 host it decided the integer steps in every
   one of 64 draws in 20 runs of 20, so where no draw left one undecided those
   two are printed [UNCHECKED] rather than failed -- their premise did not
   hold, and the reading they would check is the per-draw checks' and the
   direct check's. *)
let draws = 64

let () =
  printf "Z3 version: %s
%!" Z3.Version.to_string;
  let step = parse_problem step_problem in
  (* each draw: unset asks nothing; set, no counterexample is left (a valid
     clause is decided valid by Z3 or proved by cvc5) and every question asked
     is proved *)
  let rec step_draws k unset_asked bad off_cex =
    let n0, a0, p0 = run ~retry:None step in
    let n1, a1, p1 = run ~retry:(Some 10000) step in
    let unset_asked = unset_asked || a0 > 0 || p0 > 0 in
    let bad = bad || n1 <> 0 || p1 <> a1 in
    let off_cex = off_cex || n0 > 0 in
    if (a1 >= 1 && n0 > 0) || k >= draws then (k, unset_asked, bad, off_cex, a1)
    else step_draws (k + 1) unset_asked bad off_cex
  in
  let k, unset_asked, bad, off_cex, a1 = step_draws 1 false false false in
  check "unset: nothing asked of cvc5" (not unset_asked)
    (sprintf "%d draws" k);
  check "valid clause: every question asked proved, nothing left" (not bad)
    (sprintf "%d draws" k);
  check_exercised "valid clause: undecided by Z3 and proved by cvc5 in some draw"
    ~exercised:(a1 >= 1 && off_cex) true
    (sprintf "draw %d of at most %d" k draws);
  let invalid = parse_problem invalid_problem in
  let m0, _, _ = run ~retry:None invalid in
  let m1, b1, q1 = run ~retry:(Some 10000) invalid in
  check "invalid clause: never proved, its counterexample kept"
    (q1 = 0 && m1 = m0 && m1 > 0)
    (sprintf "off %d cex; on %d cex, %d asked, %d proved" m0 m1 b1 q1);
  let valid = parse_problem valid_problem in
  (* each draw: every counterexample comes from a question cvc5 was asked and
     did not prove (a question Z3 decided is valid and gives none; cvc5 answers
     [unknown] on the sequence step), so none is a refutation *)
  let rec valid_draws k bad =
    let k1, c1, r1 = run ~retry:(Some 10000) valid in
    let bad = bad || r1 > c1 || k1 > c1 - r1 in
    if r1 >= 1 || k >= draws then (k, bad, k1, c1, r1)
    else valid_draws (k + 1) bad
  in
  let k, bad, k1, c1, r1 = valid_draws 1 false in
  check "four valid clauses: none refuted, in every draw" (not bad)
    (sprintf "%d draws; last: %d cex, %d asked, %d proved" k k1 c1 r1);
  check_exercised "four valid clauses: some proved in some draw"
    ~exercised:(r1 >= 1) true
    (sprintf "draw %d of at most %d" k draws);
  (* the clause bodies directly *)
  let y = Term.mk_var (Ident.Tvar "y") T_int.SInt in
  let z = Term.mk_var (Ident.Tvar "z") T_int.SInt in
  let ge0 t = Formula.mk_atom (T_int.mk_geq t (T_int.zero ())) in
  let valid_clause =
    Formula.mk_imply
      (Formula.and_of [ ge0 y; Formula.eq z (T_int.mk_add y (T_int.one ())) ])
      (ge0 z)
  in
  let invalid_clause =
    Formula.mk_imply (ge0 y)
      (Formula.mk_atom (T_int.mk_gt y (T_int.mk_int (Z.of_int 2))))
  in
  let pv =
    PCSatCommon.Cvc5Proof.valid_within ~site:"validation" ~ms:10000 ~id:None
      Map.Poly.empty valid_clause
  in
  let pi =
    PCSatCommon.Cvc5Proof.valid_within ~site:"validation" ~ms:10000 ~id:None
      Map.Poly.empty invalid_clause
  in
  check "direct: valid clause proved, invalid one not" (pv && not pi)
    (sprintf "valid %b invalid %b" pv pi);
  printf "%s\n" (if !failures = 0 then "OK" else sprintf "FAILED: %d" !failures);
  if !failures > 0 then exit 1
