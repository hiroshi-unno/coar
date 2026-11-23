(* The Houdini-style pre-pass in two rounds ([houdini.candidates.inclusions.second_round]):
 * round 1 without the inclusion family, round 2 with it only when round 1's
 * fixed point fails the final check.  What is held:
 *
 *   rounds (a mock round, no solver):
 *              with the switch off the round is called once, with the
 *              inclusions and the configured budget; with it on, a round-1
 *              solution or a round 1 with nothing to try / a spent budget is
 *              the outcome and no second round is called; a round-1
 *              rejected fixed point calls round 2 with the inclusions, under
 *              the round-2 budget when given and the configured one
 *              otherwise, and round 2's outcome replaces round 1's;
 *   validator (Z3 asked):
 *              on a problem whose solution is an inclusion
 *              [forall z. r[a][z] => r[b][z]], with the switch off the
 *              pre-pass answers in one round; with it on, round 1 asks
 *              exactly the questions of the pre-pass with
 *              [houdini.candidates.relation_inclusions = 0], fails, and round 2 asks
 *              exactly the questions of the switch-off pre-pass (the full
 *              candidate set plus the inclusions, not round 1's survivors)
 *              and answers; on a problem round 1 answers, one round runs
 *              and no inclusion is asked; a budget of 0 runs one round and
 *              asks nothing; and with the switch on but no inclusion quota,
 *              the questions are the switch-off ones.
 *
 * Build and run from the repository root with
 *   dune build test/houdini_round2.exe && ./_build/default/test/houdini_round2.exe *)

open Core
open Ast
open Ast.LogicOld
module HC = Houdini.Candidates

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

(* ---- the orchestration, with a mock round ---- *)

let mock ~second_round ?round_budget_ms outcomes =
  let calls = ref [] and outcomes = ref outcomes in
  let round ~inclusions ~budget_ms =
    calls := (inclusions, budget_ms) :: !calls;
    match !outcomes with
    | o :: rest ->
        outcomes := rest;
        o
    | [] -> failwith "the mock round was called too often"
  in
  let res =
    HC.rounds ~second_round ~budget_ms:(Some 30) ~round_budget_ms ~round
  in
  (res, List.rev !calls)

let calls_equal = List.equal (fun (a, b) (c, d) ->
    Bool.equal a c && Option.equal Int.equal b d)

let () =
  let res, calls = mock ~second_round:false [ `Solution 1 ] in
  check "rounds: off, one call with the inclusions and the configured budget"
    (calls_equal calls [ (true, Some 30) ]
    && Stdlib.(res = `Solution 1));
  let res, calls = mock ~second_round:false [ `Counterexamples 1; `Solution 2 ] in
  check "rounds: off, a rejected fixed point is the outcome, no second call"
    (calls_equal calls [ (true, Some 30) ] && Stdlib.(res = `Counterexamples 1));
  let res, calls = mock ~second_round:true [ `Solution 1; `Solution 2 ] in
  check "rounds: on, a round-1 solution is the outcome, no round 2"
    (calls_equal calls [ (false, Some 30) ] && Stdlib.(res = `Solution 1));
  let res, calls = mock ~second_round:true [ `Not_applicable; `Solution 2 ] in
  check "rounds: on, a spent round-1 budget (or nothing to try): no round 2"
    (calls_equal calls [ (false, Some 30) ] && Stdlib.(res = `Not_applicable));
  let res, calls =
    mock ~second_round:true [ `Counterexamples 1; `Counterexamples 2 ]
  in
  check
    "rounds: on, a rejected round-1 fixed point runs round 2 with the \
     inclusions under the configured budget, and its outcome replaces round 1's"
    (calls_equal calls [ (false, Some 30); (true, Some 30) ]
    && Stdlib.(res = `Counterexamples 2));
  let res, calls =
    mock ~second_round:true ~round_budget_ms:7
      [ `Counterexamples 1; `Not_applicable ]
  in
  check "rounds: on, round 2 under its own budget when given"
    (calls_equal calls [ (false, Some 30); (true, Some 7) ]
    && Stdlib.(res = `Not_applicable))

(* ---- the validator ---- *)

let parse_exn text =
  let file = Filename_unix.temp_file "houdini_round2" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  PCSP.Problem.to_cnf res

(* the fact gives [P r a b] exactly when [r[a]] is included in [r[b]]; with
   [goal] the inclusion itself is needed, with the trivial one [true] is a
   solution *)
let problem ~goal =
  sprintf
    {|(set-logic HORN)
(declare-fun P ((Array Int (Array Int Bool)) Int Int) Bool)
(assert (forall ((r (Array Int (Array Int Bool))) (a Int) (b Int))
  (=> (forall ((z Int)) (=> (select (select r a) z) (select (select r b) z)))
      (P r a b))))
(assert (forall ((r (Array Int (Array Int Bool))) (a Int) (b Int))
  (=> (and (P r a b) %s) false)))
(check-sat)
|}
    goal

let needs_inclusion =
  problem ~goal:"(select (select r a) 0) (not (select (select r b) 0))"

let trivial = problem ~goal:"(> a b) (< a b)"

let nce () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> Houdini_old_defaults.pin c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let run ~second ?(inclusions = 24) ?(quota = 24) ?(budget = Some 30000)
    pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config =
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
                     quantified_facts = 0;
                     relation_inclusions = inclusions;
                     inclusions =
                       {
                         h.candidates.inclusions with
                         second_round = HoudiniConfig.Switch.second_round_of ~on:second ~budget_ms:(HoudiniConfig.Switch.inclusion_round_budget_ms h);
                       };
                   };
                 quotas =
                   {
                     h.quotas with
                     inclusion = quota;
                   };
                 budget_ms = budget;
               });
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  (* the outcome's tag, the questions asked oldest first, the rounds run and
     the last round's question count *)
  V.houdini_question_log := [];
  let o =
    V.houdini_outcome (PCSP.Problem.fenv_of pcsp) (PCSP.Problem.clauses_of pcsp)
  in
  let tag =
    match o with
    | `Solution _ -> "solution"
    | `Counterexamples _ -> "counterexamples"
    | `Not_applicable -> "none"
  in
  (tag, List.rev !V.houdini_question_log, !V.houdini_last_rounds,
   !V.houdini_last_questions)

let validator ~second ?inclusions ?quota ?budget pcsp =
  (second, inclusions, quota, budget, pcsp)

let run (second, inclusions, quota, budget, pcsp) _ =
  run ~second ?inclusions ?quota ?budget pcsp

let qs_equal =
  List.equal (fun (p, a) (q, b) ->
      Ident.tvar_equal p q && String.equal (Formula.str_of a) (Formula.str_of b))

let is_inclusion (_, a) = Formula.is_forall a

let () =
  let pcsp = parse_exn needs_inclusion in
  let off_tag, off_qs, off_rounds, _ = run (validator ~second:false pcsp) pcsp in
  check "validator: off, one round with the inclusions answers"
    (String.equal off_tag "solution" && off_rounds = 1
    && List.exists off_qs ~f:is_inclusion);
  let none_tag, none_qs, _, _ =
    run (validator ~second:false ~inclusions:0 pcsp) pcsp
  in
  check "validator: without the inclusions the fixed point is rejected"
    (String.equal none_tag "counterexamples"
    && not (List.exists none_qs ~f:is_inclusion));
  let on_tag, on_qs, on_rounds, last = run (validator ~second:true pcsp) pcsp in
  let r1 = List.take on_qs (List.length on_qs - last)
  and r2 = List.drop on_qs (List.length on_qs - last) in
  check "validator: on, two rounds and round 2's solution"
    (String.equal on_tag "solution" && on_rounds = 2);
  check
    "validator: on, round 1 asks exactly the questions of the pre-pass with \
     no inclusion"
    (qs_equal r1 none_qs);
  check
    "validator: on, round 2 asks exactly the switch-off questions (the full \
     set plus the inclusions)"
    (qs_equal r2 off_qs);
  check
    "validator: round 2 asks again an atom round 1 refuted (it starts from \
     the full set, not round 1's survivors)"
    (List.exists r2 ~f:(fun q ->
         (not (is_inclusion q)) && List.mem r1 q ~equal:(fun x y -> qs_equal [x] [y])));
  let nq_tag, nq_qs, nq_rounds, _ =
    run (validator ~second:true ~quota:0 pcsp) pcsp
  in
  let off0_tag, off0_qs, _, _ = run (validator ~second:false ~quota:0 pcsp) pcsp in
  check "validator: on without an inclusion quota, the switch-off questions"
    (nq_rounds = 1 && String.equal nq_tag off0_tag && qs_equal nq_qs off0_qs);
  let b_tag, b_qs, b_rounds, _ =
    run (validator ~second:true ~budget:(Some 0) pcsp) pcsp
  in
  check "validator: a spent round-1 budget runs no round 2 and asks nothing"
    (String.equal b_tag "none" && b_rounds = 1 && List.is_empty b_qs);
  let tpcsp = parse_exn trivial in
  let t_tag, t_qs, t_rounds, _ = run (validator ~second:true tpcsp) tpcsp in
  let t0_tag, t0_qs, _, _ =
    run (validator ~second:false ~inclusions:0 tpcsp) tpcsp
  in
  check
    "validator: a problem round 1 answers runs one round, the no-inclusion \
     questions"
    (String.equal t_tag "solution" && t_rounds = 1 && String.equal t0_tag "solution"
    && qs_equal t_qs t0_qs && not (List.exists t_qs ~f:is_inclusion))

let () =
  printf "houdini_round2: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
