(* Does the Houdini pre-pass's memo of decided questions
 * ([houdini.questions.memo.questions]) keep the fixed point it would reach without it?
 * Inside one pre-pass a question printed exactly as one already decided gets
 * that answer without being asked.  What is held, on a problem whose fixed
 * point takes three passes, so that the fact clause's questions are asked in
 * every pass:
 *
 *   - with the field off, no question is answered from the memo;
 *   - with it on, some are, fewer questions reach the solver, and the
 *     outcome and the atoms the fixed point keeps are the ones with it off;
 *   - a second pre-pass on the same validator starts with an empty memo
 *     (the same number of answers from it as the first);
 *   - with [houdini.questions.shared_body_session] on as well, the outcome is the one
 *     without the memo.
 *
 * The shared body session is off in the first groups: it proves a valid
 * question before the memo is looked at, and every question this problem
 * repeats is valid, so with it on the memo answers nothing here.
 *
 * Mutation check: keying every question alike (one entry answers all) changes
 * the fixed point and fails the second group.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/houdini_memo.exe && ./_build/default/test/houdini_memo.exe *)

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
  let file = Filename_unix.temp_file "houdini_memo" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  PCSP.Problem.to_cnf res

let problem =
  {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
(set-info :candidates (P ((x Int) (y Int)) ((= y 0) (>= x 0) (= x 0) (<= x 1) (<= x 2) (<= y x))))
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (P x y))))
(assert (forall ((x Int) (y Int)) (=> (P x y) (P (+ x 1) y))))
(assert (forall ((x Int) (y Int)) (=> (P x y) (and (= y 0) (>= x 0)))))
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

(* [session] is [houdini.questions.shared_body_session], off unless asked: it proves a
   valid question against the clause's body before the memo is consulted, and
   every question this problem repeats is valid, so with it on the memo has
   nothing left to answer here and the switch could not be seen *)
let config ?(session = false) ~memo () =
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
             memo =
               {
                 h.questions.memo with
                 questions = memo;
               };
             shared_body_session = session;
           };
       });
  }

(* the outcome, the kept atoms (printed), the questions asked by the fixed
   point and the memo's answers, for two pre-passes in a row *)
let run ?session ~memo pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = config ?session ~memo ()
      end)
      (struct
        let problem = pcsp
      end)
  in
  let once () =
    let before = !V.houdini_memo_hits in
    let outcome =
      match
        V.houdini_outcome (PCSP.Problem.fenv_of pcsp)
          (PCSP.Problem.clauses_of pcsp)
      with
      | `Solution sol ->
          "solution "
          ^ String.concat ~sep:"; "
              (List.sort ~compare:String.compare
                 (List.map (Set.to_list (snd sol)) ~f:(fun (_, t) ->
                      Ast.Logic.ExtTerm.str_of t)))
      | `Counterexamples _ -> "counterexamples"
      | `Not_applicable -> "not applicable"
    in
    (outcome, !V.houdini_last_questions, !V.houdini_memo_hits - before)
  in
  let o1, q1, h1 = once () in
  let o2, q2, h2 = once () in
  printf "  memo %b: %s; questions %d, from the memo %d; again %d, %d\n" memo o1
    q1 h1 q2 h2;
  (o1, q1, h1, o2, h2)

let () =
  let pcsp = parse problem in
  let o_off, q_off, h_off, _, _ = run ~memo:false pcsp in
  let o_on, q_on, h_on, o_on2, h_on2 = run ~memo:true pcsp in
  let o_ses, _, _, _, _ = run ~session:true ~memo:true pcsp in
  let o_ses_off, _, _, _, _ = run ~session:true ~memo:false pcsp in
  check "off: nothing from the memo" (h_off = 0);
  check "on: some questions answered from the memo" (h_on > 0);
  check "on: the same outcome and fixed point" (String.equal o_on o_off);
  check "on: the fixed point is the solution"
    (String.is_prefix o_on ~prefix:"solution");
  check "on: the pre-pass counts its questions as before" (q_on = q_off);
  check "on: a second pre-pass starts afresh"
    (h_on2 = h_on && String.equal o_on2 o_on);
  check "on, with the shared body session: the outcome without the memo"
    (String.equal o_ses o_ses_off && String.equal o_ses o_off);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
