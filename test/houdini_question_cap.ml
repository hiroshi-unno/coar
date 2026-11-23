(* [houdini.questions.seq_question_ms]: with [houdini.questions.seq_instantiation], the
 * witness-instantiation route of one sequence-existential question of the
 * Houdini pre-pass runs under a budget of its own, and once that is spent the
 * question is left undecided.  What is held, on a problem over a sequence [s]
 * that grows by one element per step while [n] counts the steps, whose
 * declared candidates are the existential atoms
 * [exists t. len t = n /\ len s = n] (inductive, the witness being [s]
 * itself) and [exists t. len t + 1 = n] (false at the fact [s = empty,
 * n = 0]):
 *   - with the field off no question runs under a cap, and the pre-pass
 *     reports a solution;
 *   - with a generous cap questions run under it, none is cut short, and the
 *     outcome is the one with the field off;
 *   - with a cap of 0 ms every question that runs under it is cut short, and
 *     the pre-pass still solves the problem, with no existential atom (the
 *     other candidate classes give one), since a cut question keeps no atom;
 *   - with a cap of 0 ms, a problem whose goal clause is invalid ([n >= 1]
 *     after the fact at the empty sequence) is never reported solved: a cut
 *     question is never read as a proof.
 *
 * Mutation check: answering a cut question [`Unsat] instead of [`Timeout]
 * fails the cap-0 solution check (both existential atoms are then kept, the
 * false one with them, and the final check rejects that fixed point).
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/houdini_question_cap.exe && ./_build/default/test/houdini_question_cap.exe *)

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
  let file = Filename_unix.temp_file "houdini_question_cap" ".smt2" in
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

(* the printed solution of the last run that reported one *)
let last_solution = ref ""

let run ~cap pcsp =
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
               seq_plain_first_ms = None;
               seq_question_ms = cap;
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
      V.houdini_outcome
        (PCSP.Problem.fenv_of pcsp)
        (PCSP.Problem.clauses_of pcsp)
    with
    | `Solution cand ->
        last_solution := Ast.CandSol.str_of cand;
        "solution"
    | `Counterexamples _ -> "counterexamples"
    | `Not_applicable -> "not applicable"
  in
  let asked, cut = V.houdini_question_cap_counts in
  printf "  cap %s: %s, under the cap %d, cut %d\n"
    (match cap with None -> "off" | Some ms -> sprintf "%d ms" ms)
    outcome !asked !cut;
  (outcome, !asked, !cut)

(* Deterministic state controls use the real validator helpers on a fixed
 * test-only clock. No solver is run until the clock has been restored. *)
let budget_contract pcsp =
  let cfg =
    (let c = nce () in
     {
       c with
       Validation.Validator.Config.questions =
         { c.Validation.Validator.Config.questions with timeout_ms = Some 0 };
     })
  in
  let cfg =
    match
      Validation.Validator.Config.of_yojson
        (Validation.Validator.Config.to_yojson cfg)
    with
    | Ok cfg -> cfg
    | Error msg -> failwith msg
  in
  check "config parser retains zero solver timeout"
    (Option.equal Int.equal cfg.questions.timeout_ms (Some 0));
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
  let now = ref 1000. in
  let clock = !Common.Clock.time_of_day_source in
  let monotonic = Common.Clock.is_monotonic () in
  Exn.protect
    ~finally:(fun () ->
      Common.Clock.set_time_of_day_source clock;
      Common.Clock.set_monotonic monotonic)
    ~f:(fun () ->
      Common.Clock.set_monotonic false;
      Common.Clock.set_time_of_day_source (Some (fun () -> !now));
      let remaining ms =
        Option.equal Int.equal (V.houdini_remaining_ms ()) (Some ms)
      in
      let cap t ms = Option.equal Int.equal (V.cap_timeout t) (Some ms) in
      check "fresh validator has no deadline"
        (Option.is_none !V.houdini_deadline);
      check "outside a window: None remains None"
        (Option.is_none (V.cap_timeout None));
      check "outside a window: zero remains unbounded" (cap (Some 0) 0);
      check "outside a window: positive timeout unchanged" (cap (Some 250) 250);
      let asked, cut = V.houdini_question_cap_counts in
      check "outside fixed point: per-question budget is inactive"
        (Poly.equal
           (V.within_question_budget (Some 0) (fun () -> `Unsat))
           `Unsat
        && !asked = 0
        && Option.is_none !V.houdini_deadline);
      V.with_houdini_deadline ~budget_ms:(Some 1000) (fun () ->
          check "window: fixed clock gives exact remainder" (remaining 1000);
          check "window: None takes remainder" (cap None 1000);
          check "window: zero takes remainder, never unlimited"
            (cap (Some 0) 1000);
          check "window: configured quantifier-free zero is capped"
            (cap (V.timeout_for (Ast.LogicOld.Formula.mk_true ())) 1000);
          check "window: smaller positive budget kept" (cap (Some 250) 250);
          check "window: larger positive budget capped" (cap (Some 2000) 1000);
          V.with_houdini_deadline ~budget_ms:(Some 50) (fun () ->
              check "nested pre-pass shares enclosing window" (remaining 1000));
          check "nested pre-pass restores enclosing window" (remaining 1000);
          V.in_houdini_fixed_point := true;
          Exn.protect
            ~finally:(fun () -> V.in_houdini_fixed_point := false)
            ~f:(fun () ->
              ignore
                (V.within_question_budget (Some 500) (fun () ->
                     check "question narrows deadline"
                       (remaining 500 && !V.in_capped_question);
                     check "question: zero takes narrowed remainder"
                       (cap (Some 0) 500);
                     ignore
                       (V.within_question_budget (Some 200) (fun () ->
                            check "nested question narrows again"
                              (remaining 200 && !V.in_capped_question);
                            `Unsat));
                     check "nested question restores outer deadline and flag"
                       (remaining 500 && !V.in_capped_question);
                     ignore
                       (V.within_question_budget (Some 700) (fun () ->
                            check "larger nested question never widens"
                              (remaining 500);
                            `Unsat));
                     ignore
                       (V.within_question_budget None (fun () ->
                            check
                              "None question shares deadline without counting"
                              (remaining 500 && !asked = 3);
                            `Unsat));
                     `Unsat));
              check "question restores pre-pass and uncapped flag"
                (remaining 1000 && not !V.in_capped_question);
              let z =
                V.within_question_budget (Some 0) (fun () ->
                    V.stop_if_question_spent ();
                    `Unsat)
              in
              check "spent question is Timeout, never a proof"
                (Poly.equal z `Timeout);
              check "spent question restores deadline and flag"
                (remaining 1000 && (not !V.in_capped_question) && !cut = 1);
              let propagated =
                try
                  ignore
                    (V.within_question_budget (Some 100) (fun () -> raise Exit));
                  false
                with Exit -> true
              in
              check "other exception propagates and restores"
                (propagated && remaining 1000 && not !V.in_capped_question);
              ignore
                (V.within_question_budget (Some 500) (fun () ->
                     let z =
                       V.within_question_budget (Some 100) (fun () ->
                           now := 1001.;
                           V.stop_if_question_spent ();
                           `Unsat)
                     in
                     now := 1000.;
                     check "inner expiry restores outer capped question"
                       (Poly.equal z `Timeout && remaining 500
                      && !V.in_capped_question);
                     `Unsat));
              check "counter records actual narrowed questions and cuts"
                (!asked = 7 && !cut = 2)));
      check "pre-pass restores absent deadline"
        (Option.is_none !V.houdini_deadline);
      V.with_houdini_deadline ~budget_ms:(Some 0) (fun () ->
          check "expired window recognized" (V.houdini_budget_spent ());
          check "expired window: None floored at one" (cap None 1);
          check "expired window: zero floored at one" (cap (Some 0) 1);
          check "expired window: positive floored at one" (cap (Some 250) 1);
          V.stop_if_question_spent ();
          check "uncapped context does not raise question exception" true);
      let propagated =
        try
          V.with_houdini_deadline ~budget_ms:(Some 1000) (fun () -> raise Exit)
        with Exit -> true
      in
      check "pre-pass exception propagates and clears deadline"
        (propagated && Option.is_none !V.houdini_deadline);
      V.with_houdini_deadline ~budget_ms:None (fun () ->
          check "unbounded pre-pass installs no window"
            (Option.is_none !V.houdini_deadline));
      check "test leaves fixed-point and capped flags clear"
        ((not !V.in_houdini_fixed_point) && not !V.in_capped_question))

let () =
  let valid = PCSP.Problem.to_cnf @@ parse (seq_problem ~goal:"(>= n 0)") in
  budget_contract valid;
  printf "a goal the existential history atom proves\n";
  let o_off, a_off, _ = run ~cap:None valid in
  check "cap off: nothing runs under a cap" (a_off = 0);
  check "cap off: the pre-pass solves it" (String.equal o_off "solution");
  check "cap off: its solution keeps the inductive existential atom"
    (String.is_substring !last_solution ~substring:"exists");
  let o_big, a_big, c_big = run ~cap:(Some 60000) valid in
  check "generous cap: questions run under it, none cut" (a_big > 0 && c_big = 0);
  check "generous cap: the outcome is the one with the field off"
    (String.equal o_big o_off);
  let o_zero, a_zero, c_zero = run ~cap:(Some 0) valid in
  check "cap 0: every question under it is cut" (a_zero > 0 && c_zero = a_zero);
  printf "  its solution: %s\n" !last_solution;
  check "cap 0: a solution, with no existential atom (each was cut, so dropped)"
    (String.equal o_zero "solution"
    && not (String.is_substring !last_solution ~substring:"exists"));
  let invalid = PCSP.Problem.to_cnf @@ parse (seq_problem ~goal:"(>= n 1)") in
  printf "a goal that does not hold\n";
  let o_inv, a_inv, c_inv = run ~cap:(Some 0) invalid in
  check "invalid, cap 0: questions cut" (a_inv > 0 && c_inv > 0);
  check "invalid, cap 0: never a solution" (not (String.equal o_inv "solution"));
  printf "houdini_question_cap: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
