(* Does deciding the Houdini pre-pass's questions against a clause body held
 * once in one solver ([houdini.questions.shared_body_session]) keep the fixed point?
 *
 * Per clause and pass the body's negation is asserted once, the conjuncts the
 * solver may not return from set aside; each candidate head's negation is
 * then checked against it in a scope: [unsat] proves the question, a model
 * that every conjunct set aside holds under refutes it, anything else asks
 * the question as before.  The contract checked here:
 *   1. on random integer problems (nothing set aside), the kept atoms are those
 *      of the fixed point with the switch off, and some question is proved by
 *      the held body (or the switch did nothing);
 *   2. on problems whose step clause carries a premise quantified over
 *      sequences (set aside), the same, and some question is decided there;
 *   3. with the switch off, nothing is decided by the held body.
 * Every comparison is made with [houdini.questions.drop_by_model] on and off, and with
 * [houdini.questions.atom_countermodel_drops] on (the refutations' models are judged
 * against the atoms still to be asked).
 *
 *   dune build test/houdini_shared_body.exe && ./_build/default/test/houdini_shared_body.exe *)

open Core
open Ast

let failures = ref 0

let check name ok =
  printf "%s %s\n%!" (if ok then "ok" else "FAILED") name;
  if not ok then incr failures

let parse text =
  let file = Filename_unix.temp_file "houdini_shared_body" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

let lit k = if k < 0 then sprintf "(- %d)" (-k) else string_of_int k

(* candidates over [x] and [y] for [P]; many of them are refuted by the same
   reachable state, which is where a reused countermodel saves questions *)
let random_atoms r k =
  String.concat ~sep:" "
    (List.init k ~f:(fun _ ->
         match Random.int 6 with
         | 0 -> sprintf "(<= x %s)" (lit (r (-3) 8))
         | 1 -> sprintf "(>= y %s)" (lit (r (-3) 8))
         | 2 -> sprintf "(<= (+ x y) %s)" (lit (r (-2) 12))
         | 3 -> sprintf "(>= (- x y) %s)" (lit (r (-6) 6))
         | 4 -> sprintf "(= x %s)" (lit (r 0 4))
         | _ -> sprintf "(not (= y %s))" (lit (r 0 6))))

(* [premise] is conjoined to the step clause's body: [""] for an
   integer problem; a universal over sequences makes the step's questions ones
   the solver may not return from *)
let problem ~premise =
  let r lo hi = lo + Random.int (hi - lo + 1) in
  let b0 = r (-2) 2 in
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
(set-info :candidates (P ((x Int) (y Int)) (%s)))
(assert (forall ((x Int) (y Int)) (=> (and (= x %s) (<= %s y) (<= y %s)) (P x y))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (< x %d) %s) (P (+ x %d) (+ y %s)))))
(assert (forall ((x Int) (y Int)) (=> (P x y) (>= (+ x 10) 0))))
(check-sat)
|}
    (random_atoms r (6 + Random.int 14))
    (lit (r 0 2)) (lit b0)
    (lit (b0 + r 0 3))
    (r 1 6) premise (r 1 2)
    (lit (r (-1) 2))

let nce () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> Houdini_old_defaults.pin c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let base = lazy (nce ())

let config ~shared ~by_model =
  {
    (Lazy.force base) with
    Validation.Validator.Config.houdini_extracted_qualifiers = None;
    Validation.Validator.Config.houdini =
      (let h = (Lazy.force base).Validation.Validator.Config.houdini in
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
             atom_countermodel_drops = true;
             shared_body_session = shared;
             fixed_point_verdict_only = true;
             weaken_unreturnable = true;
             drop_by_model = HoudiniConfig.Switch.drop_by_model_of ~on:by_model ~solver_ms:(HoudiniConfig.Switch.drop_by_model_solver_ms h) ~quantified_aside:(HoudiniConfig.Switch.drop_by_model_quantified_aside h) ~batch_ms:(HoudiniConfig.Switch.drop_by_model_batch_ms h) ~conjunction_ms:(HoudiniConfig.Switch.drop_by_model_conjunction_ms h) ~conjunction_plain_first_ms:(HoudiniConfig.Switch.conjunction_plain_first_ms h);
           };
       });
    Validation.Validator.Config.questions =
      (let c = Lazy.force base in
       let q = c.Validation.Validator.Config.questions in
       {
         q with
         timeout_ms = Some 5000;
       });
  }

(* the kept atoms per unknown as printed strings, the questions asked, and the
   atoms dropped by a reused countermodel *)
let run ~shared ~by_model pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = config ~shared ~by_model
      end)
      (struct
        let problem = pcsp
      end)
  in
  let fp =
    V.houdini_fixed_point (PCSP.Problem.fenv_of pcsp)
      (PCSP.Problem.clauses_of pcsp)
  in
  let kept =
    Option.map fp ~f:(fun cand ->
        List.map (Map.Poly.to_alist (CandSol.to_subst cand)) ~f:(fun (p, t) ->
            (Ident.name_of_tvar p, Logic.ExtTerm.str_of t)))
  in
  ( kept,
    !V.houdini_shared_body_proofs,
    !V.houdini_shared_body_refutations )

let part name ~premise ~n =
  List.iter [ false; true ] ~f:(fun by_model ->
      let same = ref 0 and differ = ref 0 in
      let proved = ref 0 and refuted = ref 0 and off_decided = ref 0 in
      for i = 1 to n do
        let text = problem ~premise in
        let pcsp = PCSP.Problem.to_cnf @@ parse text in
        let k_off, p_off, r_off = run ~shared:false ~by_model pcsp in
        let k_on, p_on, r_on = run ~shared:true ~by_model pcsp in
        off_decided := !off_decided + p_off + r_off;
        proved := !proved + p_on;
        refuted := !refuted + r_on;
        if Stdlib.( = ) k_off k_on then incr same
        else (
          incr differ;
          printf "differ on problem %d:\n%s\n" i text)
      done;
      let tag = sprintf "%s (drop_by_model %b)" name by_model in
      printf
        "%s: %d the same, %d differ; %d questions proved and %d refuted by \
         the held body\n%!"
        tag !same !differ !proved !refuted;
      check (tag ^ ": the same fixed point with the switch on and off")
        (!differ = 0);
      check (tag ^ ": some question decided by the held body")
        (!proved + !refuted > 0);
      check (tag ^ ": nothing decided by the held body with the switch off")
        (!off_decided = 0))

let () =
  Random.init 20261008;
  part "integer problems" ~premise:"" ~n:30;
  (* [x <= 1] stated over sequences in the step's body: the questions about
     the step are refused in process; the rest's model is checked against the
     law in a copy, and where it puts [x] above 1 the whole question is asked
     in a forked copy, which judges the atoms itself *)
  part "sequence premise" ~n:8
    ~premise:"(forall ((s (Seq Int))) (>= (+ (seq.len s) 1) x))";
  if !failures = 0 then printf "all ok\n" else exit 1
