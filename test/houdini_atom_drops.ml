(* Does reusing one atom's countermodel in the Houdini pre-pass's fixed point
 * ([houdini.questions.atom_countermodel_drops]) keep the fixed point and cut its
 * questions?
 *
 * The switch judges, after an atom's own question is refuted, the atoms of the
 * same clause still to be asked in the pass against that countermodel, and
 * drops those it makes false.  The contract checked here:
 *   1. on random integer problems (questions answered in this process by a
 *      plain solver check, the model judged here), the kept atoms are those of
 *      the fixed point with the switch off; without [houdini.questions.drop_by_model],
 *      whose countermodels vary between two runs in one process, the
 *      questions are never more, each drop saves exactly one, and some
 *      problem must take fewer, or the switch did nothing;
 *   2. on problems whose clauses carry a premise quantified over sequences (a
 *      question the solver may not return from, asked in a forked copy that
 *      sends back only a verdict, the model judged in the copy), the same,
 *      with the drops counted by the validator's own counter;
 *   3. with the switch off, no atom is dropped by a reused model.
 * The fixed point is compared with [houdini.questions.drop_by_model] on and off alike.
 *
 *   dune build test/houdini_atom_drops.exe && ./_build/default/test/houdini_atom_drops.exe *)

open Core
open Ast

let failures = ref 0

let check name ok =
  printf "%s %s\n%!" (if ok then "ok" else "FAILED") name;
  if not ok then incr failures

let parse text =
  let file = Filename_unix.temp_file "houdini_atom_drops" ".smt2" in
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

let config ~drops ~by_model =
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
             atom_countermodel_drops = drops;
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
let run ~drops ~by_model pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = config ~drops ~by_model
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
  (kept, !V.houdini_last_questions, !V.houdini_atom_model_drops)

let part name ~premise ~n =
  List.iter [ false; true ] ~f:(fun by_model ->
      let same = ref 0 and differ = ref 0 and more = ref 0 and fewer = ref 0 in
      let q_off = ref 0 and q_on = ref 0 and dropped = ref 0 in
      let off_drops = ref 0 in
      for i = 1 to n do
        let text = problem ~premise in
        let pcsp = PCSP.Problem.to_cnf @@ parse text in
        let k_off, n_off, d_off = run ~drops:false ~by_model pcsp in
        let k_on, n_on, d_on = run ~drops:true ~by_model pcsp in
        off_drops := !off_drops + d_off;
        dropped := !dropped + d_on;
        q_off := !q_off + n_off;
        q_on := !q_on + n_on;
        if n_on > n_off then incr more;
        if n_on < n_off then incr fewer;
        if Stdlib.( = ) k_off k_on then incr same
        else (
          incr differ;
          printf "differ on problem %d:\n%s\n" i text)
      done;
      let tag = sprintf "%s (drop_by_model %b)" name by_model in
      printf
        "%s: %d the same, %d differ; questions off %d, on %d; %d problems \
         fewer, %d more; %d atoms dropped by a reused model\n%!"
        tag !same !differ !q_off !q_on !fewer !more !dropped;
      check (tag ^ ": the same fixed point with the switch on and off")
        (!differ = 0);
      (* with [houdini.questions.drop_by_model] the conjunction questions' countermodels
         are whatever the pooled solver returns, which differs between two
         runs in one process, so the question counts are compared only
         without it: there every question is one atom's and a drop saves
         exactly one *)
      if not by_model then (
        check (tag ^ ": never more questions with the switch on") (!more = 0);
        check (tag ^ ": some problem takes fewer questions") (!fewer > 0);
        check (tag ^ ": each drop saves one question")
          (!q_off - !q_on = !dropped));
      check (tag ^ ": nothing dropped by a reused model with the switch off")
        (!off_drops = 0))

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
