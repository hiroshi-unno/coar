(* Does the Houdini pre-pass's conjunction question ([houdini.questions.drop_by_model],
 * [Houdini.ByModel]) keep its contract?  Before the
 * per-atom questions of a (clause, head) pair, the conjunction of the held
 * atoms is asked once; a proof keeps them all, and a countermodel drops the
 * atoms it makes false.  Held here:
 *
 *   1. [judge]: on random ground instances of linear atoms under a random
 *      integer model, it decides every quantifier-free atom, and its answer
 *      is the atom's value in the model (asked of Z3 with the model's values
 *      as equations); on a quantified atom it is either undecided or right;
 *      an equation between two elements of an uninterpreted sort's model is
 *      decided by name.  [judge_by_solver] (Z3 asked of the instance and of
 *      its negation) decides the quantified atom too, rightly, and leaves an
 *      atom open on a variable the model leaves out undecided.
 *   1c. [judge] on quantifiers whose integer variable meets range guards
 *      (linear comparisons with a numeral once the model is substituted)
 *      beside reads of a store chain: every such atom decided, as Z3 does.
 *   2. [run], on an abstract clause (a finite set of worlds satisfying its
 *      body, each atom true or false in each, the judge allowed to leave any
 *      atom undecided, the question allowed to come back undecided, some
 *      atoms set aside from every conjunction from the start): every
 *      atom it proves has a valid per-atom question, every atom it drops has
 *      one refuted by the very model that dropped it, the two are disjoint,
 *      and keeping the proved ones, dropping the dropped ones and asking the
 *      rest one by one keeps exactly the atoms the per-atom questions alone
 *      keep.
 *   3. The whole fixed point, on random two-clause integer problems with
 *      declared candidate atoms (a fact and a step clause, and a second
 *      unknown fed by the first): the same with the switch on and off, every
 *      question deciding, and also with [houdini.questions.drop_by_model.solver_ms] and
 *      [houdini.questions.drop_by_model.quantified_aside];
 *      the number of questions of each is printed.
 *   4. On a sequence problem whose invariant has an existential over the
 *      loop's history, with [houdini.questions.seq_instantiation]: per-atom questions
 *      that build no refuter and run in a killed copy
 *      ([houdini.questions.atom_questions_prove_only]) give the outcome they give
 *      without it, also beside the conjunction question and with quantified
 *      atoms set aside from it; and a 0 ms [houdini.questions.seq_question_ms] drops the
 *      existential, which a killed copy never proves, unless the conjunction
 *      question that proves it is given its own budget
 *      ([houdini.questions.drop_by_model.conjunction_ms]); and judging the undecided
 *      atoms of each countermodel in one copy ([houdini.questions.drop_by_model.batch_ms])
 *      gives the same outcome.
 *
 *   5. [Evaluator.simplify_with_leaf_cache] ([houdini.questions.simplify_shared_once])
 *      gives the question [Evaluator.simplify] gives, on random disjunctions
 *      whose shared parts' leaves come from a cache.
 *   6. On the random problems of part 3, [houdini.questions.simplify_shared_once]
 *      asks the same questions in the same order, and
 *      [houdini.questions.memo.before_simplify] asks the same distinct questions and
 *      fewer in all, both with the same fixed point (the question lists are
 *      compared with [houdini.questions.atom_countermodel_drops] off, since
 *      with it on they depend on Z3's choice of countermodel; the fixed
 *      points are compared with it on as well).
 *
 *   7. [houdini.questions.mode] [Switch], [Dovetail] and [Race] give the
 *      outcome [Plain_first] gives on two sequence problems, each with a
 *      question the route proves; on an invalid sequence-existential
 *      question under a Z3 resource limit of one unit, which neither search
 *      can decide, [Switch] and [Dovetail] answer [`Timeout] (load-independent:
 *      both failures are counts, not clocks); [ForkedQuery.race] returns the decisive
 *      copy's value at once, killing the other (none left alive), and none
 *      when nothing decisive comes within its budget.
 *
 *   8. With [houdini.final_check.goals_only], the pre-pass's outcome is the
 *      one without it on a problem whose goal holds and two whose goal does
 *      not (an invalid goal is never reported solved), and on one whose
 *      goal reads an unknown the pre-pass holds no atom for (its candidate
 *      [true] violates the goal, which is still checked).
 *   9. [ByModel.merge_universals] ([houdini.questions.merge_universal_heads]):
 *      on random lists of quantifier-free atoms and universals over one or
 *      two bound integers, the merged conjunction is equivalent to the
 *      original (both directions asked of Z3), the atoms it does not merge
 *      come back physically, in order; two universals over one integer
 *      become one in the first one's place, a member in which the group's
 *      bound name is free is not merged (its renaming would capture it), and
 *      universals over different bound sort lists are not merged.
 *
 * Mutations, each failing a check: [judge] deciding an equation of two
 * distinct model elements as true (part 1); [judge_by_solver] reading the
 * negation's [`Unsat] as [`False] (part 1); [run] putting the atoms it sets
 * aside into the dropped ones (part 2); [run] dropping the atoms set aside
 * that a model judges [`True] rather than [`False] (part 2).  [run] dropping
 * the held atoms judged [`True] rather than [`False] makes part 2 loop.
 * Answering a killed prove-only question [`Unsat] (part 4); giving the
 * conjunction question [houdini.questions.seq_question_ms] in place of its own budget
 * (part 4); the batch judge's verdicts inverted (part 4); the conjunction
 * plain question's budget ignored (part 4b); a route that is not a proof
 * read as a refutation, an undecided outcome of [Switch] or [Dovetail] read
 * as a refutation, the dovetail's route slice skipped, the race's loser
 * left unkilled (part 7); the final check skipping the goal clauses too
 * (part 8); [merge_universals] dropping the free-variable test, or merging
 * across bound sort lists (part 9).
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/houdini_drop_by_model.exe && ./_build/default/test/houdini_drop_by_model.exe *)

open Core
open Ast
open Ast.LogicOld
module HBM = Houdini.ByModel

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

(* ---- part 1: judge ---- *)

let xs = [ "x"; "y"; "z" ]
let var n = Term.mk_var (Ident.Tvar n) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)

let random_atom () =
  let c () = Random.int 7 - 3 in
  let lhs =
    List.fold xs ~init:(int 0) ~f:(fun acc n ->
        T_int.mk_add acc (T_int.mk_mul (int (c ())) (var n)))
  in
  let k = int (Random.int 11 - 5) in
  match Random.int 4 with
  | 0 -> Formula.leq lhs k
  | 1 -> Formula.eq lhs k
  | 2 -> Formula.neq lhs k
  | _ -> Formula.mk_neg (Formula.leq k lhs)

(* [exists k. x = 2 k], which the simplifier is not asked to decide *)
let even_atom n =
  let k = Ident.Tvar "k" in
  Formula.mk_exists
    [ (k, T_int.SInt) ]
    (Formula.eq (var n) (T_int.mk_mul (int 2) (Term.mk_var k T_int.SInt)))

let z3_value model_eqs phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None Map.Poly.empty
      (phi :: model_eqs)
  with
  | `Sat _ -> Some true
  | `Unsat -> Some false
  | _ -> None

let part1 () =
  let agree = ref 0 and disagree = ref 0 and undecided_qf = ref 0 in
  let q_right = ref 0 and q_wrong = ref 0 and q_undecided = ref 0 in
  for _ = 1 to 200 do
    let values = List.map xs ~f:(fun n -> (n, Random.int 13 - 6)) in
    let model : model =
      List.map values ~f:(fun (n, v) ->
          ((Ident.Tvar n, T_int.SInt), Some (int v)))
    in
    let eqs = List.map values ~f:(fun (n, v) -> Formula.eq (var n) (int v)) in
    let phi = random_atom () in
    (match (HBM.judge model phi, z3_value eqs phi) with
    | `True, Some true | `False, Some false -> incr agree
    | `Undecided, _ -> incr undecided_qf
    | _ -> incr disagree);
    let q = even_atom "x" in
    match (HBM.judge model q, z3_value eqs q) with
    | `True, Some true | `False, Some false -> incr q_right
    | `Undecided, _ -> incr q_undecided
    | _ -> incr q_wrong
  done;
  printf
    "judge: quantifier-free %d agree, %d disagree, %d undecided; quantified %d \
     right, %d wrong, %d undecided\n"
    !agree !disagree !undecided_qf !q_right !q_wrong !q_undecided;
  check "judge: every quantifier-free atom decided" (!undecided_qf = 0);
  check "judge: agrees with Z3 on every decided atom" (!disagree = 0);
  check "judge: never wrong on a quantified atom" (!q_wrong = 0);
  (* [judge_by_solver], with Z3 as the solver: the same on quantifier-free
     atoms, and it decides the quantified atom, rightly *)
  let sat phi =
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None Map.Poly.empty
        [ phi ]
    with
    | `Unsat -> `Unsat
    | `Sat _ -> `Sat
    | _ -> `Unknown
  in
  let s_right = ref 0 and s_wrong = ref 0 and s_undecided = ref 0 in
  for _ = 1 to 100 do
    let values = List.map xs ~f:(fun n -> (n, Random.int 13 - 6)) in
    let model : model =
      List.map values ~f:(fun (n, v) ->
          ((Ident.Tvar n, T_int.SInt), Some (int v)))
    in
    let eqs = List.map values ~f:(fun (n, v) -> Formula.eq (var n) (int v)) in
    List.iter [ random_atom (); even_atom "x"; even_atom "y" ] ~f:(fun phi ->
        match (HBM.judge_by_solver ~sat model phi, z3_value eqs phi) with
        | `True, Some true | `False, Some false -> incr s_right
        | `Undecided, _ -> incr s_undecided
        | _ -> incr s_wrong)
  done;
  printf "judge_by_solver: %d right, %d wrong, %d undecided\n" !s_right !s_wrong
    !s_undecided;
  check "judge_by_solver: decides every atom, quantified ones included"
    (!s_undecided = 0);
  check "judge_by_solver: never wrong" (!s_wrong = 0);
  (* a model that leaves [y] out: an atom true for every [y] is decided, one
     that depends on [y] is not *)
  let partial : model = [ ((Ident.Tvar "x", T_int.SInt), Some (int 3)) ] in
  check "judge_by_solver: x = 3 \\/ y = y is true without y"
    (Stdlib.( = )
       (HBM.judge_by_solver ~sat partial
          (Formula.mk_or (Formula.eq (var "x") (int 4))
             (Formula.leq (var "y") (T_int.mk_add (var "y") (int 1)))))
       `True);
  check "judge_by_solver: x <= y is undecided without y"
    (Stdlib.( = ) (HBM.judge_by_solver ~sat partial (Formula.leq (var "x") (var "y")))
       `Undecided);
  (* an uninterpreted sort's model elements *)
  let us = T_dt.SUS ("U", []) in
  let e n = Term.mk_var (Ident.Tvar n) us in
  let model : model =
    [
      ((Ident.Tvar "a", us), Some (e "U!val!0"));
      ((Ident.Tvar "b", us), Some (e "U!val!1"));
      ((Ident.Tvar "c", us), Some (e "U!val!0"));
    ]
  in
  let ua = e "a" and ub = e "b" and uc = e "c" in
  check "judge: distinct elements are unequal"
    (Stdlib.( = ) (HBM.judge model (Formula.eq ua ub)) `False);
  check "judge: distinct elements, disequation true"
    (Stdlib.( = ) (HBM.judge model (Formula.neq ua ub)) `True);
  check "judge: the same element is equal"
    (Stdlib.( = ) (HBM.judge model (Formula.eq ua uc)) `True);
  check "judge: a variable the model leaves out is undecided"
    (Stdlib.( = ) (HBM.judge model (Formula.eq ua (e "d"))) `Undecided)

(* ---- part 1c: quantifiers over a model's arrays with range guards ---- *)

(* [judge] on [forall]/[exists] atoms whose integer variable meets linear
   comparisons (range guards) as well as reads of a store chain, under a
   model that gives the array as a chain over a constant and the bound
   [n] a numeral: every atom is decided, and the value is Z3's *)
let part1c () =
  let int_s = T_int.SInt in
  let arr_s = T_array.mk_array_sort int_s int_s in
  let a = Term.mk_var (Ident.Tvar "a") arr_s in
  let n = var "n" in
  let z = Ident.Tvar "z" in
  let zt = Term.mk_var z int_s in
  let rd = T_array.mk_select int_s int_s a zt in
  let right = ref 0 and wrong = ref 0 and undecided = ref 0 and noz3 = ref 0 in
  for _ = 1 to 300 do
    let chain =
      List.fold
        (List.init (Random.int 4) ~f:(fun _ -> (Random.int 10 - 3, Random.int 2)))
        ~init:(T_array.mk_const_array int_s int_s (int (Random.int 2)))
        ~f:(fun acc (i, v) -> T_array.mk_store int_s int_s acc (int i) (int v))
    in
    let nv = Random.int 9 - 2 in
    let model : model =
      [
        ((Ident.Tvar "a", arr_s), Some chain);
        ((Ident.Tvar "n", int_s), Some (int nv));
      ]
    in
    let eqs = [ Formula.eq a chain; Formula.eq n (int nv) ] in
    let v = int (Random.int 2) in
    let lo = int (Random.int 7 - 3) in
    let k = Random.int 3 + 1 in
    let phi =
      match Random.int 5 with
      | 0 ->
          Formula.mk_forall [ (z, int_s) ]
            (Formula.mk_imply
               (Formula.and_of [ Formula.leq lo zt; Formula.lt zt n ])
               (Formula.eq rd v))
      | 1 ->
          Formula.mk_exists [ (z, int_s) ]
            (Formula.and_of
               [
                 Formula.geq zt lo;
                 Formula.leq (T_int.mk_mul (int k) zt) (T_int.mk_add n (int 2));
                 Formula.neq rd v;
               ])
      | 2 ->
          Formula.mk_forall [ (z, int_s) ]
            (Formula.or_of
               [
                 Formula.eq rd v;
                 Formula.geq (T_int.mk_add zt (T_int.mk_mul (int (-1)) n)) (int 0);
                 Formula.geq (T_int.mk_mul (int (-1)) zt) (int 0);
               ])
      | 3 ->
          Formula.mk_exists [ (z, int_s) ]
            (Formula.and_of
               [
                 Formula.gt (int 1) (T_int.mk_sub zt n);
                 Formula.gt (int 0) (T_int.mk_neg zt);
                 Formula.neq (T_int.mk_sub (int 1) rd) (int 0);
               ])
      | _ ->
          Formula.mk_forall [ (z, int_s) ]
            (Formula.or_of
               [
                 Formula.neq (T_int.mk_mul (int k) zt) (T_int.mk_add n lo);
                 Formula.eq rd v;
               ])
    in
    match (HBM.judge model phi, z3_value eqs phi) with
    | _, None -> incr noz3
    | `True, Some true | `False, Some false -> incr right
    | `Undecided, _ -> incr undecided
    | _ -> incr wrong
  done;
  printf "judge, range-guarded quantifiers: %d right, %d wrong, %d undecided, %d not decided by Z3\n"
    !right !wrong !undecided !noz3;
  check "judge: range-guarded quantifier over a chain decided" (!undecided = 0);
  check "judge: range-guarded quantifier agrees with Z3" (!wrong = 0 && !right > 0);
  (* a comparison of two bound variables stays off the shape *)
  let w = Ident.Tvar "w" in
  let two =
    Formula.mk_forall [ (z, int_s); (w, int_s) ]
      (Formula.or_of [ Formula.leq zt (Term.mk_var w int_s); Formula.eq rd (int 0) ])
  in
  let model : model =
    [ ((Ident.Tvar "a", arr_s), Some (T_array.mk_const_array int_s int_s (int 1))) ]
  in
  (* false: [z = w + 1] falsifies it *)
  check "judge: a comparison of two bound variables is never judged true"
    (not (Stdlib.( = ) (HBM.judge model two) `True))

(* ---- part 2: run on an abstract clause ---- *)

let part2 () =
  let violations = ref 0 and trials = ref 0 and asks = ref 0 in
  for _ = 1 to 3000 do
    incr trials;
    let n = 2 + Random.int 9 and m = 1 + Random.int 6 in
    (* worlds.(w).(a): atom [a] in world [w], a world of the clause's body *)
    let worlds =
      Array.init m ~f:(fun _ -> Array.init n ~f:(fun _ -> Random.int 4 > 0))
    in
    let valid a = Array.for_all worlds ~f:(fun w -> w.(a)) in
    (* which (world, atom) values the judge cannot read *)
    let opaque =
      Array.init m ~f:(fun _ -> Array.init n ~f:(fun _ -> Random.int 5 = 0))
    in
    let undecided_rate = Random.int 4 in
    let model_of = Hashtbl.Poly.create () in
    let ask held =
      incr asks;
      if Random.int 10 < undecided_rate then `Undecided
      else
        let bad =
          List.filter (List.init m ~f:Fn.id) ~f:(fun w ->
              List.exists held ~f:(fun a -> not worlds.(w).(a)))
        in
        match bad with
        | [] -> `Proved
        | _ -> `Refuted (List.nth_exn bad (Random.int (List.length bad)))
    in
    let judge w a =
      if opaque.(w).(a) then `Undecided
      else if worlds.(w).(a) then `True
      else `False
    in
    let atoms = List.init n ~f:Fn.id in
    (* in a third of the clauses, some atoms are never put in a conjunction *)
    let aside, held =
      if Random.int 3 = 0 then List.partition_tf atoms ~f:(fun _ -> Random.bool ())
      else ([], atoms)
    in
    let proved, dropped =
      HBM.run ~aside ~stop:(fun () -> false) ~ask
        ~judge:(fun w a ->
          let r = judge w a in
          if Stdlib.( = ) r `False then Hashtbl.set model_of ~key:a ~data:w;
          r)
        held
    in
    let fails =
      List.exists proved ~f:(fun a -> not (valid a))
      || List.exists proved ~f:(List.mem aside ~equal:Int.equal)
      || List.exists dropped ~f:(fun a ->
             match Hashtbl.find model_of a with
             | Some w -> worlds.(w).(a)
             | None -> true)
      || List.exists proved ~f:(List.mem dropped ~equal:Int.equal)
      ||
      let kept =
        List.filter atoms ~f:(fun a ->
            List.mem proved a ~equal:Int.equal
            || ((not (List.mem dropped a ~equal:Int.equal)) && valid a))
      in
      not (List.equal Int.equal kept (List.filter atoms ~f:valid))
    in
    if fails then incr violations
  done;
  printf "run: %d abstract clauses, %d conjunction questions, %d violations\n"
    !trials !asks !violations;
  check "run: proved valid, dropped refuted by their model, same kept set"
    (!violations = 0)

(* ---- part 3: the whole fixed point ---- *)

let parse text =
  let file = Filename_unix.temp_file "houdini_drop_by_model" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  res

let random_problem () =
  let r lo hi = lo + Random.int (hi - lo + 1) in
  let lit k = if k < 0 then sprintf "(- %d)" (-k) else string_of_int k in
  let atom () =
    match Random.int 5 with
    | 0 -> sprintf "(<= x %s)" (lit (r (-3) 8))
    | 1 -> sprintf "(>= y %s)" (lit (r (-3) 8))
    | 2 -> sprintf "(<= (+ x y) %s)" (lit (r (-2) 12))
    | 3 -> sprintf "(>= (- x y) %s)" (lit (r (-6) 6))
    | _ -> sprintf "(= x %s)" (lit (r 0 4))
  in
  let atoms k = String.concat ~sep:" " (List.init k ~f:(fun _ -> atom ())) in
  let qatoms k =
    String.concat ~sep:" "
      (List.init k ~f:(fun _ ->
           match Random.int 3 with
           | 0 -> sprintf "(<= u %s)" (lit (r (-2) 10))
           | 1 -> sprintf "(>= u %s)" (lit (r (-2) 4))
           | _ -> sprintf "(= u %s)" (lit (r 0 3))))
  in
  let b0 = r (-2) 2 in
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
(declare-fun Q (Int) Bool)
(set-info :candidates (P ((x Int) (y Int)) (%s)))
(set-info :candidates (Q ((u Int)) (%s)))
(assert (forall ((x Int) (y Int)) (=> (and (= x %s) (<= %s y) (<= y %s)) (P x y))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (< x %d)) (P (+ x %d) (+ y %s)))))
(assert (forall ((x Int) (y Int)) (=> (P x y) (Q (+ x y)))))
(check-sat)
|}
    (atoms (2 + Random.int 10))
    (qatoms (1 + Random.int 5))
    (lit (r 0 2)) (lit b0)
    (lit (b0 + r 0 3))
    (r 1 6) (r 0 2)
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

let config ?(shared = false) ?(rawmemo = false) ?body ?cm_drops ~drop ~solver () =
  let b = Lazy.force base in
  {
    b with
    Validation.Validator.Config.houdini_extracted_qualifiers = None;
    Validation.Validator.Config.houdini =
      (let h = (b).Validation.Validator.Config.houdini in
       {
         h with
         questions =
           {
             h.questions with
             shared_body_session = Option.value body ~default:h.questions.shared_body_session;
             simplify_shared_once = shared;
             atom_countermodel_drops =
               Option.value cm_drops ~default:h.questions.atom_countermodel_drops;
             memo =
               {
                 h.questions.memo with
                 before_simplify = rawmemo;
               };
             drop_by_model = HoudiniConfig.Switch.drop_by_model_of ~on:drop ~solver_ms:(if solver then Some 2000 else None) ~quantified_aside:solver ~batch_ms:(HoudiniConfig.Switch.drop_by_model_batch_ms h) ~conjunction_ms:(HoudiniConfig.Switch.drop_by_model_conjunction_ms h) ~conjunction_plain_first_ms:(HoudiniConfig.Switch.conjunction_plain_first_ms h);
           };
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
       });
    Validation.Validator.Config.questions =
      (let c = b in
       let q = c.Validation.Validator.Config.questions in
       {
         q with
         timeout_ms = Some 5000;
       });
  }

(* the fixed point's kept atoms per unknown, as printed strings, and the
   number of questions asked *)
let run ?shared ?rawmemo ?body ?cm_drops ?(solver = false) ~drop pcsp =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config = config ?shared ?rawmemo ?body ?cm_drops ~drop ~solver ()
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
  (kept, !V.houdini_last_questions)

let part3 () =
  let same = ref 0 and differ = ref 0 and q_off = ref 0 and q_on = ref 0 in
  let nontrivial = ref 0 and q_sv = ref 0 in
  for i = 1 to 40 do
    let text = random_problem () in
    let pcsp = PCSP.Problem.to_cnf @@ parse text in
    let k_off, n_off = run ~drop:false pcsp in
    let k_on, n_on = run ~drop:true pcsp in
    let k_sv, n_sv = run ~solver:true ~drop:true pcsp in
    q_sv := !q_sv + n_sv;
    q_off := !q_off + n_off;
    q_on := !q_on + n_on;
    (match k_off with
    | Some k
      when List.exists k ~f:(fun (_, d) ->
               not (String.is_suffix d ~suffix:"true")) ->
        incr nontrivial
    | _ -> ());
    if Stdlib.( = ) k_off k_on && Stdlib.( = ) k_off k_sv then incr same
    else (
      incr differ;
      printf "differ on problem %d:\n%s\n" i text)
  done;
  printf
    "fixed point: %d problems the same, %d differ, %d keeping an atom; \
     questions off %d, on %d, on with the solver judge %d\n"
    !same !differ !nontrivial !q_off !q_on !q_sv;
  check "fixed point: the same with the switch on and off" (!differ = 0);
  check "fixed point: most problems keep an atom" (!nontrivial >= 20)

(* ---- part 4: the sequence-existential route ---- *)

(* [s] grows by one element per step while [n] counts the steps; the
   candidates are an inductive existential over the history ([exists t. len t
   = n /\ len s = n]) and a true quantifier-free atom *)
let seq_problem =
  {|(set-logic HORN)
(declare-fun P ((Seq Int) Int) Bool)
(set-info :candidates (P ((s (Seq Int)) (n Int)) ((exists ((t (Seq Int))) (and (= (seq.len t) n) (= (seq.len s) n))) (>= n 0))))
(assert (forall ((s (Seq Int)) (n Int)) (=> (= n (seq.len s)) (P s n))))
(assert (forall ((s (Seq Int)) (n Int)) (=> (P s n) (P (seq.++ s (seq.unit 0)) (+ n 1)))))
(assert (forall ((s (Seq Int)) (n Int)) (=> (P s n) (>= n 0))))
(check-sat)
|}

(* for the batch judge: two existentials set aside (one inductive, one false
   at the fact) beside three quantifier-free atoms (one false), so that the
   fact clause's conjunction question is refuted and its countermodel judges
   the existentials *)
let seq_problem_batch =
  {|(set-logic HORN)
(declare-fun P ((Seq Int) Int) Bool)
(set-info :candidates (P ((s (Seq Int)) (n Int)) ((exists ((t (Seq Int))) (and (= (seq.len t) n) (= (seq.len s) n))) (exists ((t (Seq Int))) (= (+ (seq.len t) 1) n)) (>= n 0) (= (seq.len s) n) (<= n (- 1)))))
(assert (forall ((s (Seq Int)) (n Int)) (=> (= n (seq.len s)) (P s n))))
(assert (forall ((s (Seq Int)) (n Int)) (=> (P s n) (P (seq.++ s (seq.unit 0)) (+ n 1)))))
(assert (forall ((s (Seq Int)) (n Int)) (=> (P s n) (>= n 0))))
(check-sat)
|}

(* the pre-pass's outcome and, for a solution, its printed form *)
let outcome ?(aside = false) ?conj ?batch ~drop ~prove_only ~cap pcsp =
  let cfg =
    {
      (config ~drop ~solver:false ()) with
      Validation.Validator.Config.houdini =
        (let h = (config ~drop ~solver:false ()).Validation.Validator.Config.houdini in
         {
           h with
           questions =
             {
               h.questions with
               seq_instantiation = true;
               seq_plain_first_ms = None;
               seq_question_ms = cap;
               atom_questions_prove_only = prove_only;
               drop_by_model = HoudiniConfig.Switch.drop_by_model_of ~on:(HoudiniConfig.Switch.drop_by_model h) ~solver_ms:(HoudiniConfig.Switch.drop_by_model_solver_ms h) ~quantified_aside:aside ~batch_ms:batch ~conjunction_ms:conj ~conjunction_plain_first_ms:(HoudiniConfig.Switch.conjunction_plain_first_ms h);
             };
           candidates =
             {
               h.candidates with
               length_sums = 0;
               affine_elements = 0;
               prefix_elements = 0;
             };
         });
      (* only the declared atoms, so that the first conjunction question
         holds just the true ones and is the question that proves the
         existential *)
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
  match
    V.houdini_outcome (PCSP.Problem.fenv_of pcsp) (PCSP.Problem.clauses_of pcsp)
  with
  | `Solution cand -> "solution " ^ CandSol.str_of cand
  | `Counterexamples _ -> "counterexamples"
  | `Not_applicable -> "not applicable"

let part4 () =
  let pcsp = PCSP.Problem.to_cnf @@ parse seq_problem in
  let base = outcome ~drop:false ~prove_only:false ~cap:None pcsp in
  let po = outcome ~drop:false ~prove_only:true ~cap:None pcsp in
  let dpo = outcome ~drop:true ~prove_only:true ~cap:None pcsp in
  let da0 = outcome ~aside:true ~drop:true ~prove_only:true ~cap:(Some 0) pcsp in
  let dc0 = outcome ~conj:60000 ~drop:true ~prove_only:true ~cap:(Some 0) pcsp in
  let d0 = outcome ~drop:true ~prove_only:true ~cap:(Some 0) pcsp in
  let pb = PCSP.Problem.to_cnf @@ parse seq_problem_batch in
  let bbase = outcome ~drop:false ~prove_only:false ~cap:None pb in
  let db = outcome ~batch:5000 ~aside:true ~drop:true ~prove_only:false ~cap:None pb in
  let das = outcome ~aside:true ~drop:true ~prove_only:true ~cap:None pcsp in
  let p0 = outcome ~drop:false ~prove_only:false ~cap:(Some 0) pcsp in
  let pp0 = outcome ~drop:false ~prove_only:true ~cap:(Some 0) pcsp in
  List.iter [ ("off", base); ("prove-only", po); ("drop, prove-only", dpo);
              ("drop, aside, prove-only", das); ("batch problem, off", bbase); ("batch problem, drop, aside, batch", db); ("drop, cap 0", d0);
              ("drop, cap 0, conjunction 60 s", dc0); ("drop, aside, prove-only, cap 0", da0); ("cap 0", p0); ("prove-only, cap 0", pp0) ] ~f:(fun (n, o) ->
      printf "  %s: %s\n" n o);
  let has_exists o = String.is_substring o ~substring:"exists" in
  check "sequence: the pre-pass solves it, keeping the existential"
    (String.is_prefix base ~prefix:"solution" && has_exists base);
  check "sequence: prove-only per-atom questions give the same outcome"
    (String.equal po base);
  check "sequence: with the conjunction question too, the same outcome"
    (String.equal dpo base);
  check "sequence: the batch judge, the same outcome" (String.equal db bbase && has_exists bbase);
  check "sequence: quantified atoms set aside, the same outcome"
    (String.equal das base);
  (* a 0 ms cap cuts every route of a sequence-existential question, so an
     existential atom, asked on its own or set aside, is dropped *)
  check "sequence: cap 0 drops the existential" (not (has_exists p0));
  check "sequence: cap 0 with the conjunction question: dropped too"
    (not (has_exists d0));
  check "sequence: cap 0, conjunction questions given 60 s: kept"
    (has_exists dc0 && String.is_prefix dc0 ~prefix:"solution");
  check "sequence: cap 0, set aside: dropped too, and still a solution"
    ((not (has_exists da0)) && String.is_prefix da0 ~prefix:"solution");
  check "sequence: cap 0, prove-only: a killed copy proves nothing"
    (not (has_exists pp0))

(* [houdini.questions.drop_by_model.conjunction_plain_first_ms]: with no plain question for other
   questions, a conjunction question gets one, and the outcome is unchanged *)
let plain_counts ?conj_plain pcsp =
  let cfg =
    {
      (config ~drop:true ~solver:false ()) with
      Validation.Validator.Config.houdini =
        (let h = (config ~drop:true ~solver:false ()).Validation.Validator.Config.houdini in
         {
           h with
           questions =
             {
               h.questions with
               seq_instantiation = true;
               seq_plain_first_ms = None;
               drop_by_model = HoudiniConfig.Switch.drop_by_model_of ~on:(HoudiniConfig.Switch.drop_by_model h) ~solver_ms:(HoudiniConfig.Switch.drop_by_model_solver_ms h) ~quantified_aside:false ~batch_ms:(HoudiniConfig.Switch.drop_by_model_batch_ms h) ~conjunction_ms:(HoudiniConfig.Switch.drop_by_model_conjunction_ms h) ~conjunction_plain_first_ms:conj_plain;
             };
           candidates =
             {
               h.candidates with
               length_sums = 0;
               affine_elements = 0;
               prefix_elements = 0;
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
  let o =
    match
      V.houdini_outcome (PCSP.Problem.fenv_of pcsp) (PCSP.Problem.clauses_of pcsp)
    with
    | `Solution cand -> "solution " ^ CandSol.str_of cand
    | `Counterexamples _ -> "counterexamples"
    | `Not_applicable -> "not applicable"
  in
  (o, !(fst V.houdini_plain_first_counts))

let part4b () =
  let pb = PCSP.Problem.to_cnf @@ parse seq_problem_batch in
  let o_off, n_off = plain_counts pb in
  let o_on, n_on = plain_counts ~conj_plain:5000 pb in
  printf "conjunction plain question: off %d asked, on %d asked\n" n_off n_on;
  check "conjunction plain question: none without the field" (n_off = 0);
  check "conjunction plain question: asked with the field" (n_on > 0);
  check "conjunction plain question: the same outcome" (String.equal o_off o_on)

(* ---- part 5: simplifying a question from cached shared leaves ---- *)

let rec random_formula depth =
  if depth = 0 || Random.int 3 = 0 then random_atom ()
  else
    match Random.int 4 with
    | 0 -> Formula.mk_and (random_formula (depth - 1)) (random_formula (depth - 1))
    | 1 -> Formula.mk_neg (random_formula (depth - 1))
    | 2 ->
        Formula.mk_forall
          [ (Ident.Tvar "z", T_int.SInt) ]
          (Formula.mk_or (random_formula (depth - 1)) (random_formula (depth - 1)))
    | _ -> Formula.mk_or (random_formula (depth - 1)) (random_formula (depth - 1))

let part5 () =
  let differ = ref 0 and hits = ref 0 in
  for _ = 1 to 500 do
    (* shared parts, physically the same in every question, and one head *)
    let shared = List.init (1 + Random.int 5) ~f:(fun _ -> random_formula 3) in
    let cache =
      List.concat_map shared ~f:(fun part ->
          List.map (Evaluator.disj_leaves [] part) ~f:(fun leaf ->
              (leaf, Formula.disjuncts_of (Evaluator.simplify leaf))))
    in
    let lookup leaf =
      List.find_map cache ~f:(fun (l, d) ->
          if phys_equal l leaf then (incr hits; Some d) else None)
    in
    for _ = 1 to 3 do
      let head = random_formula 2 in
      let q =
        List.fold (head :: shared) ~init:(List.hd_exn shared) ~f:(fun acc p ->
            Formula.mk_or acc p)
      in
      let a = Formula.str_of (Evaluator.simplify q)
      and b = Formula.str_of (Evaluator.simplify_with_leaf_cache ~lookup q) in
      if not (String.equal a b) then incr differ
    done
  done;
  printf "leaf cache: 1500 questions, %d leaves from the cache, %d differ\n" !hits
    !differ;
  check "leaf cache: the question simplify gives, from cached leaves" (!differ = 0);
  check "leaf cache: the cache is used" (!hits > 0)

(* ---- part 6: the fixed point with either speed-up ---- *)

(* the questions one fixed point asks, as dumped, without their timestamps.
   The dump is written where a question is asked of a solver of its own; a
   question the clause body held once decides ([houdini.questions.shared_body_session],
   on by default) is never dumped, so with it on every list is empty and the
   comparisons below hold of nothing: it is off here, and the part checks
   that questions were dumped.

   [houdini.questions.atom_countermodel_drops] drops, without a question, every
   atom that the countermodel of an earlier refuted question makes false, so
   which questions are asked depends on which countermodel Z3 returned.  Z3's
   model of a satisfiable query is not a function of the query: it depends on
   the state of the pooled solver context, i.e. on every earlier query of the
   process, including the timed ones of the other parts, so two runs of this
   test (and two configurations within one run) received different models
   and asked different questions although every answer was the same; the
   comparisons of question lists then failed in most runs while the fixed
   points agreed.  With [cm_drops:false] each question is asked or not by the
   verdicts of the earlier questions alone, which are fixed by the problem
   (every question decides well within its budget), so the lists are
   determined by the problem and the seed *)
let questions_of ?shared ?rawmemo ?cm_drops pcsp =
  let file = Filename_unix.temp_file "houdini_questions" ".txt" in
  Core_unix.putenv ~key:"COAR_DUMP_HOUDINI_QUESTIONS" ~data:file;
  let kept, _ = run ?shared ?rawmemo ?cm_drops ~body:false ~drop:false pcsp in
  Core_unix.putenv ~key:"COAR_DUMP_HOUDINI_QUESTIONS" ~data:"";
  let qs =
    List.map (In_channel.read_lines file) ~f:(fun l ->
        match String.lsplit2 l ~on:'\t' with Some (_, q) -> q | None -> l)
  in
  Sys_unix.remove file;
  (kept, qs)

let part6 () =
  let same_q = ref 0 and same_fp = ref 0 and memo_ok = ref 0 in
  let same_fp_cm = ref 0 in
  let n_off = ref 0 and n_memo = ref 0 in
  for _ = 1 to 20 do
    let pcsp = PCSP.Problem.to_cnf @@ parse (random_problem ()) in
    let k_off, q_off = questions_of ~cm_drops:false pcsp in
    let k_sh, q_sh = questions_of ~cm_drops:false ~shared:true pcsp in
    let k_m, q_m = questions_of ~cm_drops:false ~rawmemo:true pcsp in
    n_off := !n_off + List.length q_off;
    n_memo := !n_memo + List.length q_m;
    if List.equal String.equal q_off q_sh then incr same_q;
    if Stdlib.( = ) k_off k_sh && Stdlib.( = ) k_off k_m then incr same_fp;
    (* with the countermodel drops on, the questions depend on Z3's models,
       but the fixed point does not: it is the largest inductive subset of
       the candidates whenever every question decides *)
    let k_sh_cm, _ = run ~shared:true ~cm_drops:true ~body:false ~drop:false pcsp in
    let k_m_cm, _ = run ~rawmemo:true ~cm_drops:true ~body:false ~drop:false pcsp in
    if Stdlib.( = ) k_off k_sh_cm && Stdlib.( = ) k_off k_m_cm then incr same_fp_cm;
    (* the memo asks a subsequence of the questions, each distinct question
       at least once *)
    let distinct l = List.dedup_and_sort l ~compare:String.compare in
    if
      List.equal String.equal (distinct q_off) (distinct q_m)
      && List.length q_m <= List.length q_off
    then incr memo_ok
  done;
  printf
    "speed-ups: 20 problems, same questions %d, same fixed point %d, memo asks \
     the same distinct questions %d (%d questions asked against %d)\n"
    !same_q !same_fp !memo_ok !n_memo !n_off;
  check "speed-ups: questions were dumped (the comparisons are not vacuous)"
    (!n_off > 0);
  check "simplify_shared_once: the same questions, in the same order" (!same_q = 20);
  check "both: the same fixed point" (!same_fp = 20);
  check "both, with the countermodel drops: the same fixed point"
    (!same_fp_cm = 20);
  check "memo_before_simplify: the same distinct questions, none more" (!memo_ok = 20);
  check "memo_before_simplify: repeats are skipped" (!n_memo < !n_off)

(* ---- part 7: the two searches of a question, in three modes ---- *)

let mode_outcome ?(cap = None) ?(skip = false) ?(plain_ms = 300) mode pcsp =
  let cfg =
    {
      (config ~drop:true ~solver:false ()) with
      Validation.Validator.Config.houdini =
        (let h = (config ~drop:true ~solver:false ()).Validation.Validator.Config.houdini in
         {
           h with
           questions =
             {
               h.questions with
               seq_instantiation = true;
               seq_plain_first_ms = Some plain_ms;
               mode;
               seq_question_ms = cap;
               skip_clause_after_timeout = skip;
             };
           candidates =
             {
               h.candidates with
               length_sums = 0;
               affine_elements = 0;
               prefix_elements = 0;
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
  let o =
    match
      V.houdini_outcome (PCSP.Problem.fenv_of pcsp) (PCSP.Problem.clauses_of pcsp)
    with
    | `Solution cand -> "solution " ^ CandSol.str_of cand
    | `Counterexamples _ -> "counterexamples"
    | `Not_applicable -> "not applicable"
  in
  let a, p, r = V.houdini_question_counts in
  ignore o;
  (o, !a, !p, !r, !V.houdini_last_skipped)

(* [exists t : Seq Int. len t = n /\ n >= 1], a sequence-existential question
   that is invalid (false at [n = 0]) *)
let invalid_seq_question () =
  let t = Ident.Tvar "t" and n = var "n" in
  let seq = T_seq.SSeq T_int.SInt in
  Formula.mk_exists
    [ (t, seq) ]
    (Formula.mk_and
       (Formula.eq (T_seq.mk_len T_int.SInt (Term.mk_var t seq)) n)
       (Formula.geq n (int 1)))

(* [houdini_two_searches] in [mode] on the question [phi], with a budget of
   [ms] (the plain question's first slice in [Switch] a fifth of it) and the
   Z3 resource limit [rlimit]: its answer and how many questions the plain
   question and the route decided during the call *)
let two_searches_outcome ~rlimit ~ms mode pcsp phi =
  let cfg =
    {
      (config ~drop:true ~solver:false ()) with
      Validation.Validator.Config.houdini =
        (let h = (config ~drop:true ~solver:false ()).Validation.Validator.Config.houdini in
         {
           h with
           questions =
             {
               h.questions with
               seq_instantiation = true;
               seq_plain_first_ms = Some (ms / 5);
               mode;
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
  let _, p, r = V.houdini_question_counts in
  let p0 = !p and r0 = !r in
  let res =
    Z3Smt.Z3interface.with_rlimit rlimit (fun () ->
        V.houdini_two_searches ~timeout:(Some ms) ~verdict_only:false
          (PCSP.Problem.fenv_of pcsp) phi)
  in
  (res, !p - p0, !r - r0)

let str_of_two_searches (res, p, r) =
  sprintf "%s (plain %d, route %d)"
    (match res with
    | `Unsat -> "unsat"
    | `Sat _ -> "sat"
    | `Timeout -> "timeout"
    | `Unknown s -> "unknown " ^ s)
    p r

let part7 () =
  let open HoudiniConfig in
  List.iter [ ("seq", seq_problem); ("seq-batch", seq_problem_batch) ]
    ~f:(fun (name, text) ->
      let pcsp = PCSP.Problem.to_cnf @@ parse text in
      let base, _, _, _, _ = mode_outcome Plain_first pcsp in
      List.iter [ ("switch", Switch); ("dovetail", Dovetail { start_ms = 50 }); ("race", Race) ]
        ~f:(fun (mname, mode) ->
          let o, a, p, r, _ = mode_outcome mode pcsp in
          printf "  %s, %s: %d questions, %d by the plain question, %d by the route\n"
            name mname a p r;
          check (sprintf "%s, %s: the outcome of plain-first" name mname)
            (String.equal o base);
          check (sprintf "%s, %s: questions asked in the mode" name mname) (a > 0);
          check (sprintf "%s, %s: some question proved by the route" name mname)
            (r > 0)));
  (* a question neither search decides is undecided -- a timeout -- never a
     refutation.  The question is invalid, so the route, which answers only
     with a proof, can never answer it; and asked under a Z3 resource limit
     of one unit (inherited by the route's forked copy), the plain question
     cannot find its countermodel either.  Both facts are counts, not clocks,
     so the outcome does not depend on the machine's load: the 1.5 s budget
     only bounds how long the two searches go on failing.  Without the limit,
     and with a minute's budget that only a hung solver would reach, the plain
     question refutes the same question, which shows the limit is what leaves
     it undecided (a 300 ms first slice was not enough at a load of 17). *)
  let pcsp = PCSP.Problem.to_cnf @@ parse seq_problem_batch in
  let undecided_q = invalid_seq_question () in
  List.iter [ ("switch", Switch); ("dovetail", Dovetail { start_ms = 50 }) ] ~f:(fun (mname, mode) ->
      let module V0 =
        Validation.Validator.Make
          (struct
            let config = PCSatCommon.RLConfig.disabled
          end)
          (struct
            let config =
              (let c = config ~drop:true ~solver:false () in
                 let h = c.Validation.Validator.Config.houdini in
                 { c with houdini = { h with questions = { h.questions with seq_instantiation = true } } })
          end)
          (struct
            let problem = pcsp
          end)
      in
      let free = two_searches_outcome ~rlimit:None ~ms:60000 mode pcsp undecided_q in
      let limited = two_searches_outcome ~rlimit:(Some 1) ~ms:1500 mode pcsp undecided_q in
      printf "  %s: without a limit %s, under rlimit 1 %s\n" mname
        (str_of_two_searches free) (str_of_two_searches limited);
      check
        (sprintf "%s: the question is a sequence existential, refuted without a limit" mname)
        (V0.binds_sequence_existentially undecided_q
        && match free with `Sat _, _, _ -> true | _ -> false);
      check (sprintf "%s, rlimit 1: an undecided question reads as a timeout" mname)
        (match limited with
        | `Timeout, by_plain, by_route -> by_plain = 0 && by_route = 0
        | _ -> false));
  (* the race primitive: a decisive copy wins and the slow one is killed at
     once, no copy outliving the call *)
  let t0 = Time_float.now () in
  let r =
    PCSatCommon.ForkedQuery.race ~ms:30000
      ~decisive:(fun v -> v = 1)
      [
        (fun () ->
          Core_unix.sleep 30;
          2);
        (fun () -> 1);
      ]
  in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  printf "  race: %s in %.2f s, %d copies alive after\n"
    (match r with Some v -> string_of_int v | None -> "none")
    secs
    (List.length (Atomic.get Common.ForkGuard.live));
  check "race: the decisive copy's value" (Option.equal Int.equal r (Some 1));
  check "race: the loser killed at once (returned within 1 s)" Float.(secs < 1.);
  check "race: no copy left" (List.is_empty (Atomic.get Common.ForkGuard.live));
  let r2 =
    PCSatCommon.ForkedQuery.race ~ms:500 ~decisive:(fun v -> v = 1)
      [ (fun () -> 2); (fun () -> Core_unix.sleep 30; 1) ]
  in
  check "race: nothing decisive within the budget is none" (Option.is_none r2)

(* ---- part 8: the final check asks only the goal clauses ---- *)

let goals_only_outcome ~goals pcsp =
  let cfg =
    {
      (config ~drop:true ~solver:false ()) with
      Validation.Validator.Config.houdini =
        (let h = (config ~drop:true ~solver:false ()).Validation.Validator.Config.houdini in
         {
           h with
           final_check =
             {
               h.final_check with
               goals_only = goals;
             };
           candidates =
             {
               h.candidates with
               length_sums = 0;
               affine_elements = 0;
               prefix_elements = 0;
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
  match
    V.houdini_outcome (PCSP.Problem.fenv_of pcsp) (PCSP.Problem.clauses_of pcsp)
  with
  | `Solution cand -> "solution " ^ CandSol.str_of cand
  | `Counterexamples _ -> "counterexamples"
  | `Not_applicable -> "not applicable"

let goal_problem goal =
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
(set-info :candidates (P ((x Int) (y Int)) ((>= x 0) (<= x 5) (= y 1) (>= y 0))))
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 1)) (P x y))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (< x 3)) (P (+ x 1) y))))
(assert (forall ((x Int) (y Int)) (=> (P x y) %s)))
(check-sat)
|}
    goal

(* an unknown with no candidate atom (its candidate is [true]) in the head of
   a step clause and in the body of the goal: the fixed point never questions
   it, and the goal, which [Q = true] violates, is still checked *)
let unheld_problem =
  {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
(declare-fun Q (Int) Bool)
(set-info :candidates (P ((x Int) (y Int)) ((>= x 0) (<= x 5) (= y 1) (>= y 0))))
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 1)) (P x y))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (< x 3)) (P (+ x 1) y))))
(assert (forall ((x Int) (y Int)) (=> (P x y) (Q x))))
(assert (forall ((x Int)) (=> (Q x) (<= x 100))))
(check-sat)
|}

let part8 () =
  List.iter
    [ ("valid goal", "(<= x 5)"); ("invalid goal", "(<= x 2)"); ("invalid goal 2", "(= y 0)") ]
    ~f:(fun (name, goal) ->
      let pcsp = PCSP.Problem.to_cnf @@ parse (goal_problem goal) in
      let off = goals_only_outcome ~goals:false pcsp in
      let on = goals_only_outcome ~goals:true pcsp in
      printf "  %s: off %s; on %s\n" name
        (String.prefix off 12) (String.prefix on 12);
      check (sprintf "final check, goals only, %s: the outcome without it" name)
        (String.equal off on));
  let pcsp = PCSP.Problem.to_cnf @@ parse unheld_problem in
  let off = goals_only_outcome ~goals:false pcsp in
  let on = goals_only_outcome ~goals:true pcsp in
  printf "  unknown with no atom: off %s; on %s\n" (String.prefix off 12)
    (String.prefix on 12);
  check "final check, goals only, an unknown with no atom: never solved"
    ((not (String.is_prefix on ~prefix:"solution")) && String.equal off on)

(* ---- part 9: merging universals in the conjunction question's head ---- *)

(* a random linear atom over [names] *)
let random_lin names =
  let lhs =
    List.fold names ~init:(int 0) ~f:(fun acc n ->
        T_int.mk_add acc (T_int.mk_mul (int (Random.int 5 - 2)) (var n)))
  in
  let k = int (Random.int 7 - 3) in
  match Random.int 3 with
  | 0 -> Formula.leq lhs k
  | 1 -> Formula.neq lhs k
  | _ -> Formula.mk_neg (Formula.leq k lhs)

(* a universal over one or two bound names drawn from [u], [v] and [y] (the
   last also free in other atoms, so that some members cannot join), or a
   quantifier-free atom *)
let random_universal_or_atom () =
  let bound () = List.nth_exn [ "u"; "v"; "y" ] (Random.int 3) in
  match Random.int 4 with
  | 0 -> random_lin xs
  | 1 ->
      let b = bound () in
      Formula.mk_forall
        [ (Ident.Tvar b, T_int.SInt) ]
        (Formula.or_of [ random_lin (b :: xs); random_lin [ b; "x" ] ])
  | _ ->
      let b1 = bound () in
      let b2 = if String.equal b1 "u" then "v" else "u" in
      Formula.mk_forall
        [ (Ident.Tvar b1, T_int.SInt); (Ident.Tvar b2, T_int.SInt) ]
        (Formula.or_of [ random_lin [ b1; b2; "y" ]; random_lin [ b2; "z" ] ])

let part9 () =
  let open HBM in
  let wrong = ref 0 and undecided = ref 0 and decided = ref 0 in
  let merged = ref 0 and identity_lost = ref 0 in
  for _ = 1 to 60 do
    let atoms = List.init 6 ~f:(fun _ -> random_universal_or_atom ()) in
    let out = merge_universals atoms in
    if List.length out < List.length atoms then incr merged;
    (* every output element is an input atom, physically, or a new universal,
       and the quantifier-free atoms keep their order *)
    let qf l = List.filter l ~f:Formula.is_quantifier_free in
    if
      not
        (List.for_all out ~f:(fun o ->
             List.exists atoms ~f:(phys_equal o)
             || match o with Formula.Bind (Formula.Forall, _, _, _) -> true | _ -> false)
        && List.equal phys_equal (qf atoms) (qf out))
    then incr identity_lost;
    let a = Formula.and_of atoms and m = Formula.and_of out in
    List.iter
      [ Formula.mk_and a (Formula.mk_neg m); Formula.mk_and m (Formula.mk_neg a) ]
      ~f:(fun phi ->
        match
          Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None
            Map.Poly.empty [ phi ]
        with
        | `Unsat -> incr decided
        | `Sat _ -> incr wrong
        | _ -> incr undecided)
  done;
  printf "  merge_universals: %d lists merged of 60; %d directions proved, %d undecided\n"
    !merged !decided !undecided;
  check "merge_universals: never inequivalent" (!wrong = 0);
  check "merge_universals: most directions decided" (!decided >= 100);
  check "merge_universals: some lists merged" (!merged >= 20);
  check "merge_universals: other atoms kept physically, in order"
    (!identity_lost = 0);
  let tv n = Ident.Tvar n in
  let fa b body = Formula.mk_forall [ (tv b, T_int.SInt) ] body in
  let a1 = fa "u" (Formula.leq (int 0) (var "u"))
  and a2 = fa "v" (Formula.leq (var "x") (var "v"))
  and a3 = Formula.leq (int 0) (var "x") in
  let out = merge_universals [ a1; a3; a2 ] in
  check "merge_universals: two universals over [int] become one, in place"
    (match out with
    | [ Formula.Bind (Formula.Forall, [ (x, _) ], _, _); b ] ->
        Ident.tvar_equal x (tv "u") && phys_equal b a3
    | _ -> false);
  (* the second atom's free [y] is the group's bound name: renaming its [u]
     to [y] would capture it, so it stays as it is *)
  let c1 = fa "y" (Formula.leq (int 0) (var "y"))
  and c2 = fa "u" (Formula.leq (var "y") (var "u")) in
  let out = merge_universals [ c1; c2 ] in
  check "merge_universals: a member with the group's bound name free stays"
    (List.equal phys_equal out [ c1; c2 ]);
  (* different bound sort lists are never merged *)
  let d2 =
    Formula.mk_forall
      [ (tv "u", T_int.SInt); (tv "v", T_int.SInt) ]
      (Formula.leq (var "u") (var "v"))
  in
  check "merge_universals: different bound sort lists stay apart"
    (List.equal phys_equal (merge_universals [ a1; d2 ]) [ a1; d2 ])

let () =
  Random.init 20261003;
  part1 ();
  part1c ();
  part2 ();
  part3 ();
  part4 ();
  part4b ();
  part5 ();
  part6 ();
  part7 ();
  part8 ();
  part9 ();
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
