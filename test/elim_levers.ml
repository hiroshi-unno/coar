(* Do the three predicate-elimination levers keep the clause set's meaning?
 *
 *   [preprocessor.elimination.subsume]  -- same-name syntactic subsumption
 *     ([PvarEliminator.ClauseSubsume.reduce]);
 *   [preprocessor.elimination.tautology_test]   -- a cheap syntactic tautology test
 *     ([PvarEliminator.ClauseTautology]);
 *   [preprocessor.elimination.assign_before_cnf] -- the one-sided and bound constants
 *     substituted into the input formulas before the conjunctive normal form
 *     ([PvarEliminator.simplify_bool_consts] after [Formula.subst_preds]).
 *
 * Equivalence of clause sets mentioning unknowns is asked of Z3 under several
 * concrete interpretations of the unknowns (each a linear formula, [true] or
 * [false]): the universal closures of the two conjunctions must be equivalent
 * under every one.  Each equivalence check is mutation-checked: dropping a
 * clause that is not subsumed, or calling a non-valid clause a tautology, must
 * be caught by the same check.  Finally the eliminator is run end to end on a
 * miniature of the guarded-payload shape (a predicate whose lower bound is
 * valid, applied under [discr = k =>] in a body) with each lever off and on:
 * the eliminated clause sets must agree on validity and the same unknowns must
 * be eliminated.
 *
 * Build and run with
 *   dune build test/elim_levers.exe && ./_build/default/test/elim_levers.exe *)

open Core
open Ast
open Ast.LogicOld
module PE = Preprocessing.PvarEliminator

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let int_s = T_int.SInt
let lint = Logic.ExtTerm.of_old_sort int_s
let lbool = Logic.ExtTerm.of_old_sort T_bool.SBool
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let p = Ident.Pvar "P"
let q = Ident.Pvar "Q"
let r = Ident.Pvar "R"
let papp x = Atom.mk_pvar_app p [ int_s ] [ x ]
let qapp x = Atom.mk_pvar_app q [ int_s ] [ x ]
let rapp x = Atom.mk_pvar_app r [ int_s ] [ x ]

let senv names =
  Map.Poly.of_alist_exn (List.map names ~f:(fun n -> (Ident.Tvar n, lint)))

module FnScope =
    PE.Make
      ((val Common.Debug.Config.disable))
      (struct
        let resolution_threshold = 4
        let resolution_complete_max_clauses = 100
        let resolution_complete_prebound = false
        let resolution_complete_early_exit = false
        let resolution_complete_budget_ms = None
        let resolution_complete_skip_recursive = false
        let propagate_lb_ub = false
        let fp_arith_bound_questions = true
        let condense_resolvents = false
        let condense_resolvents_by_predicate = false
        let condense_pure_resolvents = false
        let condense_pure_min_side_size = None
        let condense_pure_unknown_free_resolvents = false
        let condense_pure_max_checks = 20_000
        let condense_pure_shape_candidates = false
        let condense_pure_shape_commutative = false
        let condense_pure_inclusion_candidates = false
        let condense_pure_memo_failures = false
        let condense_pure_max_search_nodes = None
        let split_seq_reads = false
        let valid_timeout = 5000
        let valid_rlimit = None
        let seq_axiom_rlimit = None
        let valid_fresh_quantified = false
        let valid_memo = false
        let valid_memo_reasks = 4
        let valid_memo_reask_timeout = 500
        let valid_memo_reask_max_disjuncts = Int.max_value
        let valid_warm_reask_ms = None
        let valid_memo_alpha = false
        let valid_defer_pure_min_disjuncts = None
        let seq_axiom_fallback_ms = None
        let seq_axiom_fallback_once = false
        let seq_axiom_fallback_after_refusal_only = false
        let seq_axiom_fallback_charge_build = false
        let split_seq_prefix_over_concat = false
        let guarded_length_only_sequences = false
        let fork_refused_ms = None
        let cvc5_retry_ms = None
        let cvc5_retry_when_no_unknown_left = false
        let subsume_clauses = false
        let tautology_test = false
        let assign_before_cnf = false
        let merge_definitions = false
      end)


let fn_scope_controls () =
  let pv = Ident.Pvar "fn_scope_pred" in
  let x = Ident.Tvar "fn_scope_arg" and y = Ident.Tvar "fn_scope_result" in
  let run result_sort phi =
    let ns = Set.Poly.singleton (Atom.mk_pvar_app pv [int_s;result_sort]
      [Term.mk_var x int_s; Term.mk_var y result_sort]) in
    let uni = Map.Poly.of_alist_exn [x,lint;y,Logic.ExtTerm.of_old_sort result_sort] in
    let clause = uni,Set.Poly.empty,ns,phi in
    let exi = Map.Poly.singleton (Ident.pvar_to_tvar pv)
      (Logic.Sort.mk_fun [lint;Logic.ExtTerm.of_old_sort result_sort;lbool]) in
    let input = Set.Poly.singleton clause in
    input, FnScope.fn_refutation_consequences exi (Set.Poly.singleton pv) input
  in
  let fx = Term.mk_fvar_app y [int_s] int_s [num 0] in
  let input,result = run int_s (Formula.eq (Term.mk_var y int_s) fx) in
  check "FN consequences refuse independent function head substitution"
    (Set.equal input result);
  let alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar y) [] []) in
  let input,result = run T_bool.SBool (Formula.mk_forall [y,int_s] alias) in
  check "FN consequences refuse mixed-sort binder substitution"
    (Set.equal input result);
  let input,result = run int_s (Formula.mk_false ()) in
  check "ordinary scalar FN totality still refutes false"
    (Set.length result > Set.length input
     && Set.exists result ~f:(fun (_,ps,ns,phi) ->
          Set.is_empty ps && Set.is_empty ns && Formula.is_false phi))

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--fn-scope-only") then (
    fn_scope_controls ();
    printf "elim_levers FN scope: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1))

(* interpretations of P, Q, R: one parameter each *)
let interps : (string * (Ident.pvar, sort_env_list * Formula.t) Map.Poly.t) list
    =
  let z = Ident.Tvar "#z" in
  let zv = Term.mk_var z int_s in
  let mk name fp fq fr =
    ( name,
      Map.Poly.of_alist_exn
        [ (p, ([ (z, int_s) ], fp zv)); (q, ([ (z, int_s) ], fq zv)); (r, ([ (z, int_s) ], fr zv)) ] )
  in
  [
    mk "all-true" (fun _ -> Formula.mk_true ()) (fun _ -> Formula.mk_true ())
      (fun _ -> Formula.mk_true ());
    mk "all-false" (fun _ -> Formula.mk_false ()) (fun _ -> Formula.mk_false ())
      (fun _ -> Formula.mk_false ());
    mk "linear-1" (fun z -> Formula.geq z (num 0)) (fun z -> Formula.geq z (num 1))
      (fun z -> Formula.leq z (num 2));
    mk "linear-2" (fun z -> Formula.leq z (num 3)) (fun z -> Formula.geq z (num 0))
      (fun _ -> Formula.mk_true ());
    mk "linear-3" (fun z -> Formula.eq z (num 1)) (fun z -> Formula.leq z (num 0))
      (fun z -> Formula.neq z (num 0));
  ]

(* the term variables of a formula; [Formula.sort_env_of] also lists the
   unknowns it applies *)
let term_vars phi =
  Set.to_list (Formula.sort_env_of phi)
  |> List.filter ~f:(fun (x, _) ->
      not (List.mem [ "P"; "Q"; "R" ] (Ident.name_of_tvar x) ~equal:String.equal))

let closure phi = Formula.forall (term_vars phi) phi

let clause_formula (cl : ClauseOld.t) = snd (ClauseOld.to_formula cl)

(* whether the two conjunctions of universally closed formulas are equivalent
   under every interpretation: [`Same], [`Differ name], or [`Undecided] *)
let equiv_under_interps (phis1 : Formula.t list) (phis2 : Formula.t list) =
  List.fold interps ~init:`Same ~f:(fun acc (name, psub) ->
      match acc with
      | `Same -> (
          let inst phis =
            Formula.and_of
            @@ List.map phis ~f:(fun phi ->
                closure (Formula.subst_preds psub phi))
          in
          let query =
            Formula.mk_neg (Formula.mk_iff (inst phis1) (inst phis2))
          in
          match Z3Smt.Z3interface.check_sat ~id:None Map.Poly.empty [ query ] with
          | `Unsat -> `Same
          | `Sat _ -> `Differ name
          | _ -> `Undecided)
      | other -> other)

let is_same = function `Same -> true | _ -> false
let is_differ = function `Differ _ -> true | _ -> false

(* --- subsumption --- *)

let base = (senv [ "x" ], Set.Poly.singleton (qapp (v "x")), Set.Poly.singleton (papp (v "x")), Formula.mk_false ())

let with_extra (sv, ps, ns, _) extras = (sv, ps, ns, Formula.or_of extras)

let family =
  let lits = [ Formula.eq (v "x") (num 0); Formula.eq (v "x") (num 1); Formula.geq (v "x") (num 5) ] in
  (* every subset of the three pure literals, as in a normal form whose
     predicate literals a constant assignment removed *)
  let subsets =
    List.fold lits ~init:[ [] ] ~f:(fun acc l ->
        acc @ List.map acc ~f:(fun s -> l :: s))
  in
  List.map subsets ~f:(fun extras ->
      if List.is_empty extras then base else with_extra base extras)

let others =
  [
    (* same shape, different variable name: not subsumed by same-name
       subsumption *)
    ( senv [ "y" ],
      Set.Poly.singleton (qapp (v "y")),
      Set.Poly.of_list [ papp (v "y") ],
      Formula.eq (v "y") (num 0) );
    (* shares the base clause's positive atom without containing the base
       clause: kept *)
    ( senv [ "x" ],
      Set.Poly.singleton (qapp (v "x")),
      Set.Poly.empty,
      Formula.geq (v "x") (num 3) );
    (* an unrelated clause *)
    ( senv [ "x" ],
      Set.Poly.empty,
      Set.Poly.singleton (qapp (v "x")),
      Formula.geq (v "x") (num 0) );
    (* a subsumer that does not mention P: drops a defining clause of R *)
    ( senv [ "x" ],
      Set.Poly.empty,
      Set.Poly.empty,
      Formula.or_of [ Formula.lt (v "x") (num 7); Formula.geq (v "x") (num 7) ] );
    ( senv [ "x" ],
      Set.Poly.singleton (rapp (v "x")),
      Set.Poly.empty,
      Formula.or_of [ Formula.lt (v "x") (num 7); Formula.geq (v "x") (num 7) ] );
    (* equal literal sets, a larger sort environment *)
    ( senv [ "x"; "w" ],
      Set.Poly.empty,
      Set.Poly.singleton (qapp (v "x")),
      Formula.geq (v "x") (num 0) );
  ]

let () =
  let cls = Set.Poly.of_list (family @ others) in
  let red = PE.ClauseSubsume.reduce cls in
  let lits = PE.ClauseSubsume.lits_of in
  check
    (sprintf "subsumption: %d clauses reduced to %d (expected 5)"
       (Set.length cls) (Set.length red))
    (Set.length red = 5);
  check "subsumption: the result is a subset" (Set.is_subset red ~of_:cls);
  check "subsumption: every dropped clause has a kept subsumer"
    (Set.for_all (Set.diff cls red) ~f:(fun d ->
         Set.exists red ~f:(fun k -> Set.is_subset (lits k) ~of_:(lits d))));
  check "subsumption: no kept clause subsumes another kept clause"
    (Set.for_all red ~f:(fun a ->
         Set.for_all red ~f:(fun b ->
             phys_equal a b || not (Set.is_subset (lits a) ~of_:(lits b)))));
  check "subsumption: the renamed copy is kept"
    (Set.exists red ~f:(fun (sv, _, _, _) -> Map.Poly.mem sv (Ident.Tvar "y")));
  check "subsumption: order-independent (reduce of the reversed list)"
    (Set.equal red
       (PE.ClauseSubsume.reduce
          (Set.Poly.of_list (List.rev (family @ others)))));
  check "subsumption: idempotent" (Set.equal red (PE.ClauseSubsume.reduce red));
  let fs s = List.map (Set.to_list s) ~f:clause_formula in
  check "subsumption: equivalent to the input under every interpretation (Z3)"
    (is_same (equiv_under_interps (fs cls) (fs red)));
  (* mutation: drop a kept clause that nothing else subsumes *)
  let mutant = Set.remove red (List.nth_exn others 2) in
  check "subsumption mutant (a non-subsumed clause dropped) is caught"
    (is_differ (equiv_under_interps (fs cls) (fs mutant)));
  check "subsumption: an empty clause subsumes everything"
    (Set.length
       (PE.ClauseSubsume.reduce
          (Set.add cls (senv [], Set.Poly.empty, Set.Poly.empty, Formula.mk_false ())))
    = 1)

(* --- tautology test --- *)

let taut_cases : (string * Formula.t * bool) list =
  let x = v "x" and y = v "y" in
  [
    ( "head equals a body conjunct",
      Formula.mk_imply
        (Formula.and_of [ Formula.geq x (num 0); Formula.mk_atom (papp x) ])
        (Formula.geq x (num 0)),
      true );
    ( "head atom equals a body atom",
      Formula.mk_imply
        (Formula.and_of [ Formula.mk_atom (papp x); Formula.gt y (num 0) ])
        (Formula.mk_atom (papp x)),
      true );
    ( "complementary pair after simplification (x >= 0 or 0 <= -1 - x)",
      Formula.or_of
        [ Formula.geq x (num 0); Formula.leq (num 0) (T_int.mk_sub (num (-1)) x) ],
      true );
    ( "head is the simplified negation of nothing: x >= 0 => x >= 1",
      Formula.mk_imply (Formula.geq x (num 0)) (Formula.geq x (num 1)),
      false );
    ( "P x => Q x",
      Formula.mk_imply (Formula.mk_atom (papp x)) (Formula.mk_atom (qapp x)),
      false );
    ( "x >= 0 => P x",
      Formula.mk_imply (Formula.geq x (num 0)) (Formula.mk_atom (papp x)),
      false );
    ( "the same atom over another variable: P x => P y",
      Formula.mk_imply (Formula.mk_atom (papp x)) (Formula.mk_atom (papp y)),
      false );
    ( "head true", Formula.mk_imply (Formula.mk_atom (papp x)) (Formula.mk_true ()), true );
  ]

let valid_under_interps phi =
  is_same (equiv_under_interps [ phi ] [ Formula.mk_true () ])

let () =
  List.iter taut_cases ~f:(fun (name, phi, expected) ->
      let got = PE.ClauseTautology.formula_is_tautology phi in
      check (sprintf "tautology test, %s: %b" name expected) (Bool.equal got expected);
      if got then
        check (sprintf "tautology test, %s: valid under every interpretation" name)
          (valid_under_interps phi));
  (* mutation: the check that certifies a claim must refute a wrong one *)
  List.iter taut_cases ~f:(fun (name, phi, expected) ->
      if not expected then
        check
          (sprintf "tautology mutant (claiming %s) is caught" name)
          (not (valid_under_interps phi)));
  check "clause tautology: an atom on both sides"
    (PE.ClauseTautology.clause_is_tautology
       ( senv [ "x" ],
         Set.Poly.singleton (papp (v "x")),
         Set.Poly.of_list [ papp (v "x"); qapp (v "x") ],
         Formula.mk_false () ));
  check "clause tautology: a definite clause is not one"
    (not
       (PE.ClauseTautology.clause_is_tautology
          ( senv [ "x" ],
            Set.Poly.singleton (papp (v "x")),
            Set.Poly.singleton (qapp (v "x")),
            Formula.mk_false () )))

(* --- assigning before the normal form --- *)

(* F2 of the miniature: P v /\ (v = 0 => R a) /\ (v = 1 => R b) => Q v *)
let f2 =
  Formula.mk_imply
    (Formula.and_of
       [
         Formula.mk_atom (papp (v "v"));
         Formula.mk_imply (Formula.eq (v "v") (num 0)) (Formula.mk_atom (rapp (v "a")));
         Formula.mk_imply (Formula.eq (v "v") (num 1)) (Formula.mk_atom (rapp (v "b")));
       ])
    (Formula.mk_atom (qapp (v "v")))

let exi_senv =
  Map.Poly.of_alist_exn
    [
      (Ident.Tvar "P", Logic.Sort.mk_fun [ lint; lbool ]);
      (Ident.Tvar "Q", Logic.Sort.mk_fun [ lint; lbool ]);
      (Ident.Tvar "R", Logic.Sort.mk_fun [ lint; lbool ]);
    ]

let exi_senv_old = Logic.to_old_sort_env_map exi_senv

let () =
  let r_true =
    Map.Poly.singleton r ([ (Ident.Tvar "#r", int_s) ], Formula.mk_true ())
  in
  let cnf phi =
    Set.Poly.map (Formula.cnf_of exi_senv_old phi) ~f:(fun (ps, ns, phi) ->
        (senv [ "v"; "a"; "b" ], ps, ns, phi))
  in
  let after =
    (* the ordinary order: the normal form, then the substitution *)
    Set.Poly.map (cnf f2) ~f:(fun cl ->
        (* [P := true]: a positive literal becomes [true], a negative one
           [false], as the bounds step substitutes it *)
        fst
          (ClauseOld.subst_preds
             (Map.Poly.singleton r
                ( [ (Ident.Tvar "#r", int_s) ],
                  Formula.mk_true (),
                  Formula.mk_false (),
                  false ))
             cl))
  in
  let substituted = PE.simplify_bool_consts (Formula.subst_preds r_true f2) in
  let before = cnf substituted in
  check
    (sprintf "assign before the normal form: %d clauses where the ordinary order builds %d"
       (Set.length before) (Set.length (cnf f2)))
    (Set.length before = 1 && Set.length (cnf f2) = 4);
  let fs s = List.map (Set.to_list s) ~f:clause_formula in
  check "assign before the normal form: equivalent to substituting afterwards (Z3)"
    (is_same (equiv_under_interps (fs after) (fs before)));
  check "simplify_bool_consts preserves meaning on the substituted formula (Z3)"
    (is_same
       (equiv_under_interps [ Formula.subst_preds r_true f2 ] [ substituted ]));
  (* mutation: substituting false instead of true must be caught *)
  let r_false =
    Map.Poly.singleton r ([ (Ident.Tvar "#r", int_s) ], Formula.mk_false ())
  in
  check "assign mutant (the wrong constant) is caught"
    (is_differ
       (equiv_under_interps (fs after)
          (fs (cnf (PE.simplify_bool_consts (Formula.subst_preds r_false f2))))))

(* --- end to end through the eliminator --- *)

let run ~subsume ~taut ~assign phis =
  let module E =
    PE.Make
      ((val Common.Debug.Config.disable))
      (struct
        let resolution_threshold = 4
        let resolution_complete_max_clauses = 100
        let resolution_complete_prebound = false
        let resolution_complete_early_exit = false
        let resolution_complete_budget_ms = None
        let resolution_complete_skip_recursive = false
        let propagate_lb_ub = false
        let fp_arith_bound_questions = true
        let condense_resolvents = false
        let condense_resolvents_by_predicate = false
        let condense_pure_resolvents = false
        let condense_pure_min_side_size = None
        let condense_pure_unknown_free_resolvents = false
        let condense_pure_max_checks = 20_000
        let condense_pure_shape_candidates = false
        let condense_pure_shape_commutative = false
        let condense_pure_inclusion_candidates = false
        let condense_pure_memo_failures = false
        let condense_pure_max_search_nodes = None
        let split_seq_reads = false
        let valid_timeout = 5000
        let valid_rlimit = None
        let seq_axiom_rlimit = None
        let valid_fresh_quantified = false
        let valid_memo = false
        let valid_memo_reasks = 4
        let valid_memo_reask_timeout = 500
        let valid_memo_reask_max_disjuncts = Int.max_value
        let valid_warm_reask_ms = None
        let valid_memo_alpha = false
        let valid_defer_pure_min_disjuncts = None
        let seq_axiom_fallback_ms = None
        let seq_axiom_fallback_once = false
        let seq_axiom_fallback_after_refusal_only = false
        let seq_axiom_fallback_charge_build = false
        let split_seq_prefix_over_concat = false
        let guarded_length_only_sequences = false
        let fork_refused_ms = None
        let cvc5_retry_ms = None
        let cvc5_retry_when_no_unknown_left = false
        let subsume_clauses = subsume
        let tautology_test = taut
        let assign_before_cnf = assign
        let merge_definitions = false
      end)
  in
  let params = PCSP.Params.make exi_senv in
  let pcsp =
    PCSP.Problem.of_old_formulas ~params
      (Set.Poly.of_list
         (List.map phis ~f:(fun phi ->
              (Map.Poly.of_alist_exn (term_vars phi), phi))))
  in
  let (elim, _, _, _), res = E.elim_pvs pcsp in
  (Map.key_set elim, Set.to_list (PCSP.Problem.old_formulas_of res))

let miniature goal_bound =
  let x = v "v" in
  [
    Formula.mk_atom (rapp (v "a"));
    f2;
    Formula.mk_imply (Formula.geq x (num 0)) (Formula.mk_atom (papp x));
    Formula.mk_imply (Formula.mk_atom (qapp x)) (Formula.geq x (num goal_bound));
    (* a tautology restating a body conjunct *)
    Formula.mk_imply
      (Formula.and_of [ Formula.mk_atom (papp x); Formula.geq x (num 0) ])
      (Formula.geq x (num 0));
  ]

let () =
  List.iter [ (0, "sat"); (1, "unsat") ] ~f:(fun (bound, name) ->
      let phis = miniature bound in
      let base_elim, base = run ~subsume:false ~taut:false ~assign:false phis in
      let valid fs =
        match
          Z3Smt.Z3interface.check_sat ~id:None Map.Poly.empty
            [ Formula.mk_neg (Formula.and_of (List.map fs ~f:closure)) ]
        with
        | `Unsat -> Some true
        | `Sat _ -> Some false
        | _ -> None
      in
      let base_valid = valid base in
      check (sprintf "end to end, %s: the baseline eliminates every unknown" name)
        (List.for_all base ~f:(fun phi -> Set.is_empty (Formula.pvs_of phi)));
      check (sprintf "end to end, %s: baseline verdict as expected" name)
        Stdlib.(base_valid = Some (bound = 0));
      List.iter
        [
          ("subsume", true, false, false);
          ("taut", false, true, false);
          ("assign", false, false, true);
          ("all three", true, true, true);
        ]
        ~f:(fun (lever, subsume, taut, assign) ->
          let elim, res = run ~subsume ~taut ~assign phis in
          check
            (sprintf "end to end, %s, %s: same verdict, same unknowns eliminated (%d formulas, baseline %d)"
               name lever (List.length res) (List.length base))
            (Stdlib.(valid res = base_valid)
            && Set.equal elim base_elim
            && List.for_all res ~f:(fun phi -> Set.is_empty (Formula.pvs_of phi)))));
  ()

(* A constant the rebuilt set's bounds step finds that the first run did not:
   [P] is assigned [true] (its lower bound is valid), which turns [P y => R y]
   into the unit [R y], so [R] is assigned [true] too -- by the second bounds
   run under the assign lever, and by a resolution with the unit clause in the
   ordinary pipeline.  The resolution normalises the clause it rewrites
   ([y = 10] fixes [y], which is eliminated); the lever must leave the clause
   in that form too, not merely in an equivalent one with the extra variable.
   [Q] is recursive, so it stays and the rewritten clause is visible. *)
let miniature_unit () =
  let x = v "x" and y = v "y" in
  [
    Formula.mk_atom (papp (v "a"));
    Formula.mk_imply (Formula.mk_atom (papp y)) (Formula.mk_atom (rapp y));
    Formula.mk_imply (Formula.eq x (num 0)) (Formula.mk_atom (qapp x));
    Formula.mk_imply
      (Formula.and_of
         [ Formula.mk_atom (qapp x); Formula.mk_atom (rapp y); Formula.eq y (num 10) ])
      (Formula.mk_atom (qapp (T_int.mk_add x y)));
    Formula.mk_imply (Formula.mk_atom (qapp x)) (Formula.geq x (num 0));
  ]

let () =
  let phis = miniature_unit () in
  let base_elim, base = run ~subsume:false ~taut:false ~assign:false phis in
  let nvars fs = List.sum (module Int) fs ~f:(fun phi -> List.length (term_vars phi)) in
  (* the baseline resolves [R] away, which records it beside the assigned
     constants rather than among them, so only the remaining set is compared *)
  ignore base_elim;
  check "unit after a constant: the baseline keeps Q, and only Q"
    (List.exists base ~f:(fun phi -> not (Set.is_empty (Formula.pvs_of phi)))
    && List.for_all base ~f:(fun phi ->
        Set.for_all (Formula.pvs_of phi) ~f:(fun pv ->
            String.equal (Ident.name_of_pvar pv) "Q")));
  List.iter
    [ ("assign", false, false, true); ("all three", true, true, true) ]
    ~f:(fun (lever, subsume, taut, assign) ->
      let _, res = run ~subsume ~taut ~assign phis in
      check
        (sprintf "unit after a constant, %s: equivalent to the baseline"
           lever)
        (is_same (equiv_under_interps res base));
      check
        (sprintf
           "unit after a constant, %s: no more term variables than the \
            baseline (%d, baseline %d)"
           lever (nvars res) (nvars base))
        (nvars res <= nvars base))

let () =
  fn_scope_controls ();
  printf "elim_levers: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
