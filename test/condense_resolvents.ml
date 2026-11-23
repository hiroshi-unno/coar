(* Does the predicate eliminator's condensation of unknown-free resolvents
 * ([preprocessor.condensation.unknown_free_resolvents],
 * [PvarEliminator.condense_unknown_free_resolvents]) keep the eliminated
 * problem's meaning, and does it act where it is meant to?
 *
 * The miniature is the shape the switch is for: a fact [inv s => P (p ++ s)]
 * and a goal [P (p ++ u) /\ inv u => phi], with [p] the literal [[5]] and
 * [inv] a quantified premise over a sequence.  Resolving [P] away gives an
 * unknown-free resolvent holding two copies of [inv], tied only by
 * [p ++ s = p ++ u], which no unifier removes.  With the switch on, the
 * resolvent is condensed as soon as it is built: the equation cancelled to
 * [s = u], applied as a renaming, and the second copy of [inv] dropped.
 * Checked, for a goal the fact refutes and for one it satisfies:
 *   - both runs eliminate every unknown, and the same ones;
 *   - the closures of the two results are valid together (asked of Z3: the
 *     sorts are Int and sequences of Int, so a closed formula has one truth
 *     value), and the expected verdict comes out;
 *   - with the switch on, the resolvent is rewritten (a counter of the
 *     eliminator's rewrites, so the agreement above is not vacuous), and with
 *     it off nothing is.
 *
 * Build and run with
 *   dune build test/condense_resolvents.exe && ./_build/default/test/condense_resolvents.exe *)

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
let seq_s = T_seq.SSeq int_s
let sv n = Term.mk_var (Ident.Tvar n) seq_s
let iv n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let p = Ident.Pvar "P"
let papp x = Atom.mk_pvar_app p [ seq_s ] [ x ]

(* forall k. 0 <= k < len s => nth s k >= 0 *)
let inv s =
  let k = iv "k" in
  Formula.mk_forall
    [ (Ident.Tvar "k", int_s) ]
    (Formula.mk_imply
       (Formula.and_of
          [ Formula.leq (num 0) k; Formula.lt k (T_seq.mk_len int_s s) ])
       (Formula.geq (T_seq.mk_nth int_s s k) (num 0)))

let term_vars phi =
  Set.to_list (Formula.sort_env_of phi)
  |> List.filter ~f:(fun (x, _) ->
      not (String.equal (Ident.name_of_tvar x) "P"))

let closure phi = Formula.forall (term_vars phi) phi

let run ~on phis =
  PE.condense_unknown_free_resolvents := on;
  let module E =
    PE.Make
      ((val (if Option.is_some (Sys.getenv "CR_DEBUG") then Common.Debug.Config.enable else Common.Debug.Config.disable)))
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
  in
  let exi_senv =
    Map.Poly.singleton (Ident.Tvar "P")
      (Logic.Sort.mk_fun
         [ Logic.ExtTerm.of_old_sort seq_s; Logic.ExtTerm.of_old_sort T_bool.SBool ])
  in
  let params = PCSP.Params.make exi_senv in
  let pcsp =
    PCSP.Problem.of_old_formulas ~params
      (Set.Poly.of_list
         (List.map phis ~f:(fun phi ->
(Map.Poly.of_alist_exn (term_vars phi), phi))))
  in
  let (elim, _, _, _), res = E.elim_pvs pcsp in
  PE.condense_unknown_free_resolvents := false;
  (Map.key_set elim, Set.to_list (PCSP.Problem.old_formulas_of res))

let valid fs =
  match
    Z3Smt.Z3interface.check_sat ~id:None Map.Poly.empty
      [ Formula.mk_neg (Formula.and_of (List.map fs ~f:closure)) ]
  with
  | `Unsat -> Some true
  | `Sat _ -> Some false
  | _ -> None

let problem goal =
  let s = sv "s" and u = sv "u" and pre = T_seq.mk_unit int_s (num 5) in
  [
    Formula.mk_imply (inv s) (Formula.mk_atom (papp (T_seq.mk_concat int_s pre s)));
    Formula.mk_imply
      (Formula.and_of [ Formula.mk_atom (papp (T_seq.mk_concat int_s pre u)); inv u ])
      goal;
  ]

let () =
  List.iter
    [
      (* refuted: s = u = empty meets every premise *)
      ("refuted goal", Formula.mk_false (), Some false);
      (* satisfied: a length is never negative *)
      ( "satisfied goal",
        Formula.geq (T_seq.mk_len int_s (sv "u")) (num 0),
        Some true );
    ]
    ~f:(fun (name, goal, expected) ->
      let phis = problem goal in
      Atomic.set PE.unknown_free_resolvents_condensed 0;
      let elim0, res0 = run ~on:false phis in
      let c0 = Atomic.get PE.unknown_free_resolvents_condensed in
      let elim1, res1 = run ~on:true phis in
      let c1 = Atomic.get PE.unknown_free_resolvents_condensed - c0 in
      check (sprintf "%s: off, no resolvent condensed" name) (c0 = 0);
      check (sprintf "%s: on, the resolvent condensed (%d)" name c1) (c1 > 0);
      let no_unknown fs =
        List.for_all fs ~f:(fun phi -> Set.is_empty (Formula.pvs_of phi))
      in
      check (sprintf "%s: both runs eliminate every unknown" name)
        (no_unknown res0 && no_unknown res1);
      check (sprintf "%s: the same unknowns eliminated" name)
        (Set.equal elim0 elim1);
      let v0 = valid res0 and v1 = valid res1 in
      check
        (sprintf "%s: the closures are valid together and as expected" name)
        (Stdlib.(v0 = v1) && Stdlib.(v0 = expected));
      ());
  printf "condense_resolvents: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
