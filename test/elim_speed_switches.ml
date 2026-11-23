(* Do the five exact speedups of predicate elimination leave its result
 * exactly as it is?
 *
 *   [Interned] of [preprocessor.elimination.subsume]     ([ClauseSubsume.reduce_interned])
 *   [preprocessor.elimination.speed.cnf_shared_fvs]            ([ClauseOld.reduce_sort_map_shared])
 *   [preprocessor.elimination.speed.resolution_atom_pvs_memo]  (a physical memo of [Atom.pvs_of])
 *   [Persistent] of [preprocessor.elimination.subsume]   ([ClauseSubsume.reduce_persistent])
 *   [preprocessor.elimination.speed.reuse_unassigned_cnf]      (a formula's clauses kept from the
 *                                                  first clausal form when the
 *                                                  bounds' assignment leaves it as it was)
 *
 * The eliminator is run end to end on 150 random problems over four unknowns
 * (facts, steps and goals whose bodies are disjunctions of conjunctions, so
 * the normal form multiplies clauses, with large pure disjuncts shared between
 * formulas), once with every switch off and once with each switch on alone and
 * with all five on.  Every fresh-name counter is reset before each run, so
 * equal results print equally: the printed formulas of the result, the
 * unknowns eliminated and their recorded reasons must be the same strings,
 * and every fresh-name counter must end at the same value.
 * Two unknowns get a fact, a loop and a goal each, and some random formulas
 * are self-loops, so a quarter of the results at least keep an unknown and
 * are not merely a set of pure formulas.
 * Subsumption and elimination must happen on most problems, so the agreement
 * is not vacuous.  No solver decides the comparison (the eliminator's own
 * validity questions do run).
 *
 *   dune build test/elim_speed_switches.exe && ./_build/default/test/elim_speed_switches.exe *)

open Core
open Ast
open Ast.LogicOld
module PE = Preprocessing.PvarEliminator

let int_s = T_int.SInt
let lint = Logic.ExtTerm.of_old_sort int_s
let lbool = Logic.ExtTerm.of_old_sort T_bool.SBool
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let names = [| "P"; "Q"; "R"; "S" |]
let pv i = Ident.Pvar names.(i)
let app i x = Formula.mk_atom (Atom.mk_pvar_app (pv i) [ int_s ] [ x ])
let vars = [| "x"; "y"; "z" |]
let pick a = a.(Random.int (Array.length a))

let exi_senv =
  Map.Poly.of_alist_exn
    (Array.to_list
       (Array.map names ~f:(fun n ->
            (Ident.Tvar n, Logic.Sort.mk_fun [ lint; lbool ]))))

(* large pure formulas, physically shared between the problem's formulas *)
let big =
  Array.init 4 ~f:(fun i ->
      Formula.and_of
        (List.init 12 ~f:(fun j ->
             Formula.leq (T_int.mk_add (v vars.(j mod 3)) (num j)) (num (i + j)))))

let pure () =
  match Random.int 4 with
  | 0 -> big.(Random.int 4)
  | 1 -> Formula.mk_neg big.(Random.int 4)
  | 2 -> Formula.geq (v (pick vars)) (num (Random.int 5))
  | _ -> Formula.eq (v (pick vars)) (T_int.mk_add (v (pick vars)) (num 1))

let conj () =
  Formula.and_of
    (List.init
       (1 + Random.int 2)
       ~f:(fun _ ->
         if Random.int 3 = 0 then app (Random.int 4) (v (pick vars))
         else pure ()))

(* a clause-like formula: negated applications and negated conjunctions (a
   body) and a head application; the negations are pushed in before the
   normal form, so a negated conjunction holding an application multiplies
   the clauses *)
let formula () =
  if Random.int 6 = 0 then
    (* a self-loop, which keeps its unknown out of resolution *)
    let i = Random.int 4 in
    Formula.or_of
      [
        Formula.mk_neg (app i (v "x"));
        pure ();
        app i (T_int.mk_add (v "x") (num 1));
      ]
  else
    (* a body of negated applications and conjunctions, and most often a
       head application, so that most problems are satisfiable *)
    Formula.nnf_of
    @@ Formula.or_of
         (List.init (Random.int 2) ~f:(fun _ ->
              Formula.mk_neg (app (Random.int 4) (v (pick vars))))
         @ List.init (1 + Random.int 2) ~f:(fun _ -> Formula.mk_neg (conj ()))
         @
         if Random.int 5 = 0 then []
         else [ app (Random.int 4) (T_int.mk_add (v (pick vars)) (num 1)) ])

let term_vars phi =
  Set.to_list (Formula.sort_env_of phi)
  |> List.filter ~f:(fun (x, _) ->
      not (Array.mem names (Ident.name_of_tvar x) ~equal:String.equal))

let counters =
  Ident.
    [
      tvar_count;
      dontcare_count;
      dummy_tvar_count;
      svar_count;
      evar_count;
      rvar_count;
      pvar_count;
      parameter_cout;
      head_arg_count;
    ]

let reset_counters () = List.iter counters ~f:(fun c -> Atomic.set c 0)

(* every fresh-name counter at the end of the last [run] *)
let draws : int list ref = ref []

let switches =
  PE.
    [
      ClauseSubsume.interned;
      cnf_shared_fvs;
      resolution_atom_pvs_memo;
      ClauseSubsume.persistent;
      reuse_unassigned_cnf;
    ]

let run on phis =
  List.iter2_exn switches on ~f:Atomic.set;
  let module E =
    PE.Make
      ((val Common.Debug.Config.disable))
      (struct
        let resolution_threshold = 4
        let resolution_complete_max_clauses = 0
        let resolution_complete_prebound = false
        let resolution_complete_early_exit = false
        let resolution_complete_budget_ms = None
        let resolution_complete_skip_recursive = false
        let propagate_lb_ub = false
        let fp_arith_bound_questions = true
        let condense_resolvents = true
        let condense_resolvents_by_predicate = false
        let condense_pure_resolvents = false
        let condense_pure_min_side_size = None
        let condense_pure_unknown_free_resolvents = false
        let condense_pure_max_checks = 20_000
        let condense_pure_shape_candidates = false
        let condense_pure_shape_commutative = false
        let condense_pure_inclusion_candidates = false
        let condense_pure_max_search_nodes = None
        let condense_pure_memo_failures = false
        let split_seq_reads = false
        let valid_timeout = 2000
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
        let subsume_clauses = true
        let tautology_test = true
        let assign_before_cnf = true
        let merge_definitions = false
      end)
  in
  reset_counters ();
  let params = PCSP.Params.make exi_senv in
  let pcsp =
    PCSP.Problem.of_old_formulas ~params
      (Set.Poly.of_list
         (List.map phis ~f:(fun phi ->
              (Map.Poly.of_alist_exn (term_vars phi), phi))))
  in
  let (elim, reasons, _, _), res = E.elim_pvs pcsp in
  List.iter switches ~f:(fun s -> Atomic.set s false);
  draws := List.map counters ~f:Atomic.get;
  ( List.map (Map.Poly.keys elim) ~f:Ident.name_of_tvar,
    List.map (Map.Poly.to_alist reasons) ~f:(fun (x, (_, n)) ->
        sprintf "%s:%d" (Ident.name_of_tvar x) n),
    List.map (Set.to_list (PCSP.Problem.old_formulas_of res)) ~f:Formula.str_of
  )

let () =
  Random.init 20261005;
  let configs =
    [
      ("interned", [ true; false; false; false; false ]);
      ("shared_fvs", [ false; true; false; false; false ]);
      ("atom_pvs_memo", [ false; false; true; false; false ]);
      ("persistent", [ false; false; false; true; false ]);
      ("reuse_cnf", [ false; false; false; false; true ]);
      ("all five", [ true; true; true; true; true ]);
    ]
  in
  let total = 150 in
  let agree = List.map configs ~f:(fun _ -> ref 0) in
  let eliminated = ref 0 and sensitive = ref 0 and reused = ref 0 in
  for _ = 1 to total do
    (* [P] and [Q] each get a fact, a loop and a goal, which keep them out
       of every elimination rule; the random formulas come on top *)
    let skeleton i =
      let x = v "x" in
      Formula.
        [
          mk_or (mk_neg (eq x (num 0))) (app i x);
          nnf_of
            (mk_or
               (mk_neg (and_of [ app i x; leq x (num 9) ]))
               (app i (T_int.mk_add x (num 1))));
          mk_or (mk_neg (app i x)) (leq x (num 10));
        ]
    in
    let phis =
      skeleton 0 @ skeleton 1
      @ List.init (4 + Random.int 5) ~f:(fun _ -> formula ())
    in
    let ((e0, _, _) as base) = run [ false; false; false; false; false ] phis in
    if not (List.is_empty e0) then incr eliminated;
    (* a result that still mentions an unknown *)
    let _, _, fs = base in
    if Option.is_some (Sys.getenv "SHOW") then List.iter fs ~f:print_endline;
    if
      List.exists fs ~f:(fun f ->
          Array.exists names ~f:(fun n ->
              String.is_substring f ~substring:(n ^ " ")))
    then incr sensitive;
    let base_draws = !draws in
    List.iter2_exn configs agree ~f:(fun (name, on) cnt ->
        let reused0 = Atomic.get PE.reused_unassigned_cnf in
        let r = run on phis in
        if Atomic.get PE.reused_unassigned_cnf > reused0 then incr reused;
        if Stdlib.(r = base && !draws = base_draws) then incr cnt
        else
          printf "differs with %s on a problem of %d formulas\n" name
            (List.length phis))
  done;
  List.iter2_exn configs agree ~f:(fun (name, _) cnt ->
      printf "%s: same result on %d of %d\n" name !cnt total);
  printf "some unknown eliminated: %d of %d\n" !eliminated total;
  printf "result still mentions an unknown: %d of %d\n" !sensitive total;
  (* the second clausal form after an assignment, with a formula served
     from the first, on some problems: the reuse is not vacuous *)
  printf "runs reusing a formula's clauses: %d\n" !reused;
  (* why the reuse keeps the clause set but not, in general, the fresh-name
     counter: the tautology test simplifies a clause's atoms, and the
     simplifier draws a fresh index for an equation between two array
     lambdas (extensionality), so a formula served from the first clausal
     form skips that draw.  The random problems above have no such atom,
     so their counters agree too. *)
  let lam x body = T_array.mk_lambda (Ident.Tvar x, int_s) int_s body in
  (* two lambdas that are not alpha-equivalent: equal ones are decided
     without the extensional rule *)
  let lam_eq =
    Formula.mk_atom
      (T_bool.mk_eq (lam "a" (v "a")) (lam "b" (T_int.mk_add (v "b") (num 1))))
  in
  let before = Atomic.get Ident.tvar_count in
  ignore
    (PE.ClauseTautology.clause_is_tautology
       (Map.Poly.empty, Set.Poly.empty, Set.Poly.empty, lam_eq)
      : bool);
  let tautology_draws = Atomic.get Ident.tvar_count > before in
  printf "the tautology test draws a fresh name on a lambda equation: %b\n"
    tautology_draws;
  let ok =
    tautology_draws
    && List.for_all agree ~f:(fun c -> !c = total)
    && !reused > 0
    && !eliminated * 2 > total
    && !sensitive * 4 > total
  in
  printf "elim_speed_switches: %s\n" (if ok then "ok" else "FAILED");
  if not ok then exit 1
