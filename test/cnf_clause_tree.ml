(* Does [Formula.cnf_of_clause_tree] ([preprocessor.elimination.speed.cnf_clause_tree])
 * return what [Formula.cnf_of] returns, and does predicate elimination give
 * the same result with the switch on?
 *
 * Part 1: 20000 random formulas over two unknowns.  Most are trees of
 * disjunctions (left-nested as [or_of] builds them, right-nested, balanced)
 * whose leaves are pure formulas (atoms, negations, conjunctions,
 * disjunctions, a quantifier, large conjunctions physically shared between
 * formulas and the same rebuilt afresh, repeated leaves), applications of an
 * unknown and their negations; some carry a propositional constant as a leaf
 * or under a pure subtree, a conjunction that mentions an unknown (which the
 * fast path hands back to [cnf_of]), or an unknown's name used as a term
 * variable.  The two results must be equal under [Stdlib.compare], which
 * compares the sets' internal shapes too, so they are the same values built
 * by the same insertions; at least half of the formulas must be read by the
 * one-pass path (counted by a predicate of the test's own), and a mutant that
 * writes the pure part in the wrong order must be told apart.
 *
 * Part 2: the eliminator end to end on 150 random problems (facts, steps and
 * goals over four unknowns, two of which keep their clauses and two of which
 * are usually eliminated, so a second elimination round reads back the first
 * round's clauses), with the switch off and on and every fresh-name counter
 * reset before each run: the printed result formulas, the eliminated unknowns
 * and their recorded reasons must be the same strings.  No solver decides the
 * comparison (the eliminator's own validity questions do run).
 *
 *   dune build test/cnf_clause_tree.exe && ./_build/default/test/cnf_clause_tree.exe *)

open Core
open Ast
open Ast.LogicOld
module PE = Preprocessing.PvarEliminator

let int_s = T_int.SInt
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z" |]
let pick a = a.(Random.int (Array.length a))

(* ---------------------------------------------------------------- part 1 *)

let exi_old =
  Map.Poly.of_alist_exn
    [ (Ident.Tvar "P", T_bool.SBool); (Ident.Tvar "Q", T_bool.SBool) ]

let unknown_atom () =
  Formula.mk_atom
    (Atom.mk_pvar_app
       (Ident.Pvar (if Random.bool () then "P" else "Q"))
       [ int_s ]
       [ (if Random.bool () then v (pick vars) else num (Random.int 3)) ])

let big_conj i =
  Formula.and_of
    (List.init 15 ~f:(fun j ->
         Formula.leq (T_int.mk_add (v vars.(j mod 3)) (num j)) (num (i + j))))

let shared_big = Array.init 3 ~f:big_conj

let rec pure_leaf depth =
  match Random.int (if depth > 1 then 6 else 9) with
  | 0 -> Formula.geq (v (pick vars)) (num (Random.int 4))
  | 1 -> Formula.mk_neg (Formula.eq (v (pick vars)) (num (Random.int 4)))
  | 2 -> shared_big.(Random.int 3)
  | 3 -> big_conj (Random.int 3)
  | 4 ->
      Formula.forall
        [ (Ident.Tvar "b", int_s) ]
        (Formula.leq (v "b") (v (pick vars)))
  | 5 -> Formula.leq (v (pick vars)) (v (pick vars))
  | 6 -> Formula.mk_or (pure_leaf (depth + 1)) (pure_leaf (depth + 1))
  | 7 ->
      (* a constant under a pure subtree, which the fast path keeps whole *)
      Formula.mk_or (pure_leaf (depth + 1)) (Formula.mk_true ())
  | _ -> Formula.mk_and (pure_leaf (depth + 1)) (pure_leaf (depth + 1))

let odd_leaf () =
  match Random.int 5 with
  | 0 -> Formula.mk_true ()
  | 1 -> Formula.mk_false ()
  | 2 -> Formula.mk_and (unknown_atom ()) (pure_leaf 0)
  | 3 -> Formula.mk_neg (Formula.mk_true ())
  | _ ->
      (* an unknown's name used as a term variable *)
      Formula.geq (Term.mk_var (Ident.Tvar "P") int_s) (num 0)

let leaf ~odd =
  if odd && Random.int 8 = 0 then odd_leaf ()
  else
    match Random.int 4 with
    | 0 -> unknown_atom ()
    | 1 -> Formula.mk_neg (unknown_atom ())
    | _ -> pure_leaf 0

let rec build shape = function
  | [] -> Formula.mk_false ()
  | [ x ] -> x
  | xs -> (
      match shape with
      | `Left -> Formula.or_of xs
      | `Right ->
          List.reduce_exn (List.rev xs) ~f:(fun acc x -> Formula.mk_or x acc)
      | `Balanced ->
          let a, b = List.split_n xs (List.length xs / 2) in
          Formula.mk_or (build shape a) (build shape b))

let formula () =
  let odd = Random.int 3 = 0 in
  let leaves = List.init (1 + Random.int 7) ~f:(fun _ -> leaf ~odd) in
  (* a repeated leaf, physically shared or rebuilt *)
  let leaves =
    match leaves with
    | x :: _ when Random.int 4 = 0 -> leaves @ [ x ]
    | _ -> leaves
  in
  build (pick [| `Left; `Right; `Balanced |]) leaves

(* the test's own reading of "the one-pass path applies": a tree of
   disjunctions over unknown-free subtrees that are not constants and over
   signed applications of an unknown *)
let rec is_clause_tree phi =
  let unknown_free phi =
    Set.for_all (Formula.pvs_of phi) ~f:(fun (Ident.Pvar n) ->
        not (Map.Poly.mem exi_old (Ident.Tvar n)))
    && Set.for_all (Formula.tvs_of phi) ~f:(fun x -> not (Map.Poly.mem exi_old x))
  in
  let const = function
    | Formula.Atom ((Atom.True _ | Atom.False _), _)
    | Formula.UnaryOp (Not, Formula.Atom ((Atom.True _ | Atom.False _), _), _) ->
        true
    | _ -> false
  in
  if unknown_free phi then not (const phi)
  else
    match phi with
    | Formula.BinaryOp (Or, a, b, _) -> is_clause_tree a && is_clause_tree b
    | Formula.Atom (Atom.App (Predicate.Var _, _, _), _)
    | Formula.UnaryOp (Not, Formula.Atom (Atom.App (Predicate.Var _, _, _), _), _)
      ->
        true
    | _ -> false

(* the pure part in descending order *)
let mutant phi =
  Set.Poly.map (Formula.cnf_of_clause_tree exi_old phi) ~f:(fun (ps, ns, pure) ->
      (ps, ns, Formula.or_of (List.rev (Formula.disjuncts_list_of pure))))

let part1 () =
  let total = 20000 in
  let agree = ref 0 and fast = ref 0 and mutant_caught = ref false in
  let both_raise = ref 0 in
  for _ = 1 to total do
    let phi = formula () in
    if is_clause_tree phi then incr fast;
    let run f = try Ok (f exi_old phi) with e -> Error (Exn.to_string e) in
    match (run Formula.cnf_of, run Formula.cnf_of_clause_tree) with
    | Ok a, Ok b ->
        if Stdlib.compare a b = 0 then incr agree
        else printf "differs on %s\n" (Formula.str_of phi);
        if is_clause_tree phi && Stdlib.compare a (mutant phi) <> 0 then
          mutant_caught := true
    | Error e1, Error e2 when String.equal e1 e2 ->
        incr agree;
        incr both_raise
    | _ -> printf "one raised on %s\n" (Formula.str_of phi)
  done;
  printf "part 1: agree %d of %d, one-pass path %d, both raised %d, mutant caught %b\n"
    !agree total !fast !both_raise !mutant_caught;
  !agree = total && !fast * 2 > total && !mutant_caught

(* ---------------------------------------------------------------- part 2 *)

let lint = Logic.ExtTerm.of_old_sort int_s
let lbool = Logic.ExtTerm.of_old_sort T_bool.SBool
let names = [| "P"; "Q"; "R"; "S" |]
let pv i = Ident.Pvar names.(i)
let app i x = Formula.mk_atom (Atom.mk_pvar_app (pv i) [ int_s ] [ x ])

let exi_senv =
  Map.Poly.of_alist_exn
    (Array.to_list
       (Array.map names ~f:(fun n ->
            (Ident.Tvar n, Logic.Sort.mk_fun [ lint; lbool ]))))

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

let problem_formula () =
  if Random.int 6 = 0 then
    let i = Random.int 4 in
    Formula.or_of
      [
        Formula.mk_neg (app i (v "x"));
        pure ();
        app i (T_int.mk_add (v "x") (num 1));
      ]
  else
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

let reset_counters () =
  List.iter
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
    ~f:(fun c -> Atomic.set c 0)

let run on phis =
  Atomic.set PE.cnf_clause_tree on;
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
        let condense_pure_max_search_nodes = None
        let condense_pure_shape_commutative = false
        let condense_pure_inclusion_candidates = false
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
  Atomic.set PE.cnf_clause_tree false;
  ( List.map (Map.Poly.keys elim) ~f:Ident.name_of_tvar,
    List.map (Map.Poly.to_alist reasons) ~f:(fun (x, (_, n)) ->
        sprintf "%s:%d" (Ident.name_of_tvar x) n),
    List.map (Set.to_list (PCSP.Problem.old_formulas_of res)) ~f:Formula.str_of
  )

let part2 () =
  let total = 150 in
  let agree = ref 0 and eliminated = ref 0 in
  for _ = 1 to total do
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
      @ List.init (4 + Random.int 5) ~f:(fun _ -> problem_formula ())
    in
    let ((e0, _, _) as base) = run false phis in
    if not (List.is_empty e0) then incr eliminated;
    if Stdlib.(run true phis = base) then incr agree
    else printf "differs on a problem of %d formulas\n" (List.length phis)
  done;
  printf "part 2: same result on %d of %d, some unknown eliminated on %d\n"
    !agree total !eliminated;
  !agree = total && !eliminated * 2 > total

let () =
  Random.init 20261005;
  let ok1 = part1 () in
  let ok2 = part2 () in
  let ok = ok1 && ok2 in
  printf "cnf_clause_tree: %s\n" (if ok then "ok" else "FAILED");
  if not ok then exit 1
