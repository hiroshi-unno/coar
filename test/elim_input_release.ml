(* Does a round of predicate elimination ([PvarEliminator.elim_pvs]) leave
 * the problem it was given collectable once it has converted it to the other
 * term representation?
 *
 * The round reads its input's formulas once, to convert them; it used to read
 * the input again at its end (its sort environment, already bound at its
 * start), and the conversion [PCSP.Problem.map_raw_exn] could read the
 * input's parameters after the map, so the input's formulas -- a copy of the
 * whole problem, as large as the eliminator's own -- stayed reachable through
 * the round.  Each of 40 random problems (facts, steps and goals over four
 * unknowns) is built so that only the problem holds its formulas, with a weak
 * pointer to each; at the hook [PvarEliminator.on_clausal_form], called as the
 * round starts its clausal form, a full major collection runs and every input
 * formula must be gone.  A control run keeps a strong reference to each
 * problem: there every formula must still be present, which shows that the
 * test sees a retained input.  A third run first passes the problem through
 * [PCSP.Problem.remove_unused_params], as the preprocessing does right before
 * the elimination: that function remembers each formula's unknown names per
 * domain until its next call, and its table must not keep them alive.
 *
 *   dune build test/elim_input_release.exe && ./_build/default/test/elim_input_release.exe *)

open Core
open Ast
open Ast.LogicOld
module PE = Preprocessing.PvarEliminator

let int_s = T_int.SInt
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z" |]
let pick a = a.(Random.int (Array.length a))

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

(* the problem of [phis], each of its formulas also put in [w]; only the
   problem holds them (the conversion makes them afresh) *)
let filled = ref 0

let build_problem w phis =
  let params = PCSP.Params.make exi_senv in
  let pcsp =
    PCSP.Problem.of_old_formulas ~params
      (Set.Poly.of_list
         (List.map phis ~f:(fun phi ->
              (Map.Poly.of_alist_exn (term_vars phi), phi))))
  in
  List.iteri (Set.to_list (PCSP.Problem.formulas_of pcsp)) ~f:(fun i (_, t) ->
      Stdlib.Weak.set w i (Some t);
      filled := i + 1);
  pcsp

(* a strong reference to the control run's problem *)
let kept : PCSP.Problem.t option ref = ref None

(* one elimination; [(formulas, present)] at the first round's hook *)
let run ?(unused_first = false) ~control phis =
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
  let n = List.length phis in
  let w = Stdlib.Weak.create n in
  let seen = ref None in
  Atomic.set PE.on_clausal_form (fun () ->
      if Option.is_none !seen then (
        Gc.full_major ();
        let present = ref 0 and total = ref 0 in
        for i = 0 to !filled - 1 do
          match Stdlib.Weak.get w i with
          | Some _ -> incr present; incr total
          | None -> incr total
        done;
        seen := Some (!total, !present)));
  filled := 0;
  let pcsp = build_problem w phis in
  (* as the preprocessing does before the elimination: its memo of each
     formula's unknown names must not keep the formulas alive *)
  let pcsp =
    if unused_first then PCSP.Problem.remove_unused_params pcsp else pcsp
  in
  if control then kept := Some pcsp;
  let _ = E.elim_pvs pcsp in
  Atomic.set PE.on_clausal_form (fun () -> ());
  kept := None;
  !seen

let () =
  Random.init 20261121;
  let total = 40 in
  let released = ref 0 and released_unused = ref 0 and retained = ref 0 and control_ok = ref 0 and reached = ref 0 in
  for k = 1 to total do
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
    (match run ~control:false phis with
    | None -> printf "problem %d: no clausal form reached\n" k
    | Some (_, 0) -> incr reached; incr released
    | Some (t, p) ->
        incr reached; incr retained;
        printf "FAIL problem %d: %d of %d input formulas still reachable at the clausal form\n" k p t);
    (match run ~unused_first:true ~control:false phis with
    | None -> ()
    | Some (_, 0) -> incr released_unused
    | Some (t, p) ->
        incr retained;
        printf "FAIL problem %d after remove_unused_params: %d of %d input formulas still reachable at the clausal form\n" k p t);
    match run ~control:true phis with
    | Some (t, p) when p = t && t > 0 -> incr control_ok
    | Some (t, p) -> printf "FAIL control %d: %d of %d present although the problem is kept\n" k p t
    | None -> ()
  done;
  printf "elim_input_release: %d of %d problems reached the clausal form; input released on %d (%d after remove_unused_params), retained on %d; control kept on %d\n"
    !reached total !released !released_unused !retained !control_ok;
  let ok = !retained = 0 && !released = !reached && !released_unused = !reached && !reached * 2 > total && !control_ok = !reached in
  printf "elim_input_release: %s\n" (if ok then "ok" else "FAILED");
  if not ok then exit 1
