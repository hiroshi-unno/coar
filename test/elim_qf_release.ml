(* Does a round of predicate elimination ([PvarEliminator.elim_pvs]) let go of
 * each formula it puts in clausal form, once no later clausal form of the
 * round will read it?
 *
 * The round removes the formulas' quantifiers and then builds their clauses
 * one formula at a time.  With [assign_before_cnf] it builds them a second
 * time from the same formulas, so it must keep them; without it nothing reads
 * them again, and it used to keep every one to the end of the round anyway
 * (the set it read them from, the closures around it, a memo nothing would
 * ask).  Each of 40 random problems (facts, steps and goals over four
 * unknowns, every formula applying an unknown in its top disjunction, so that
 * no clause holds a formula's root) is eliminated with [assign_before_cnf]
 * off; a weak pointer is taken to each formula as the first clausal form
 * starts ([PvarEliminator.on_quantifier_free]), and after each formula's
 * clauses are built ([PvarEliminator.on_formula_clausal_form]) a full major
 * collection runs: exactly the formulas not yet put in clausal form must
 * still be present.  The same holds at the steps of each formula's own
 * clausal form (after its unknowns' Boolean equalities are expanded, after the
 * clausal form, after the sort maps): the formula itself is gone there, since
 * only its rewritten body is read.  A control run with [assign_before_cnf] on must find
 * every formula present at each of those points, which shows that the test
 * sees a formula that is kept.
 *
 *   dune build test/elim_qf_release.exe && ./_build/default/test/elim_qf_release.exe *)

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

let term_vars phi =
  Set.to_list (Formula.sort_env_of phi)
  |> List.filter ~f:(fun (x, _) ->
      not (Array.mem names (Ident.name_of_tvar x) ~equal:String.equal))

(* every formula applies an unknown in its top disjunction *)
let problem_formula () =
  Formula.nnf_of
  @@ Formula.or_of
       (List.init (Random.int 2) ~f:(fun _ ->
            Formula.mk_neg (app (Random.int 4) (v (pick vars))))
       @ List.init (1 + Random.int 2) ~f:(fun _ -> Formula.mk_neg (conj ()))
       @ [ app (Random.int 4) (T_int.mk_add (v (pick vars)) (num 1)) ])

let problem phis =
  let params = PCSP.Params.make exi_senv in
  PCSP.Problem.of_old_formulas ~params
    (Set.Poly.of_list
       (List.map phis ~f:(fun phi ->
            (Map.Poly.of_alist_exn (term_vars phi), phi))))

(* one elimination; per formula of the first clausal form, in the order it is
   built, [(present, formulas)] after its clauses are built *)
(* per step of the release run: checks, checks at which the current formula
   was present, and earlier formulas present beyond the expected ones (summed);
   printed as a diagnostic *)
let steps : (string, int * int * int) Hashtbl.t = Hashtbl.create (module String)

let run ~assign phis =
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
        let assign_before_cnf = assign
        let merge_definitions = false
      end)
  in
  let w = ref None and n = ref 0 and calls = ref 0 and seen = ref [] in
  Atomic.set PE.on_quantifier_free (fun s ->
      if Option.is_none !w then (
        let a = Stdlib.Weak.create (max 1 (Set.length s)) in
        List.iteri (Set.to_list s) ~f:(fun i phi -> Stdlib.Weak.set a i (Some phi));
        n := Set.length s;
        w := Some a));
  Atomic.set PE.on_formula_clausal_form (fun stage ->
      match !w with
      | Some a when !calls < !n ->
          if String.equal stage "built" then incr calls;
          Gc.full_major ();
          let present = ref 0 and current = ref false in
          (* [cur]: the formula being put in clausal form at an earlier step,
             the one just built at "built" *)
          let cur = if String.equal stage "built" then !calls - 1 else !calls in
          for i = 0 to !n - 1 do
            if Option.is_some (Stdlib.Weak.get a i) then (
              incr present;
              if i = cur then current := true)
          done;
          if String.equal stage "built" then seen := (!present, !n) :: !seen;
          let c, k, e =
            Option.value (Hashtbl.find steps stage) ~default:(0, 0, 0)
          in
          if not assign then
          Hashtbl.set steps ~key:stage
            ~data:
              ( c + 1,
                (k + if !current then 1 else 0),
                e + (!present - (if !current then 1 else 0) - (!n - cur - 1)) )
      | _ -> ());
  let _ = E.elim_pvs (problem phis) in
  Atomic.set PE.on_quantifier_free (fun _ -> ());
  Atomic.set PE.on_formula_clausal_form (fun _ -> ());
  List.rev !seen

let () =
  Random.init 20261122;
  Atomic.set PE.reuse_unassigned_cnf true;
  let total = 40 in
  let reached = ref 0 and released = ref 0 and retained = ref 0
  and checks = ref 0 and control_ok = ref 0 in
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
    (match run ~assign:false phis with
    | [] -> printf "problem %d: no clausal form reached\n" k
    | seen ->
        incr reached;
        let bad =
          List.filter_mapi seen ~f:(fun i (present, n) ->
              incr checks;
              if present = n - (i + 1) then None else Some (i + 1, present, n))
        in
        if List.is_empty bad then incr released
        else (
          incr retained;
          List.iter bad ~f:(fun (j, present, n) ->
              printf
                "FAIL problem %d: after %d of %d formulas in clausal form, %d \
                 present (%d expected)\n"
                k j n present (n - j))));
    match run ~assign:true phis with
    | [] -> ()
    | seen ->
        if List.for_all seen ~f:(fun (present, n) -> present = n && n > 0) then
          incr control_ok
        else printf "FAIL control %d: a formula was let go although a second clausal form reads it\n" k
  done;
  printf
    "elim_qf_release: %d of %d problems reached the clausal form; formulas let \
     go as built on %d (%d checks), retained on %d; control kept on %d\n"
    !reached total !released !checks !retained !control_ok;
  (* at every step of a formula's clausal form, the formula itself must be
     gone already (only its rewritten body is read there), and no formula
     built earlier may be present *)
  let held_during =
    Hashtbl.fold steps ~init:0 ~f:(fun ~key:_ ~data:(_, k, e) acc -> acc + k + e)
  in
  if held_during > 0 then
    printf "FAIL: %d formula(s) present while or after their clausal form was built\n"
      held_during;
  let ok =
    !retained = 0 && !released = !reached && !reached * 2 > total
    && !control_ok = !reached && held_during = 0
    && Hashtbl.length steps = 4
  in
  Hashtbl.iteri steps ~f:(fun ~key ~data:(c, k, e) ->
      printf
        "elim_qf_release: step %s: %d checks, the current formula present at \
         %d, earlier formulas present beyond the expected: %d\n"
        key c k e);
  printf "elim_qf_release: %s\n" (if ok then "ok" else "FAILED");
  if not ok then exit 1
