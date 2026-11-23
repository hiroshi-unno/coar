(* Do the predicate eliminator's [fork_refused_ms] and [cvc5_retry_ms]
   (preprocessor fields [pvar_elim_fork_refused_ms], [pvar_elim_cvc5_retry_ms])
   decide a question Z3 is not asked or leaves undecided, reading only a proof?

   A validity question with a quantifier binding a sequence is refused by
   [Z3interface.may_not_return], since no solver budget holds on that shape;
   with the switch it is asked in a forked copy, in a fresh context with no Z3
   budget, killed after the smaller of the switch's and the question's budget,
   and only [`Valid] is read back.  Checked through the eliminator's own
   [check_valid] (instances with the switch at 3000 ms and off, the
   sequence-axiom fallback off in both, so that what decides is the forked
   copy alone):
   - each question below is refused by the shape test (so the check is not
     vacuous);
   - a valid refused question ([forall v. len (s ++ v) >= len s]) is answered
     valid with the switch, and undecided without it;
   - an invalid refused question ([forall v. len (s ++ v) > len s], false at
     [v = empty]) is never answered valid, on or off, and on is not
     [`Invalid] either: the copy's refutation is not read;
   - the switch-on answers come back within the kill budget plus 2 s;
   - with [cvc5_retry_ms] at 3000 ms alone (no fork, no fallback), the valid
     refused question is valid (cvc5's proof) and the invalid one undecided,
     never valid: cvc5's [sat] is not read.
   Prints one line per check and exits 1 on any failure.  Run from the
   repository root:
     dune build test/elim_undecided_retry.exe
     ./_build/default/test/elim_undecided_retry.exe *)

open Core
open Ast
open Ast.LogicOld
module Z = Z3Smt.Z3interface

let failures = ref 0

let check name ok detail =
  printf "%-60s %s  %s\n" name (if ok then "ok" else "FAIL") detail;
  Out_channel.flush stdout;
  if not ok then incr failures

let show = function
  | `Valid -> "valid"
  | `Invalid -> "invalid"
  | `Unknown -> "undecided"

module E (Sw : sig
  val fork : int option
  val cvc5 : int option
end) =
  Preprocessing.PvarEliminator.Make
    ((val Common.Debug.Config.disable))
    (struct
      let resolution_threshold = 0
      let resolution_complete_max_clauses = Int.max_value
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
      let split_seq_reads = true
      let valid_timeout = 3000
      let valid_rlimit = None
      let seq_axiom_rlimit = None
      let valid_memo = true
      let valid_memo_reasks = 4
      let valid_memo_reask_timeout = 500
      let valid_memo_reask_max_disjuncts = Int.max_value
      let valid_warm_reask_ms = None
      let valid_memo_alpha = false
      let valid_fresh_quantified = false
      let valid_defer_pure_min_disjuncts = None
      (* no sequence-axiom fallback: the native question alone is measured *)
      let seq_axiom_fallback_ms = Some 0
      let seq_axiom_fallback_once = false
      let seq_axiom_fallback_after_refusal_only = false
      let seq_axiom_fallback_charge_build = false
      let split_seq_prefix_over_concat = false
      let guarded_length_only_sequences = false
      let fork_refused_ms = Sw.fork
      let cvc5_retry_ms = Sw.cvc5
      let cvc5_retry_when_no_unknown_left = false
      let subsume_clauses = false
      let tautology_test = false
      let assign_before_cnf = false
      let merge_definitions = false
    end)

module On = E (struct
  let fork = Some 3000
  let cvc5 = None
end)

module Off = E (struct
  let fork = None
  let cvc5 = None
end)

module Cvc5 = E (struct
  let fork = None
  let cvc5 = Some 3000
end)

let timed f =
  let started = Time_float.now () in
  let r = f () in
  (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) started))

let unit_clause_solution_scope_tests () =
  let checked = ref 0 in
  let check name yes =
    incr checked;
    if not yes then failwith ("unit clause scope: " ^ name) in
  let b = Ident.Tvar "unit_clause_bool" in
  let x = Ident.Tvar "unit_clause_int" in
  let p = Ident.Pvar "unit_clause_P" in
  let bool_alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar b) [] []) in
  let solve ~positive params terms uni phi =
    let atom = Atom.mk_pvar_app p params terms in
    let ps, ns = if positive then Set.Poly.singleton atom, Set.Poly.empty
      else Set.Poly.empty, Set.Poly.singleton atom in
    Off.solution_of_unit_clause (uni, ps, ns, phi) |> snd in
  let uni x s = Map.Poly.singleton x (Logic.ExtTerm.of_old_sort s) in
  let is_closed (params, phi) =
    Evaluator.known_function_body_is_closed params (T_bool.of_formula phi) in
  let is_valid phi =
    Poly.equal (Z.check_valid ~timeout:(Some 1000) ~fresh_solver:true ~id:None Map.Poly.empty phi) `Valid in
  let all_args (params, phi) = Formula.mk_forall params phi in
  let true_bool = solve ~positive:true [T_bool.SBool] [Term.mk_var b T_bool.SBool]
    (uni b T_bool.SBool) (Formula.mk_false ()) in
  check "head-only Boolean variable closed" (is_closed true_bool);
  check "positive Boolean head forces full relation" (is_valid (all_args true_bool));
  let true_int = solve ~positive:true [T_int.SInt] [Term.mk_var x T_int.SInt]
    (uni x T_int.SInt) (Formula.mk_false ()) in
  check "head-only integer variable closed" (is_closed true_int);
  check "positive integer head forces full relation" (is_valid (all_args true_int));
  let nullary = solve ~positive:true [] [] (uni b T_bool.SBool)
    (Formula.mk_neg bool_alias) in
  check "Boolean alias pure part closed" (is_closed nullary);
  check "Boolean alias premise forces nullary true" (is_valid (snd nullary));
  let false_bool = solve ~positive:false [T_bool.SBool] [Term.mk_var b T_bool.SBool]
    (uni b T_bool.SBool) (Formula.mk_false ()) in
  check "negative Boolean head closed" (is_closed false_bool);
  check "negative Boolean head forces empty relation"
    (is_valid (Formula.mk_forall (fst false_bool) (Formula.mk_neg (snd false_bool))));
  let negative_alias = solve ~positive:false [T_bool.SBool] [Term.mk_var b T_bool.SBool]
    (uni b T_bool.SBool) bool_alias in
  check "negative Boolean alias pure part closed" (is_closed negative_alias);
  check "negative alias yields identity relation"
    (let params, phi = negative_alias in
     let v,s = List.hd_exn params in
     is_valid (Formula.mk_forall params (Formula.mk_iff phi
       (Formula.of_bool_term (Term.mk_var v s)))));
  printf "unit clause scope: %d ok, 0 failed\n" !checked

(* Raw clauses keep scalar variables separate from same-spelled function
   heads; these controls exercise admission rather than a parsed CLI route. *)
let scalar_freshening_scope_tests () =
  let count = ref 0 in
  let check_scope name yes =
    incr count;
    check name yes "scalar freshening" in
  let x = Ident.Tvar "one_sided_scope_x" in
  let y = Ident.Tvar "one_sided_scope_y" in
  let p = Ident.Pvar "one_sided_scope_FN" in
  let si = T_int.SInt in
  let vx = Term.mk_var x si and vy = Term.mk_var y si in
  let sorts = [si;si] in
  let uni = Map.Poly.of_alist_exn
    (List.map [x;y] ~f:(fun v -> v, Logic.ExtTerm.of_old_sort si)) in
  let exi = Map.Poly.singleton (Ident.pvar_to_tvar p)
    (Logic.Sort.mk_fun
      (List.map sorts ~f:Logic.ExtTerm.of_old_sort @ [Logic.BoolTerm.SBool])) in
  let atom = Atom.mk_pvar_app p sorts [vx;vy] in
  let clause phi = (uni, Set.Poly.empty, Set.Poly.singleton atom, phi) in
  let run phi =
    let clauses = Set.Poly.singleton (clause phi) in
    clauses, Off.elim_one_sided_fn_pvars exi (Set.Poly.singleton p) clauses in
  let function_term name = Term.mk_fvar_app name [si] si [T_int.zero ()] in
  let phi = Formula.eq (function_term x) vy in
  let original, result = run phi in
  check_scope "one-sided keeps an independent same-spelled function head"
    (Set.equal original result);
  let shadow = Formula.mk_forall [(x,T_bool.SBool)] (Formula.eq vx vy) in
  let original, result = run shadow in
  check_scope "one-sided keeps a different-sort shadowing binder"
    (Set.equal original result);
  let original, result = run (Formula.eq vx vy) in
  check_scope "one-sided still eliminates safe scalar parameters"
    (not (Set.equal original result));
  let refuses f = try ignore (f ()); false with Invalid_argument _ -> true in
  check_scope "unit helper refuses an independent function in the pure part"
    (refuses (fun () -> Off.solution_of_unit_clause (clause phi)));
  check_scope "unit helper refuses a different-sort shadowing binder"
    (refuses (fun () -> Off.solution_of_unit_clause (clause shadow)));
  let head_arg = Atom.mk_pvar_app p [si] [function_term x] in
  check_scope "unit helper refuses an independent function in an atom argument"
    (refuses (fun () -> Off.solution_of_unit_clause
      (uni,Set.Poly.singleton head_arg,Set.Poly.empty,Formula.mk_false ())));
  let _, (params, body) = Off.solution_of_unit_clause
    (uni,Set.Poly.singleton atom,Set.Poly.empty,Formula.mk_false ()) in
  check_scope "unit helper still closes ordinary scalar parameters"
    (Evaluator.known_function_body_is_closed params (T_bool.of_formula body));
  printf "scalar freshening scope: %d checks\n" !count

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scalar-freshening-only") then (
    scalar_freshening_scope_tests ();
    exit (if !failures = 0 then 0 else 1));
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--unit-scope-only") then (
    unit_clause_solution_scope_tests ();
    exit 0);
  scalar_freshening_scope_tests ();
  printf "Z3 version: %s\n" Z3.Version.to_string;
  On.id () := Some 7411;
  Off.id () := Some 7412;
  Cvc5.id () := Some 7413;
  let si = T_seq.SSeq T_int.SInt in
  let s = Term.mk_var (Ident.Tvar "efr_s") si in
  let v = Ident.Tvar "efr_v" in
  let vt = Term.mk_var v si in
  let len t = T_seq.mk_len T_int.SInt t in
  let cat = T_seq.mk_concat T_int.SInt s vt in
  let valid = Formula.forall [ (v, si) ] (Formula.geq (len cat) (len s)) in
  let invalid = Formula.forall [ (v, si) ] (Formula.gt (len cat) (len s)) in
  check "both questions are refused by the shape test"
    (Z.may_not_return valid && Z.may_not_return invalid)
    "";
  let r, secs = timed (fun () -> On.check_valid valid) in
  check "on: the valid refused question is valid"
    (Poly.equal r `Valid && Float.(secs < 5.))
    (sprintf "%s in %.2f s" (show r) secs);
  let r, secs = timed (fun () -> Off.check_valid valid) in
  check "off: the valid refused question is undecided" (Poly.equal r `Unknown)
    (sprintf "%s in %.2f s" (show r) secs);
  let r, secs = timed (fun () -> On.check_valid invalid) in
  check "on: the invalid refused question is undecided, never valid"
    (Poly.equal r `Unknown && Float.(secs < 5.))
    (sprintf "%s in %.2f s" (show r) secs);
  let r, secs = timed (fun () -> Off.check_valid invalid) in
  check "off: the invalid refused question is not valid"
    (not (Poly.equal r `Valid))
    (sprintf "%s in %.2f s" (show r) secs);
  let r, secs = timed (fun () -> Cvc5.check_valid valid) in
  check "cvc5: the valid refused question is valid"
    (Poly.equal r `Valid && Float.(secs < 6.))
    (sprintf "%s in %.2f s" (show r) secs);
  let r, secs = timed (fun () -> Cvc5.check_valid invalid) in
  check "cvc5: the invalid refused question is undecided, never valid"
    (Poly.equal r `Unknown)
    (sprintf "%s in %.2f s" (show r) secs);
  if !failures = 0 then printf "OK\n"
  else (
    printf "FAILED: %d\n" !failures;
    exit 1)
