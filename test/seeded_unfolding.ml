(* Does the seeded ground unfolding return only live instances of the clauses it is given, the
 * ones the seeds and choice values pick, and stop where its budgets say?
 *
 * The problem is the shape a termination refutation has after the reduction: a fact clause
 * [P(n)] for every input [n] (the variable named after the query's binder, as a Skolem witness
 * names it), a step [P(x) /\ x <> 0 /\ x' = c - x => P(x')] with a nondeterministic choice [c],
 * and its ranking clause [P(x) /\ x <> 0 /\ x' = c - x => WF(x, x')].  From the input 2 and the
 * choice 0 the ground graph is the lasso 2 -> -2 -> 2, whose four atoms and five instances are
 * what a labeler needs to refute well-foundedness.
 *
 * Cases: the lasso from an exact seed (atoms, instances, closure, each instance re-derived from
 * its substitution, each premise live); the same seed matched by its stem only; a seed naming no
 * variable (nothing enumerated); an input with no live step (only the fact); the atom budget
 * (truncated, never more than the budget); the combination budget; an integer division by zero
 * in a premise (that valuation skipped, the others kept); the refutation cone (a lasso kept
 * whole; a lasso behind a stem keeps the stem's forcing instances and drops the stem's acyclic
 * WF instances and a dead branch; a chain with no cycle dropped whole; nothing dropped when
 * every unknown is one the cone may not touch).
 *
 * Build and run with
 *   dune build test/seeded_unfolding.exe && ./_build/default/test/seeded_unfolding.exe *)

open Core
open Ast
open Ast.LogicOld
module SU = PCSatCommon.SeededUnfolding

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let isrt = T_int.SInt
let lsort s = Logic.ExtTerm.of_old_sort s

let exi_senv =
  Map.Poly.of_alist_exn
    [
      (Ident.Tvar "P", Logic.Sort.mk_fun [ lsort isrt; Logic.BoolTerm.SBool ]);
      (Ident.Tvar "U_P_", Logic.Sort.mk_fun [ lsort isrt; Logic.BoolTerm.SBool ]);
      ( Ident.Tvar "WF",
        Logic.Sort.mk_fun [ lsort isrt; lsort isrt; Logic.BoolTerm.SBool ] );
      ( Ident.Tvar "Q",
        Logic.Sort.mk_fun
          [ lsort isrt; lsort isrt; lsort isrt; Logic.BoolTerm.SBool ] );
    ]

let int n = T_int.mk_int (Z.of_int n)
let var n = Term.mk_var (Ident.Tvar n) isrt
let pname = ref "P"
let p t = Atom.mk_pvar_app (Ident.Pvar !pname) [ isrt ] [ t ]
let wf t1 t2 = Atom.mk_pvar_app (Ident.Pvar "WF") [ isrt; isrt ] [ t1; t2 ]

(* a clause is [phi \/ ps \/ not ns] *)
let clause vars ps ns phi =
  Clause.of_old_clause
    ( Map.Poly.of_alist_exn
        (List.map vars ~f:(fun n -> (Ident.Tvar n, lsort isrt))),
      Set.Poly.of_list ps,
      Set.Poly.of_list ns,
      phi )

(* the pure part of a step: not (x <> 0 /\ x' = c - x) *)
let step_pure =
  Formula.mk_neg
  @@ Formula.and_of
       [
         Formula.neq (var "x") (int 0);
         Formula.eq (var "x'") (T_int.mk_sub (var "c") (var "x"));
       ]

let lasso_clauses input =
  Set.Poly.of_list
    [
      clause [ input ] [ p (var input) ] [] (Formula.mk_false ());
      clause [ "x"; "x'"; "c" ] [ p (var "x'") ] [ p (var "x") ] step_pure;
      clause [ "x"; "x'"; "c" ]
        [ wf (var "x") (var "x'") ]
        [ p (var "x") ]
        step_pure;
    ]

let ints l = List.map l ~f:(fun n -> Value.Int (Z.of_int n))

let run ?(atom_budget = 1000) ?(max_combos = 64) ?(choice = [ 0 ]) ?(atoms = [])
    seeds cls =
  SU.run ~exi_senv ~atom_budget ~max_combos
    { SU.seeds; atoms; choice_values = ints choice }
    cls

let str_ex (ex, _, _) = ExClause.str_of ex

(* every instance is what [ExClauseSet.of_subst] makes of its clause at its substitution, and
   the substitution is ground on every variable of the clause *)
let rederived results =
  List.for_all results ~f:(fun (ex, sub, cl) ->
      let senv, _, _, _ = cl in
      Map.Poly.for_alli senv ~f:(fun ~key ~data:_ ->
          match Map.Poly.find sub key with
          | Some t -> Set.is_empty (Term.tvs_of t)
          | None -> false)
      && Set.mem
           (ExClauseSet.of_subst exi_senv
              (Clause.to_old_formula exi_senv cl)
              sub)
           ex)

let () =
  (* the lasso from an exact seed *)
  let res, st = run [ ("n^0_77", ints [ 2 ]) ] (lasso_clauses "n^0_77") in
  List.iter res ~f:(fun r -> printf "     %s\n" (str_ex r));
  printf "     %s\n" (SU.str_of_stats st);
  check "exact seed: 4 atoms (P 2, P -2, WF 2 -2, WF -2 2)" (st.atoms = 4);
  check "exact seed: 5 instances" (st.instances = 5 && List.length res = 5);
  check "exact seed: closure, not truncated" (Option.is_none st.truncated);
  check "exact seed: matched by name only"
    (st.matched.by_name && (not st.matched.by_stem) && not st.matched.by_atom);
  check "exact seed: every instance re-derived from its substitution"
    (rederived res);
  check "exact seed: every instance unguarded and ground"
    (List.for_all res ~f:(fun (ex, _, _) ->
         Map.Poly.is_empty (ExClause.params_of ex)));
  (* the same seed, the variable spelt as its stem *)
  let res, st = run [ ("n^0_77", ints [ 2 ]) ] (lasso_clauses "n") in
  check "stem: matched by stem" (st.matched.by_stem && not st.matched.by_name);
  check "stem: the same 5 instances" (List.length res = 5 && rederived res);
  (* the input variable renamed ([x0]): no name or stem matches, the atom pattern P(2) does *)
  let res, st =
    run
      ~atoms:[ ("P", [ Some (Value.Int (Z.of_int 2)) ]) ]
      [ ("n^0_77", ints [ 2 ]) ]
      (lasso_clauses "x0")
  in
  check "atom pattern: matched by the atom only"
    (st.matched.by_atom && (not st.matched.by_name) && not st.matched.by_stem);
  check
    "atom pattern: the 5 instances of the lasso and the fact at the choice \
     value 0"
    (List.length res = 6 && rederived res);
  (* the same pattern against the uninterpreted copy [U_P_] the reduction names *)
  pname := "U_P_";
  let cls = lasso_clauses "x0" in
  pname := "P";
  let res, st =
    run
      ~atoms:[ ("P", [ Some (Value.Int (Z.of_int 2)) ]) ]
      [ ("n", ints [ 2 ]) ]
      cls
  in
  check "atom pattern: U_P_ matched by the pattern for P"
    (st.matched.by_atom && List.length res = 6);
  (* the pattern at the original arity 2, the clauses' P keeping only the second argument *)
  let res, st =
    SU.run
      ~kept_args:(fun q ->
        if String.equal (Ident.name_of_pvar q) "P" then Some [| false; true |]
        else None)
      ~exi_senv ~atom_budget:1000 ~max_combos:64
      {
        SU.seeds = [ ("m", ints [ 5 ]) ];
        atoms =
          [
            ( "P",
              [ Some (Value.Int (Z.of_int 7)); Some (Value.Int (Z.of_int 2)) ]
            );
          ];
        choice_values = ints [ 0 ];
      }
      (lasso_clauses "x0")
  in
  check "atom pattern: projected onto the kept arguments"
    (st.matched.by_atom && List.length res = 6 && rederived res);
  (* a seed naming no variable *)
  let res, st = run [ ("m^1_3", ints [ 2 ]) ] (lasso_clauses "n") in
  check "unmatched: nothing enumerated"
    (List.is_empty res && SU.unmatched st.matched && st.atoms = 0);
  (* input 0: the fact, and no live step *)
  let res, st = run [ ("n", ints [ 0 ]) ] (lasso_clauses "n") in
  check "input 0: only the fact instance" (List.length res = 1 && st.atoms = 1);
  (* two inputs, the second a long chain the atom budget cuts *)
  let res, st =
    run ~atom_budget:3 ~choice:[ 0 ]
      [ ("n", ints [ 2; 5 ]) ]
      (lasso_clauses "n")
  in
  check "atom budget: truncated, exhausted"
    ((match st.truncated with Some _ -> true | None -> false) && st.exhausted);
  check "atom budget: at most 3 atoms and 3 instances"
    (st.atoms <= 3 && List.length res <= 3);
  check "atom budget: what it returns is still re-derived" (rederived res);
  (* combinations: the step has one free variable [c]; four choice values over budget 3 *)
  let res, st =
    run ~max_combos:3 ~choice:[ 0; 1; 2; 3 ]
      [ ("n", ints [ 2 ]) ]
      (lasso_clauses "n")
  in
  check "combinations: truncated, not exhausted, only the fact kept"
    (Option.is_some st.truncated && (not st.exhausted) && List.length res = 1);
  (* a division by zero in a premise: Q(x, y, z) <= P(x) /\ z = x div y, with y over {0, 1};
     at y = 0 the premise reads a value the theory leaves open, so that valuation is skipped *)
  let q t1 t2 t3 =
    Atom.mk_pvar_app (Ident.Pvar "Q") [ isrt; isrt; isrt ] [ t1; t2; t3 ]
  in
  let cls =
    Set.Poly.of_list
      [
        clause [ "n" ] [ p (var "n") ] [] (Formula.mk_false ());
        clause [ "x"; "y"; "z" ]
          [ q (var "x") (var "y") (var "z") ]
          [ p (var "x") ]
          (Formula.neq (var "z")
             (T_int.mk_div Value.Euclidean (var "x") (var "y")));
      ]
  in
  let res, st = run ~choice:[ 0; 1 ] [ ("n", ints [ 3 ]) ] cls in
  List.iter res ~f:(fun r -> printf "     %s\n" (str_ex r));
  printf "     %s\n" (SU.str_of_stats st);
  check "division by zero: the y = 0 valuation skipped, y = 1 kept"
    (List.length res = 2
    && List.exists res ~f:(fun (ex, _, _) ->
        String.is_substring (ExClause.str_of ex) ~substring:"Q(3, 1, 3)"));
  (* the refutation cone.  [WF] is the well-founded unknown, an edge from its first argument
     to its second; every other unknown is ordinary *)
  let role_of q ts =
    match (Ident.name_of_pvar q, ts) with
    | "WF", [ t1; t2 ] -> SU.Edge ("WF", Term.str_of t1, Term.str_of t2)
    | _ -> SU.Free
  in
  (* the lasso alone: every instance is used *)
  let res, _ = run [ ("n", ints [ 2 ]) ] (lasso_clauses "n") in
  let kept, dropped = SU.refutation_cone ~role_of res in
  check "cone: the lasso 2 -> -2 -> 2 keeps all 5 instances"
    (List.length kept = 5 && dropped = 0);
  (* a lasso behind a stem, with a dead branch: from 5, count down while x > 2
     (P and WF), then 2 -> -2 -> 2 (P and WF), and at 4 also a step to 1 that goes on
     nowhere (1 is neither above 2 nor +-2).  Instances: the fact, 3 + 3 countdown steps, 2 + 2 loop steps, 1 branch = 12.
     The cone drops the branch (P(1) only positive) and the stem's three WF instances
     (their edges 5 -> 4 -> 3 -> 2 lie on no cycle), and keeps the stem's P instances, which
     force P(2) and so the cycle's WF atoms: 8 kept, still refuted *)
  let step_wf guard next =
    Formula.mk_neg
    @@ Formula.and_of [ guard; Formula.eq (var "x'") next ]
  in
  let countdown = step_wf (Formula.gt (var "x") (int 2)) (T_int.mk_sub (var "x") (int 1)) in
  let swap =
    step_wf
      (Formula.or_of
         [ Formula.eq (var "x") (int 2); Formula.eq (var "x") (int (-2)) ])
      (T_int.mk_sub (int 0) (var "x"))
  in
  let branch = step_wf (Formula.eq (var "x") (int 4)) (int 1) in
  let cls =
    Set.Poly.of_list
      [
        clause [ "n" ] [ p (var "n") ] [] (Formula.mk_false ());
        clause [ "x"; "x'" ] [ p (var "x'") ] [ p (var "x") ] countdown;
        clause [ "x"; "x'" ] [ wf (var "x") (var "x'") ] [ p (var "x") ] countdown;
        clause [ "x"; "x'" ] [ p (var "x'") ] [ p (var "x") ] swap;
        clause [ "x"; "x'" ] [ wf (var "x") (var "x'") ] [ p (var "x") ] swap;
        clause [ "x"; "x'" ] [ p (var "x'") ] [ p (var "x") ] branch;
      ]
  in
  let res, st = run [ ("n", ints [ 5 ]) ] cls in
  printf "     %s\n" (SU.str_of_stats st);
  check "cone: stem and loop enumerate 12 instances" (List.length res = 12);
  let kept, dropped = SU.refutation_cone ~role_of res in
  List.iter kept ~f:(fun r -> printf "     kept %s\n" (str_ex r));
  let has sub = List.exists kept ~f:(fun r -> String.is_substring (str_ex r) ~substring:sub) in
  check "cone: 8 kept, 4 dropped" (List.length kept = 8 && dropped = 4);
  check "cone: the stem's P instances and the cycle's WF instances kept"
    (has "P(5)" && has "P(4)" && has "P(3)" && has "WF(2, -2)" && has "WF(-2, 2)");
  check "cone: the branch and the stem's WF instances dropped"
    ((not (has "P(1)")) && (not (has "WF(5, 4)")) && not (has "WF(3, 2)"));
  check "cone: a sublist of the input" (rederived kept);
  (* from 3 with only the countdown: a chain 3 -> 2 that closes no cycle peels away whole *)
  let cls =
    Set.Poly.of_list
      [
        clause [ "n" ] [ p (var "n") ] [] (Formula.mk_false ());
        clause [ "x"; "x'" ] [ p (var "x'") ] [ p (var "x") ] countdown;
        clause [ "x"; "x'" ] [ wf (var "x") (var "x'") ] [ p (var "x") ] countdown;
      ]
  in
  let res, _ = run [ ("n", ints [ 6 ]) ] cls in
  let kept, dropped = SU.refutation_cone ~role_of res in
  check "cone: a chain with no cycle is dropped whole"
    (List.is_empty kept && dropped = List.length res && dropped = 9);
  (* with every unknown [Fixed] nothing is dropped *)
  let kept, dropped = SU.refutation_cone ~role_of:(fun _ _ -> SU.Fixed) res in
  check "cone: Fixed atoms are never dropped"
    (List.length kept = List.length res && dropped = 0);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
