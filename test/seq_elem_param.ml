(* Does opening a counterexample's sequence elements one position at a time open exactly the
 * positions the clause's pure part does not read?
 *
 * `ExClauseSet.of_model_with_subst ~partial_seq_elements:true` (the validator's
 * `partial_model_seq_elements`) replaces each element of a sequence literal in the model's
 * substitution by a fresh parameter and keeps the replacement only while every example produced
 * stays unguarded.  What it must guarantee, on a goal clause [P(v) /\ premise => false] with the
 * model v = <0, 7>:
 *   - an element the premise reads keeps its value, an element it does not read becomes a
 *     parameter, and the example stays an unguarded unit negative;
 *   - the model's point is an instance of the result;
 *   - a premise reading both elements opens nothing, one reading only the length opens both;
 *   - with the switch off the example is the model's point.
 *
 * Build and run with
 *   dune build test/seq_elem_param.exe && ./_build/default/test/seq_elem_param.exe *)

open Core
open Ast
open Ast.LogicOld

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
let ssrt = T_seq.mk_seq_sort isrt
let pv = Ident.Pvar "P"

let exi_senv =
  Map.Poly.singleton (Ident.Tvar "P")
    (Logic.Sort.mk_fun [ Logic.ExtTerm.of_old_sort ssrt; Logic.BoolTerm.SBool ])

let int n = T_int.mk_int (Z.of_int n)
let v = Term.mk_var (Ident.Tvar "v") ssrt
let nth i = T_seq.mk_nth isrt v (int i)
let lit es = Evaluator.seq_of_elems isrt (List.map es ~f:int)

(* the goal clause [not P(v) \/ not premise], as the validator meets it *)
let goal premise =
  Formula.or_of [ Formula.mk_neg (Formula.mk_atom (Atom.mk_pvar_app pv [ ssrt ] [ v ])); Formula.mk_neg premise ]

let senv = Map.Poly.singleton (Ident.Tvar "v") (Logic.ExtTerm.of_old_sort ssrt)
let model = [ ((Ident.Tvar "v", ssrt), Some (lit [ 0; 7 ])) ]

let run ~on premise =
  ExClauseSet.of_model_with_subst ~partial_seq_elements:on exi_senv true (senv, goal premise) model

let unguarded_unit_negative ex =
  ExClause.is_unit_negative ex
  && Set.for_all (ExClause.exatoms_of ex) ~f:(fun a ->
         let _, cond, _ = ExAtom.to_old_formula_and_cond a in
         Formula.is_true cond)

let nparams exs = List.sum (module Int) (Set.to_list exs) ~f:(fun ex -> Map.Poly.length (ExClause.params_of ex))
let show exs = String.concat ~sep:"; " (List.map (Set.to_list exs) ~f:ExClause.str_of)

let point premise =
  ExClauseSet.of_subst exi_senv (goal premise) (Map.Poly.singleton (Ident.Tvar "v") (lit [ 0; 7 ]))

let () =
  print_endline "=== goal reads element 0 only: nth v 0 = 0; model v = <0, 7>";
  let p0 = Formula.eq (nth 0) (int 0) in
  let sub_off, off = run ~on:false p0 in
  let sub_on, on = run ~on:true p0 in
  printf "     off: %s\n     on:  %s\n" (show off) (show on);
  check "off: the example is the model's point" (Set.equal off (point p0));
  check "off: no parameter" (nparams off = 0);
  check "off: substitution unchanged" (Map.Poly.equal Stdlib.( = ) sub_off (Map.Poly.singleton (Ident.Tvar "v") (lit [ 0; 7 ])));
  check "on: one example" (Set.length on = 1);
  check "on: an unguarded unit negative" (Set.for_all on ~f:unguarded_unit_negative);
  check "on: exactly one parameter" (nparams on = 1);
  (match Evaluator.seq_elems_of (Map.Poly.find_exn sub_on (Ident.Tvar "v")) with
  | Some [ e0; e1 ] ->
      check "on: element 0 keeps its value" (Stdlib.( = ) e0 (int 0));
      check "on: element 1 is a variable" (Term.is_var e1)
  | _ -> check "on: the value is still a 2-element literal" false);
  (* the model's point is an instance: the opened element put back at 7 gives the point *)
  let back =
    Map.Poly.map sub_on ~f:(fun t ->
        match Evaluator.seq_elems_of t with
        | Some [ e0; e1 ] when Term.is_var e1 -> Evaluator.seq_of_elems isrt [ e0; int 7 ]
        | _ -> t)
  in
  check "on: the model's point is an instance" (Set.equal (ExClauseSet.of_subst exi_senv (goal p0) back) off);

  print_endline "\n=== goal reads both elements: nth v 0 = 0 /\\ nth v 1 = 7";
  let p01 = Formula.and_of [ p0; Formula.eq (nth 1) (int 7) ] in
  let _, on2 = run ~on:true p01 in
  printf "     on:  %s\n" (show on2);
  check "nothing opened" (nparams on2 = 0);
  check "the example is the model's point" (Set.equal on2 (point p01));

  print_endline "\n=== goal reads only the length: len v = 2";
  let pl = Formula.eq (T_seq.mk_len isrt v) (int 2) in
  let _, on3 = run ~on:true pl in
  printf "     on:  %s\n" (show on3);
  check "both elements opened" (nparams on3 = 2);
  check "unguarded unit negative" (Set.for_all on3 ~f:unguarded_unit_negative);

  print_endline "\n=== goal-only mode: the goal negative is opened, a fact positive stays ground";
  let run_go phi =
    ExClauseSet.of_model_with_subst ~partial_seq_elements:true ~partial_seq_elements_goal_only:true
      exi_senv true (senv, phi) model
  in
  let sub_g, go = run_go (goal p0) in
  printf "     goal: %s\n" (show go);
  (* fresh parameter names differ between calls, so compare the shape *)
  check "goal-only: goal opened at one position" (nparams go = 1 && Set.for_all go ~f:unguarded_unit_negative);
  (match Evaluator.seq_elems_of (Map.Poly.find_exn sub_g (Ident.Tvar "v")) with
  | Some [ e0; e1 ] -> check "goal-only: element 0 kept, element 1 opened" (Stdlib.( = ) e0 (int 0) && Term.is_var e1)
  | _ -> check "goal-only: the value is still a 2-element literal" false);
  (* the fact clause [nth v 0 = 0 => P(v)] *)
  let fact = Formula.or_of [ Formula.mk_atom (Atom.mk_pvar_app pv [ ssrt ] [ v ]); Formula.mk_neg p0 ] in
  let fact_point = ExClauseSet.of_subst exi_senv fact (Map.Poly.singleton (Ident.Tvar "v") (lit [ 0; 7 ])) in
  let _, fact_plain =
    ExClauseSet.of_model_with_subst ~partial_seq_elements:true exi_senv true (senv, fact) model
  in
  let sub_f, fact_go = run_go fact in
  printf "     fact (plain): %s\n     fact (goal-only): %s\n" (show fact_plain) (show fact_go);
  check "plain switch opens the fact positive" (nparams fact_plain = 1);
  check "goal-only: fact positive is the model's point" (Set.equal fact_go fact_point);
  check "goal-only: fact positive has no parameter" (nparams fact_go = 0);
  check "goal-only: fact substitution unchanged"
    (Map.Poly.equal Stdlib.( = ) sub_f (Map.Poly.singleton (Ident.Tvar "v") (lit [ 0; 7 ])));

  printf "\n%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
