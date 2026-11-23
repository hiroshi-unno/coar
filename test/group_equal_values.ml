(* Does opening a counterexample's equal-valued variables together as one parameter open exactly
 * the groups a clause's equations tie, and nothing a guard would remain on?
 *
 * `ExClauseSet.of_model_with_subst ~group_equal:true` (the validator's
 * `partial_model_group_equal_values`) partitions the model's substitution by value and replaces a
 * class -- or, if that is refused, a subset of it the clause's equations connect -- by one fresh
 * parameter, keeping the replacement only while every example produced stays unguarded.  On the
 * step clause [P(u) /\ u = w /\ extra => Q(w, z)] it must guarantee:
 *   - with u = w = 5, z = 7: one example, unguarded, u and w one parameter in both atoms, z kept;
 *   - a variable with a different value is not merged;
 *   - with the switch off the example is the model's point;
 *   - with [u > 3] as extra, the merge would leave a guard and is refused;
 *   - with a third variable x = 5 constrained by [x > 3], the whole class is refused and the
 *     equated pair {u, w} is still merged.
 *
 * Build and run with
 *   dune build test/group_equal_values.exe && ./_build/default/test/group_equal_values.exe *)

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
let lisrt = Logic.ExtTerm.of_old_sort isrt
let pp = Ident.Pvar "P"
let pq = Ident.Pvar "Q"

let exi_senv =
  Map.Poly.of_alist_exn
    [
      (Ident.Tvar "P", Logic.Sort.mk_fun [ lisrt; Logic.BoolTerm.SBool ]);
      (Ident.Tvar "Q", Logic.Sort.mk_fun [ lisrt; lisrt; Logic.BoolTerm.SBool ]);
    ]

let int n = T_int.mk_int (Z.of_int n)
let var x = Term.mk_var (Ident.Tvar x) isrt
let u = var "u"
let w = var "w"
let z = var "z"
let x = var "x"

(* [P(u) /\ u = w /\ extra => Q(w, z)] as a disjunction *)
let step extra =
  Formula.or_of
    [
      Formula.mk_neg (Formula.mk_atom (Atom.mk_pvar_app pp [ isrt ] [ u ]));
      Formula.mk_neg (Formula.eq u w);
      Formula.mk_neg extra;
      Formula.mk_atom (Atom.mk_pvar_app pq [ isrt; isrt ] [ w; z ]);
    ]

let vars = [ "u"; "w"; "z"; "x" ]
let senv = Map.Poly.of_alist_exn (List.map vars ~f:(fun v -> (Ident.Tvar v, lisrt)))
let values = [ ("u", 5); ("w", 5); ("z", 7); ("x", 5) ]
let model = List.map values ~f:(fun (v, n) -> ((Ident.Tvar v, isrt), Some (int n)))
let point_map = Map.Poly.of_alist_exn (List.map values ~f:(fun (v, n) -> (Ident.Tvar v, int n)))
let run ~on phi = ExClauseSet.of_model_with_subst ~group_equal:on exi_senv true (senv, phi) model
let point phi = ExClauseSet.of_subst exi_senv phi point_map

let unguarded exs =
  Set.for_all exs ~f:(fun ex ->
      Set.for_all (ExClause.exatoms_of ex) ~f:(fun a ->
          let _, cond, _ = ExAtom.to_old_formula_and_cond a in
          Formula.is_true cond))

let nparams exs = List.sum (module Int) (Set.to_list exs) ~f:(fun ex -> Map.Poly.length (ExClause.params_of ex))
let show exs = String.concat ~sep:"; " (List.map (Set.to_list exs) ~f:ExClause.str_of)
let find sub v = Map.Poly.find_exn sub (Ident.Tvar v)
let same a b = Stdlib.( = ) a b

let () =
  print_endline "=== P(u) /\\ u = w => Q(w, z); u = w = 5, z = 7";
  let phi = step (Formula.mk_true ()) in
  let sub_off, off = run ~on:false phi in
  let sub_on, on = run ~on:true phi in
  printf "     off: %s\n     on:  %s\n" (show off) (show on);
  check "off: the example is the model's point" (Set.equal off (point phi));
  check "off: substitution unchanged" (Map.Poly.equal same sub_off point_map);
  check "on: one example" (Set.length on = 1);
  check "on: unguarded" (unguarded on);
  check "on: exactly one parameter" (nparams on = 1);
  check "on: u and w are one variable" (Term.is_var (find sub_on "u") && same (find sub_on "u") (find sub_on "w"));
  check "on: z (value 7) not merged" (same (find sub_on "z") (int 7));
  (* the model's point is an instance: the parameter at 5 gives the point *)
  let back = Map.Poly.map sub_on ~f:(fun t -> if Term.is_var t then int 5 else t) in
  check "on: the model's point is an instance" (Set.equal (ExClauseSet.of_subst exi_senv phi back) off);

  print_endline "\n=== extra u > 3: the merged parameter would carry a guard";
  let phi2 = step (Formula.mk_atom (T_int.mk_gt u (int 3))) in
  let sub2, on2 = run ~on:true phi2 in
  printf "     on:  %s\n" (show on2);
  check "refused: no parameter" (nparams on2 = 0);
  check "refused: the example is the model's point" (Set.equal on2 (point phi2));
  check "refused: substitution unchanged" (Map.Poly.equal same sub2 point_map);

  print_endline "\n=== extra x > 3, x = 5 too: whole class refused, the equated pair merged";
  let phi3 = step (Formula.mk_atom (T_int.mk_gt x (int 3))) in
  let sub3, on3 = run ~on:true phi3 in
  printf "     on:  %s\n" (show on3);
  check "pair: unguarded" (unguarded on3 && Set.length on3 = 1);
  check "pair: u and w one variable" (Term.is_var (find sub3 "u") && same (find sub3 "u") (find sub3 "w"));
  check "pair: x keeps its value" (same (find sub3 "x") (int 5));
  check "pair: exactly one parameter" (nparams on3 = 1);

  printf "\n%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
