(* Do an example clause's parameters mean the same thing in all of its atoms?
 *
 * An example clause is a disjunction over atoms, and each atom carries its own parameter map and
 * guard.  The clause-level view -- `ExClause.params_of`, and `to_old_formula`, which builds the one
 * universal prefix the synthesis constraint is quantified by -- takes the UNION of those maps BY
 * NAME.  That is correct exactly when two atoms share a name only where they share the variable.
 *
 * They do, and the reason is a distinction between two functions one letter apart.  `ExAtom.canon`
 * canonicalises the parameter map's SHAPE and leaves the names alone; `ExAtom.canon_key`
 * additionally renumbers them to $c0, $c1, ... by first occurrence.  `ExClause.canon` maps the
 * first over each atom, so a clause's atoms keep their original names and the union is faithful.
 * The renaming is applied only where an atom is used as a KEY -- a truth-table row, a labeling
 * entry -- and deliberately not at construction, because doing it there cost 13 of 120 benchmarks
 * their answer inside the budget.
 *
 * THAT IS THE PROPERTY THIS TEST PINS, and it is a regression test rather than a bug report: if the
 * renaming is ever moved into `canon` for tidiness, two atoms of one clause both get $c0 and the
 * union merges two variables into one -- a clause saying `forall p. (D1 p \/ D2 p)` where the
 * example says `forall p1 p2. (D1 p1 \/ D2 p2)`, which is strictly WEAKER and costs iterations.
 * The last case makes that consequence visible by doing the renaming on purpose.
 *
 * No benchmark can state any of this: it is a property of the value a solving run builds from a
 * counterexample model, three modules below anything an input mentions.  So the atoms are built
 * here, and the counts are the ones the test constructed rather than a relation between two
 * measured quantities.
 *
 * Build and run with
 *   dune build test/exclause_params.exe && ./_build/default/test/exclause_params.exe *)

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

let pvar name arity = (Ident.Pvar name, List.init arity ~f:(fun _ -> T_int.SInt))

(* an atom with one guard-borne parameter and one that occurs only in its arguments *)
let atom_with ~guard ~own =
  let g = Ident.Tvar "g" and o = Ident.Tvar own in
  let tg = Term.mk_var g T_int.SInt and to_ = Term.mk_var o T_int.SInt in
  let params = Map.Poly.of_alist_exn [ (g, T_int.SInt); (o, T_int.SInt) ] in
  ExAtom.mk_ppapp (params, guard) (fst (pvar "P" 2)) [ T_int.SInt; T_int.SInt ] [ tg; to_ ]

let () =
  let g = Ident.Tvar "g" in
  let shared_guard = Formula.gt (Term.mk_var g T_int.SInt) (T_int.mk_int Z.zero) in

  print_endline "=== two atoms, one shared guard, an argument-only parameter each";
  let a = ExAtom.canon (atom_with ~guard:shared_guard ~own:"u") in
  let b = ExAtom.canon (atom_with ~guard:shared_guard ~own:"v") in
  let cl = ExClause.canon { ExClause.positive = Set.Poly.of_list [ a; b ]; negative = Set.Poly.empty } in
  (* The atoms were built from THREE distinct variables between them: the shared `g`, and one
     argument-only variable each.  So a faithful clause-level union has exactly three.  Comparing
     against the SUM of the atoms' counts would be wrong -- that is four, because `g` is genuinely
     shared and is rightly counted once in the union. *)
  printf "     atom a: %s\n     atom b: %s\n" (ExAtom.str_of a) (ExAtom.str_of b);
  printf "     a's params: %s\n     b's params: %s\n"
    (String.concat ~sep:"," (Map.Poly.keys (ExAtom.params_of a) |> List.map ~f:Ident.name_of_tvar))
    (String.concat ~sep:"," (Map.Poly.keys (ExAtom.params_of b) |> List.map ~f:Ident.name_of_tvar));
  let united = Map.Poly.length (ExClause.params_of cl) in
  printf "     the atoms were built from 3 distinct variables; the clause-level union has %d\n"
    united;
  check "the union has one entry per variable the atoms meant (no merging)" (united = 3);

  print_endline "\n=== the same two atoms, but their guards differ";
  let other_guard = Formula.leq (Term.mk_var g T_int.SInt) (T_int.mk_int Z.zero) in
  let a2 = ExAtom.canon (atom_with ~guard:shared_guard ~own:"u") in
  let b2 = ExAtom.canon (atom_with ~guard:other_guard ~own:"u") in
  let cl2 = ExClause.canon { ExClause.positive = Set.Poly.of_list [ a2; b2 ]; negative = Set.Poly.empty } in
  (* Both atoms are built from the SAME two variables -- `g` in the guard and `u` in the arguments
     -- so the atoms meant two between them and a faithful union has exactly two.  More than two is
     a SPLIT: one variable given two names because the two guards made the walks diverge.  The test
     states the exact number and not an inequality, since `united2 <= summed2` is 2 <= 4 and cannot
     fail whatever the code does. *)
  let united2 = Map.Poly.length (ExClause.params_of cl2) in
  printf "     the atoms were built from 2 distinct variables; the clause-level union has %d\n"
    united2;
  check "differing guards do not split a shared parameter into two names" (united2 = 2);

  print_endline "\n=== the union must not raise when two atoms' canonical names collide";
  (match
     (try Some (Map.Poly.length (ExClause.params_of cl)) with _ -> None)
   with
  | Some _ -> check "building the clause-level map does not raise" true
  | None -> check "building the clause-level map does not raise" false);

  print_endline
    "\n=== why the renaming must stay out of `canon`: do it on purpose and the union merges";
  let ak = ExAtom.canon_key a and bk = ExAtom.canon_key b in
  printf "     renamed a: %s\n     renamed b: %s\n" (ExAtom.str_of ak) (ExAtom.str_of bk);
  let clk =
    ExClause.canon
      { ExClause.positive = Set.Poly.of_list [ ak; bk ]; negative = Set.Poly.empty }
  in
  let united_k = Map.Poly.length (ExClause.params_of clk) in
  printf "     the atoms still mean 3 distinct variables; the union of the RENAMED atoms has %d\n"
    united_k;
  check "renaming per atom would merge two variables into one (so it stays at the key sites)"
    (united_k < 3);

  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
