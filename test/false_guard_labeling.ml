(* Can instantiation turn sound parametric examples into a propositional refutation?
 *
 * A parametric example atom is `[cond] P(t)`, read `forall params. cond => P(t)` (positive) or
 * `forall params. cond => not P(t)` (negative).  The labeling phase instantiates every parameter at
 * a default point that does not read the guard -- an integer parameter becomes 0 -- and keeps the
 * guard, simplified, inside the atom.  Where the guard constrains the parameter, it becomes
 * `false`, and the atom `[false] P(0, 0)` claims nothing.  But it is still a key, and the
 * propositional encoding gives each key one variable, so two such atoms from DIFFERENT examples
 * are one variable: `false => P(t)` and `false => not P(t)` become `p` and `not p`.
 *
 * The three examples below are the chain a satisfiable Horn problem was refuted with (a loop over
 * `P(x, d)`; the invariant `x >= 1` satisfies all three), found when counterexample values the
 * problem does not state were opened as parameters.  Each example is a consequence of its clause
 * and the per-example checks pass it rightly; what was wrong is the encoding, and the refutation
 * checker replayed the same encoding and certified it.
 *
 *   positive   [-1 + $1 >= 0] P($1, 0)
 *   undecided  [-2 + $1 >= 0] P($1, 0) => [-2 + $1 >= 0] P($1, 1)
 *   negative   [$1 != 0] P(0, 1)
 *
 * What is held: the instances are the colliding `[false]` keys (the hazard is real, so the other
 * checks are not vacuous); `ExAtom.guard_is_false` and `ExClause.has_false_guard` recognise them
 * and nothing else -- not a satisfiable guard, not an unguarded atom, not a false pure literal
 * (an `FCon` is a disjunct, not a guard); and the witness checker, given these examples as a
 * labeling refutation, does not pass it.
 *
 * Build and run with
 *   dune build test/false_guard_labeling.exe && ./_build/default/test/false_guard_labeling.exe *)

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

let sorts = [ T_int.SInt; T_int.SInt ]
let pv = Ident.Pvar "P"
let p1 = Ident.Tvar "$1"
let v1 = Term.mk_var p1 T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let params = Map.Poly.singleton p1 T_int.SInt
let atom guard args = ExAtom.mk_ppapp (params, guard) pv sorts args

(* [-k + $1 >= 0] *)
let at_least k = Formula.geq v1 (int k)
let pos = { ExClause.positive = Set.Poly.singleton (atom (at_least 1) [ v1; int 0 ]); negative = Set.Poly.empty }

let und =
  {
    ExClause.positive = Set.Poly.singleton (atom (at_least 2) [ v1; int 1 ]);
    negative = Set.Poly.singleton (atom (at_least 2) [ v1; int 0 ]);
  }

let neg =
  {
    ExClause.positive = Set.Poly.empty;
    negative = Set.Poly.singleton (atom (Formula.neq v1 (int 0)) [ int 0; int 1 ]);
  }

let () =
  print_endline "=== the hazard: the default instances are [false] keys, and they collide";
  let inst cl = ExClause.instantiate (ExClause.canon cl) in
  let ipos = inst pos and iund = inst und and ineg = inst neg in
  printf "     %s\n     %s\n     %s\n" (ExClause.str_of ipos) (ExClause.str_of iund)
    (ExClause.str_of ineg);
  let only s = Set.choose_exn s in
  check "the positive's instance has a false guard" (ExAtom.guard_is_false (only ipos.positive));
  check "the negative's instance has a false guard" (ExAtom.guard_is_false (only ineg.negative));
  check "the undecided's instance has a false guard" (ExClause.has_false_guard iund);
  check "the positive's instance is the undecided's body key"
    (ExAtom.equal (only ipos.positive) (only iund.negative));
  check "the undecided's head key is the negative's instance"
    (ExAtom.equal (only iund.positive) (only ineg.negative));

  print_endline "\n=== what is not a false guard";
  check "an uninstantiated guarded atom" (not (ExAtom.guard_is_false (only pos.positive)));
  check "an unguarded atom"
    (not (ExAtom.guard_is_false (ExAtom.mk_papp pv sorts [ int 0; int 1 ])));
  check "a guard true at the instance becomes an unguarded atom, not a false one"
    (let e = { neg with negative = Set.Poly.singleton (atom (Formula.leq v1 (int 5)) [ int 0; int 1 ]) } in
     not (ExClause.has_false_guard (inst e)));
  check "a false pure literal is a disjunct, not a guard"
    (not (ExAtom.guard_is_false (ExAtom.mk_fcon (Map.Poly.empty, Formula.mk_false ()))));

  print_endline "\n=== the refutation checker, given these three examples as a labeling refutation";
  let ex clause =
    { PCSatCommon.UnsatWitness.clause; sources = []; derivation = None; parents = [] }
  in
  let senv = Map.Poly.singleton (Ident.pvar_to_tvar pv) (Logic.Sort.mk_fun [ Logic.ExtTerm.SInt; Logic.ExtTerm.SInt; Logic.ExtTerm.SBool ]) in
  let w =
    PCSatCommon.UnsatWitness.make senv
      (PCSatCommon.UnsatWitness.Labeling
         { positives = [ ex pos ]; negatives = [ ex neg ]; undecided = [ ex und ]; lemmas = [] })
  in
  let pcsp = PCSP.Problem.of_clauses ~params:(PCSP.Params.make senv) Set.Poly.empty in
  let r = PCSat.WitnessChecker.check_unsat_witness ~id:None pcsp w in
  print_endline ("     " ^ PCSat.WitnessChecker.str_of_report "unsat" r);
  (* each example has no recorded derivation, so three of the outcomes are "unchecked"; the fourth
     is the labeling problem itself, and it must not be a pass *)
  check "the labeling problem is not passed" (r.passed = 0);
  check "it is refused as satisfiable once the false-guard instances are removed"
    (List.exists r.failed ~f:(String.is_substring ~substring:"guard is false"));

  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
