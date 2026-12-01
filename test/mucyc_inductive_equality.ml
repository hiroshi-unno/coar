open Core
open Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check label b =
  if b then incr passed
  else (
    incr failed;
    eprintf "FAIL %s\n%!" label)

let () =
  let a = Ast.Ident.Svar "a" in
  let poly = Sort.SPoly (Set.Poly.singleton a, T_int.SInt) in
  let poly' = Sort.SPoly (Set.add Set.Poly.empty a, T_int.SInt) in
  let x = Ast.Ident.Tvar "x" in
  let p = Ast.Ident.Pvar "P" in
  let term sort = Term.mk_var x sort in
  let formula sort = Formula.eq (term sort) (term sort) in
  let atom sort = Atom.pvar_app_of_senv p [ (x, sort) ] in
  let cached_formula_mem = MuCyc.InductiveEntailmentSearch.cached_formula_mem in
  let dedup_folded_atoms = MuCyc.InductiveEntailmentSearch.dedup_folded_atoms in
  let phi = formula poly in
  check "a physically shared polymorphic formula is a cache hit"
    (cached_formula_mem [ phi ] phi);
  check "separately built polymorphic formulas are a total cache comparison"
    (not (cached_formula_mem [ phi ] (formula poly')));
  let atm = atom poly in
  check "a physically shared polymorphic atom is deduplicated"
    (List.length (dedup_folded_atoms [ atm; atm ]) = 1);
  check "separately built polymorphic atoms are retained conservatively"
    (List.length (dedup_folded_atoms [ atm; atom poly' ]) = 2);
  printf "MuCyc inductive equality: %d passed, %d failed\n%!" !passed !failed;
  if !failed <> 0 then exit 1
