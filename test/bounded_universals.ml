open Core
open Ast
open Ast.LogicOld

type pred_sym += Cell_mark

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if condition then printf "ok %s\n%!" name
  else (
    incr failures;
    printf "FAIL %s\n%!" name)

let () =
  let a = Ident.Tvar "a" in
  let i = Ident.Tvar "i" in
  let v = Ident.Tvar "v" in
  let sa = T_array.SArray (T_int.SInt, T_int.SInt) in
  let ta = Term.mk_var a sa in
  let ti = Term.mk_var i T_int.SInt in
  let tv = Term.mk_var v T_int.SInt in
  let store = T_array.mk_store T_int.SInt T_int.SInt ta ti tv in
  let mark = Formula.mk_atom (Atom.mk_app (Predicate.Psym Cell_mark) [ tv ]) in
  let phi = Formula.mk_and (Formula.eq store store) mark in
  let facts, _ = Qualifier.BoundedUniversals.facts_of [ phi ] in
  check "uninterpreted cell predicate is retained" (List.length facts = 1);
  let quals =
    Qualifier.BoundedUniversals.qualifiers ~limit:10 (facts, [ Z.of_int 4 ])
      [ (a, sa); (i, T_int.SInt) ]
  in
  check "retained cell predicate produces a qualifier" (not (List.is_empty quals));
  printf "DONE %d checks, %d failures\n%!" !checks !failures;
  if !failures <> 0 then exit 1
