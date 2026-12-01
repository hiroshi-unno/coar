(* Does class-row alignment compare owned argument sorts totally and exactly?
   The production helper is exercised directly because constructing a complete
   solution-template problem would obscure this single decision. *)
open Core
open Ast
open Ast.LogicOld

module ST = Synthesis.SolutionTemplate

let ok = ref 0
let bad = ref 0

let check name condition =
  if condition then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let () =
  let a = Ident.Svar "a" in
  let poly_left = Sort.SPoly (Set.Poly.singleton a, Sort.SVar a) in
  let poly_right = Sort.SPoly (Set.add Set.Poly.empty a, Sort.SVar a) in
  check "physical identity"
    (ST.equal_sort_lists_exact [ poly_left ] [ poly_left ]);
  check "extensionally equal polymorphic sorts"
    (ST.equal_sort_lists_exact [ poly_left ] [ poly_right ]);
  check "distinct sort"
    (not (ST.equal_sort_lists_exact [ poly_left ] [ T_int.SInt ]));
  check "distinct length"
    (not
       (ST.equal_sort_lists_exact [ poly_left ]
          [ poly_right; T_int.SInt ]));
  printf "class_row_sort_equality: %d ok, %d violations\n" !ok !bad;
  if !bad <> 0 then exit 1
