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
  let b = Ast.Ident.Svar "b" in
  let poly_a = Sort.SPoly (Set.Poly.singleton a, T_int.SInt) in
  let poly_a' = Sort.SPoly (Set.add Set.Poly.empty a, T_int.SInt) in
  let poly_b = Sort.SPoly (Set.Poly.singleton b, T_int.SInt) in
  check "a sort equals itself" (MuVal.VarRefine.equal_sort poly_a poly_a);
  check "independently built SPoly sorts compare extensionally"
    (MuVal.VarRefine.equal_sort poly_a poly_a');
  check "different SPoly binders remain different"
    (not (MuVal.VarRefine.equal_sort poly_a poly_b));
  printf "MuVal VarRefine sort equality: %d passed, %d failed\n%!" !passed
    !failed;
  if !failed <> 0 then exit 1
