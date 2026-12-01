(* MuVal's non-termination witness search matches dual-solution parameters and
   in-scope variables by sort.  Polymorphic sorts contain a [Set.Poly]
   comparator closure and therefore cannot be compared with polymorphic
   equality.  This check keeps the comparison extensional and the candidate
   mapping total. *)
open Core
open Ast.LogicOld
module N = MuVal.Nontermination
module P = MuCyc.Problem

let passed = ref 0
let failed = ref 0

let check name condition =
  if condition then incr passed
  else (
    incr failed;
    printf "FAILED: %s\n%!" name)

let svar name = Ast.Ident.Svar name
let tvar name = Ast.Ident.Tvar name
let poly vars body = Sort.SPoly (Set.Poly.of_list (List.map vars ~f:svar), body)

let () =
  let p12 = poly [ "a"; "b" ] T_int.SInt in
  let p21 = poly [ "b"; "a" ] T_int.SInt in
  let p_real = poly [ "a"; "b" ] T_real.SReal in
  let p_other = poly [ "a"; "c" ] T_int.SInt in
  check "extensionally equal polymorphic sorts" (N.equal_sort p12 p21);
  check "different polymorphic bodies" (not (N.equal_sort p12 p_real));
  check "different quantified variables" (not (N.equal_sort p12 p_other));
  check "MuCyc accepts an extensionally equal predicate signature"
    (P.equal_sorts [ p12 ] [ p21 ]);
  check "MuCyc rejects a different predicate signature"
    (not (P.equal_sorts [ p12 ] [ p_real ]));
  let x = tvar "x" and y = tvar "y" in
  check "mapping accepts an extensionally equal copied sort"
    (match N.mappings [ (x, p12) ] [ (y, p21) ] 8 with
    | [ [ (x', Term.Var (y', s, _)) ] ] ->
        Ast.Ident.tvar_equal x x' && Ast.Ident.tvar_equal y y'
        && N.equal_sort s p21
    | _ -> false);
  check "mapping rejects a different polymorphic sort"
    (List.is_empty (N.mappings [ (x, p12) ] [ (y, p_real) ] 8));
  printf "%d passed, %d failed\n%!" !passed !failed;
  if !failed <> 0 then exit 1
