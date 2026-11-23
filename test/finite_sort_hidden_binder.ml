open Core
open Ast
open Ast.LogicOld

let answer phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~fresh_solver:true
      ~id:None Map.Poly.empty phi
  with
  | `Valid -> "valid"
  | `Invalid _ -> "invalid"
  | _ -> "undecided"

let passed = ref 0
let failed = ref 0

let check label ok =
  if ok then incr passed
  else (
    incr failed;
    eprintf "FAIL: %s\n%!" label)

let () =
  let s = Sort.SVar (Ident.Svar "hidden_carrier") in
  let v n = Term.mk_var (Ident.Tvar n) s in
  let a, b = (v "a", v "b") in
  let x, y, z = (v "x", v "y", v "z") in
  let large =
    Formula.mk_exists
      (List.map [ "x"; "y"; "z" ] ~f:(fun n -> (Ident.Tvar n, s)))
      (Formula.and_of [ Formula.neq x y; Formula.neq x z; Formula.neq y z ])
  in
  let g = T_bool.mk_if_then_else (T_bool.of_formula large) a b in
  let w = v "w" in
  let phi =
    Formula.mk_imply (Formula.neq g b)
      (Formula.mk_exists
         [ (Ident.Tvar "w", s) ]
         (Formula.and_of [ Formula.neq w a; Formula.neq w b ]))
  in
  check "hidden cardinality formula is valid"
    (String.equal (answer phi) "valid");
  check "hidden binders are declined"
    (Option.is_none
       (FiniteSortExpansion.expand ~fenv:Map.Poly.empty ~max_instances:100 phi));
  let plain = T_bool.mk_if_then_else (T_bool.of_formula (Formula.eq a b)) a b in
  let container item =
    Formula.and_of
      [
        Formula.eq (T_seq.mk_len s (T_seq.mk_unit s item)) (T_int.mk_int Z.one);
        Formula.mk_exists [ (Ident.Tvar "w", s) ] (Formula.eq w a);
      ]
  in
  check "binders hidden in an observed container are declined"
    (Option.is_none
       (FiniteSortExpansion.expand ~fenv:Map.Poly.empty ~max_instances:100
          (container g)));
  check "binder-free observed container remains accepted"
    (Option.is_some
       (FiniteSortExpansion.expand ~fenv:Map.Poly.empty ~max_instances:100
          (container plain)));
  List.iter [ true; false ] ~f:(fun positive ->
      let body = Formula.eq w plain in
      let control =
        if positive then Formula.mk_exists [ (Ident.Tvar "w", s) ] body
        else Formula.mk_forall [ (Ident.Tvar "w", s) ] body
      in
      let expected = if positive then "valid" else "invalid" in
      check "ordinary ite original verdict"
        (String.equal (answer control) expected);
      match
        FiniteSortExpansion.expand ~fenv:Map.Poly.empty ~max_instances:100
          control
      with
      | None -> check "ordinary ite is still accepted" false
      | Some expanded ->
          check "ordinary ite is still accepted" true;
          check "ordinary ite preserves verdict"
            (String.equal (answer expanded) expected));
  printf "%d ok, %d failed\nDONE\n%!" !passed !failed;
  if !failed <> 0 then exit 1
