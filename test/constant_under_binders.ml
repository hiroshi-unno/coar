(* [PvarEliminator.constant_under_binders] decides a validity question that is
   a constant under a quantifier prefix without asking a solver.  The claim is
   that such a formula is equivalent to its constant (every sort is
   non-empty): each random prefix over Int, Bool, a declared sort and a
   datatype holding a sequence, above [true] or [false], is checked against Z3
   (the formula iff its constant, valid), and a body that is not a constant,
   or a constant under a connective, gives [None]. *)
open Core
open Ast
open Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check label c =
  if c then incr passed
  else (
    incr failed;
    eprintf "FAIL: %s\n%!" label)

let f = Preprocessing.PvarEliminator.constant_under_binders
let int = T_int.SInt
let dsort = T_dt.SUS ("cub_s", [])
let seq = T_seq.SSeq int

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~fresh_solver:true
      ~id:None Map.Poly.empty phi
  with
  | `Valid -> true
  | _ -> false

let () =
  Random.init 7;
  let sorts = [ int; T_bool.SBool; dsort; seq ] in
  for i = 1 to 60 do
    let b = Random.bool () in
    let body = if b then Formula.mk_true () else Formula.mk_false () in
    let phi =
      List.fold (List.init (1 + Random.int 3) ~f:Fn.id) ~init:body
        ~f:(fun acc j ->
          let x = Ident.Tvar (sprintf "cub_x%d_%d" i j) in
          let s = List.nth_exn sorts (Random.int (List.length sorts)) in
          (if Random.bool () then Formula.mk_forall else Formula.mk_exists)
            [ (x, s) ] acc)
    in
    check (sprintf "case %d: decided as its constant" i)
      (Option.equal Bool.equal (f phi) (Some b));
    check (sprintf "case %d: Z3 agrees the formula is its constant" i)
      (valid (Formula.mk_iff phi body))
  done;
  let x = Ident.Tvar "cub_y" in
  let atom = Formula.mk_atom (T_int.mk_leq (Term.mk_var x int) (T_int.zero ())) in
  check "a body that is not a constant gives None"
    (Option.is_none (f (Formula.mk_forall [ (x, int) ] atom)));
  check "a constant under a connective gives None"
    (Option.is_none
       (f (Formula.mk_neg (Formula.mk_exists [ (x, int) ] (Formula.mk_false ())))));
  check "a bare constant is decided" (Option.equal Bool.equal (f (Formula.mk_true ())) (Some true));
  printf "constant_under_binders: %d ok, %d failed\n" !passed !failed;
  if !failed > 0 then exit 1
