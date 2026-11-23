(* Does replacing a positive sequence existential by its instances
 * (Ast.SeqExistInst.rewrite, behind the solution template's
 * [parametric.seq_exist_instances]) keep its contract?  Checked with Z3:
 *   - the result implies the input (asked as a validity), on every formula
 *     below, for an existential in positive position and a universal in
 *     negative position, with free integer parameters beside them;
 *   - on the shape it was built for -- a read of a store chain keyed by
 *     sequence literals, at a binder and at the binder concatenated with a
 *     literal, under a universal over a sort variable -- the result is also
 *     implied by the input (so nothing is lost there), and a binder defined
 *     by an equation [n - c = 0] is eliminated before the count;
 *   - a block needing more than [max_instances] instances, a block with no
 *     sequence binder, a positive universal and a block under [<=>] are left
 *     as they are, and a formula with nothing rewritten is returned
 *     physically.
 * Build and run with
 *   dune build test/seq_exist_inst.exe && ./_build/default/test/seq_exist_inst.exe *)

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

let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi
let si = T_seq.SSeq T_int.SInt
let a2 = Sort.SVar (Ident.Svar "a2")
let int n = T_int.mk_int (Z.of_int n)
let unit n = T_seq.mk_unit T_int.SInt (int n)
let cat a b = T_seq.mk_concat T_int.SInt a b
let v n s = Term.mk_var (Ident.Tvar n) s
let s = v "s" si
let n = v "n" T_int.SInt
let y = v "y" a2
let p = v "p" T_int.SInt
let x1 = v "x1" a2
let x2 = v "x2" a2
let rw ?(max = 64) phi = SeqExistInst.rewrite ~max_instances:max phi
let implies_input phi = valid (Formula.mk_imply (rw phi) phi)
let equivalent phi = implies_input phi && valid (Formula.mk_imply phi (rw phi))
let changed phi = not (phys_equal (rw phi) phi)

(* a store chain over sequence keys holding arrays over [a2], as a guard
   instantiating a universally quantified relation writes it *)
let arr_s = T_array.SArray (a2, T_bool.SBool)
let const_arr b = T_array.mk_const_array a2 T_bool.SBool (T_bool.of_formula (if b then Formula.mk_true () else Formula.mk_false ()))
let store_arr a k b = T_array.mk_store a2 T_bool.SBool a k (T_bool.of_formula (if b then Formula.mk_true () else Formula.mk_false ()))
let chain =
  T_array.mk_store si arr_s
    (T_array.mk_store si arr_s
       (T_array.mk_const_array si arr_s (const_arr false))
       (unit 2437) (store_arr (const_arr false) x1 true))
    (cat (unit 2436) (unit 2437))
    (store_arr (const_arr true) x2 false)
let read k e = Formula.eq (T_array.mk_select a2 T_bool.SBool (T_array.mk_select si arr_s chain k) e) (T_bool.mk_true ())

let guard_body =
  Formula.and_of
    [ Formula.eq (T_int.mk_sub n (int 2437)) (int 0);
      read (cat s (unit 2437)) y;
      Formula.mk_neg (read s x1);
      Formula.mk_or (Formula.eq y x1) (Formula.eq y x2) ]

let shaped =
  Formula.mk_forall [ (Ident.Tvar "x1", a2); (Ident.Tvar "x2", a2) ]
    (Formula.mk_or (Formula.gt p (int 0))
       (Formula.mk_exists [ (Ident.Tvar "n", T_int.SInt); (Ident.Tvar "s", si); (Ident.Tvar "y", a2) ] guard_body))

let () =
  check "the shaped block is rewritten" (changed shaped);
  check "on the shaped block the result implies the input" (implies_input shaped);
  check "on the shaped block the input implies the result" (equivalent shaped);
  let plain = Formula.mk_exists [ (Ident.Tvar "s", si) ] (Formula.eq (cat s (unit 7)) (cat (unit 1) (unit 7))) in
  check "a prefix witness is found" (changed plain && valid (rw plain));
  let with_param =
    Formula.mk_or (Formula.leq p (int 0))
      (Formula.mk_exists [ (Ident.Tvar "s", si) ]
         (Formula.mk_and (Formula.eq (T_seq.mk_len T_int.SInt s) p) (Formula.neq s (unit 3))))
  in
  check "a free parameter: rewritten" (changed with_param);
  check "a free parameter: the result implies the input" (implies_input with_param);
  check "a free parameter: the result is strictly stronger here"
    (not (valid (Formula.mk_imply with_param (rw with_param))));
  let neg_forall = Formula.mk_neg (Formula.mk_forall [ (Ident.Tvar "s", si) ] (Formula.neq (cat s (unit 5)) (cat (unit 2) (unit 5)))) in
  check "a negative universal is rewritten" (changed neg_forall);
  check "a negative universal: equivalent here" (equivalent neg_forall);
  let pos_forall = Formula.mk_forall [ (Ident.Tvar "s", si) ] (Formula.neq s (unit 2)) in
  check "a positive universal is left physically" (not (changed pos_forall));
  let no_seq = Formula.mk_exists [ (Ident.Tvar "n", T_int.SInt) ] (Formula.eq n (int 3)) in
  check "a block with no sequence binder is left physically" (not (changed no_seq));
  let under_iff = Formula.mk_iff (Formula.gt p (int 0)) plain in
  check "a block under <=> is left physically" (not (changed under_iff));
  check "a block over the instance bound is left physically"
    (phys_equal (rw ~max:1 shaped) shaped)

let () =
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
