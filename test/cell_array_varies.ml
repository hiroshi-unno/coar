(* Whether a counterexample's array value holds more than one thing.

   The validator re-asks for a counterexample whose array VARIES when the one it
   got is constant, because a constant array holds one value everywhere and an
   example over one cannot tell any index from any other -- which is exactly
   what a cell abstraction learns from.  [CellQual.array_varies] is the test
   that decides whether to re-ask, and it is easy to get wrong in the direction
   that disables the mechanism silently: an array of arrays written
   [const (store ...)] stores nothing at its outer level and varies below it,
   and reading that as constant once made every head example of a curried trait
   array look constant.  What is pinned:

   - a constant array does not vary, and neither does a constant of constants;
   - a store, at any level, varies -- including under a constant;
   - a lambda is taken to vary (its values cannot be enumerated here);
   - an array inside another value (a tuple) is judged by the array;
   - a non-array value does not vary.

   No benchmark states this: the values are solver models, three modules below
   anything an input mentions.
     dune build test/cell_array_varies.exe && ./_build/default/test/cell_array_varies.exe *)
open Core
open Ast
open Ast.LogicOld
module C = PCSatCommon.CellQual

let ok = ref 0
let bad = ref 0

let check name want got =
  if Bool.equal want got then incr ok
  else (
    incr bad;
    printf "VIOLATION %s: want %b, got %b\n" name want got)

let int = T_int.SInt
let ai = T_array.SArray (int, int)
let n k = T_int.from_int k
let const0 = T_array.mk_const_array int int (n 0)
let stored = T_array.mk_store int int const0 (n 1) (n 5)

let () =
  check "constant" false (C.array_varies const0);
  check "store" true (C.array_varies stored);
  check "store over store" true (C.array_varies (T_array.mk_store int int stored (n 2) (n 7)));
  check "constant of constants" false (C.array_varies (T_array.mk_const_array int ai const0));
  check "constant of a store (curried, varies one level down)" true
    (C.array_varies (T_array.mk_const_array int ai stored));
  check "lambda" true
    (C.array_varies (T_array.mk_lambda_array int int "x" (Term.mk_var (Ident.Tvar "x") int)));
  let tup ts = Term.mk_fsym_app (T_tuple.TupleCons [ ai; int ]) ts in
  check "tuple of a constant array" false (C.array_varies (tup [ const0; n 3 ]));
  check "tuple of a varying array" true (C.array_varies (tup [ stored; n 3 ]));
  check "integer" false (C.array_varies (n 4));
  printf "cell array varies: %d ok, %d violations\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
