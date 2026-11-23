(* Which index terms a query reads an array variable at.

   The validator can ask a counterexample's array to VARY, because a constant
   array holds one value everywhere and an example over one cannot tell any
   index from any other.  Where it asks the array to differ matters: an
   invariant relating two indices, [a[k] = b[i+k]], is informed only by an array
   that varies at the indices the clause reads, and a variation at 0 and 1 says
   nothing about it.  [CellQual.clause_read_indices] is where those indices come
   from, and what it must get right is small and easy to get wrong silently:

   - the order is a function of the formula alone, so the pairs the validator
     asks for are the same from run to run (it is the traversal's order, not the
     text's -- an [and_of] conjunction is visited in its nesting order);
   - a repeated read is one index, or the disjunction asks the same thing twice;
   - an index under a binder is dropped, since a disequality over it written
     outside the binder mentions a variable the query does not have;
   - a read of ANOTHER array is not counted;
   - a non-integer index is not counted, since the caller builds integer
     disequalities.

   No benchmark states this: the indices are read from a query the loop builds,
   three modules below anything an input mentions.
     dune build test/cell_read_indices.exe && ./_build/default/test/cell_read_indices.exe *)
open Core
open Ast
open Ast.LogicOld
module C = PCSatCommon.CellQual

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let ai = T_array.SArray (int, int)
let ab = T_array.SArray (T_bool.SBool, int)
let v name s = Term.mk_var (Ident.Tvar name) s
let a = v "a" ai
let b = v "b" ai
let c = v "c" ab
let k = v "k" int
let i = v "i" int
let rd arr idx = T_array.mk_select int int arr idx
let names ts = List.map ts ~f:Term.str_of

let same name got want =
  check
    (sprintf "%s: got [%s], want [%s]" name
       (String.concat ~sep:"; " (names got))
       (String.concat ~sep:"; " (names want)))
    (List.equal String.equal (names got) (names want))

let () =
  let ik = T_int.mk_add i k in
  let k1 = T_int.mk_add k (T_int.one ()) in
  (* 1. the offset relation: each array read once *)
  let phi1 = Formula.eq (rd a k) (rd b ik) in
  same "offset relation, a" (C.clause_read_indices phi1 (Ident.Tvar "a")) [ k ];
  same "offset relation, b" (C.clause_read_indices phi1 (Ident.Tvar "b")) [ ik ];
  (* 2. three reads of one array: the right set, in a repeatable order *)
  let phi2 =
    Formula.and_of
      [ Formula.eq (rd a k) (rd a k1); Formula.eq (rd a (T_int.zero ())) (T_int.one ()) ]
  in
  let sorted ts = List.sort (names ts) ~compare:String.compare in
  let got2 = C.clause_read_indices phi2 (Ident.Tvar "a") in
  check "three reads, as a set"
    (List.equal String.equal (sorted got2) (sorted [ k; k1; T_int.zero () ]));
  check "three reads, deterministic order"
    (List.equal String.equal (names got2) (names (C.clause_read_indices phi2 (Ident.Tvar "a"))));
  (* 3. a repeated read counts once *)
  let phi3 = Formula.and_of [ Formula.eq (rd a k) (T_int.zero ()); Formula.neq (rd a k) i ] in
  same "duplicate" (C.clause_read_indices phi3 (Ident.Tvar "a")) [ k ];
  (* 4. an index under a binder is dropped, a free one kept *)
  let j = v "j" int in
  let phi4 =
    Formula.and_of
      [
        Formula.exists [ (Ident.Tvar "j", int) ] (Formula.eq (rd a j) (T_int.zero ()));
        Formula.eq (rd a k) (T_int.one ());
      ]
  in
  same "bound index" (C.clause_read_indices phi4 (Ident.Tvar "a")) [ k ];
  (* 5. another array's reads are not this array's *)
  same "other array" (C.clause_read_indices phi1 (Ident.Tvar "c")) [];
  (* 6. a non-integer index is not collected *)
  let phi6 =
    Formula.eq (T_array.mk_select T_bool.SBool int c (T_bool.mk_true ())) (T_int.zero ())
  in
  same "bool index" (C.clause_read_indices phi6 (Ident.Tvar "c")) [];
  printf "cell read indices: %d ok, %d violations\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
