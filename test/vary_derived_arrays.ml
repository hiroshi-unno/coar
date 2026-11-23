(* The arrays of a positive example derived by resolution, varied away from the
   solver's cheapest model, against the derivation's condition.

   Resolution derives [I(a, b, i, 1)] from a model of its matching condition
   [a[0] = b[i]]; the solver answers [a |-> const 0, b |-> const 0, i |-> 2], and
   an example over two equal constant arrays agrees with itself at every pair
   of cells.  [VaryArrays] gives each array read only through [select] a
   default of its own, keeps the model's values at the read positions, and
   keeps the result only if the condition still evaluates to [true].

   Pinned here (Z3 deciding the validity of each instantiated condition):
   - with the switch off the substitution is returned as it is;
   - on the two-array condition, both arrays are varied, their defaults differ
     from each other and exceed every integer of the model, the condition and
     the atom, they agree with the model at the read positions, the integer
     argument is untouched, the condition holds on the new arrays by
     evaluation and by Z3, and the new example disagrees off the diagonal;
   - a read whose index reads another array, and a read whose index is a tuple
     component, count as reads at the positions their indices evaluate to;
   - an array compared by equality, an array under a curried read, and a
     condition with a binder are not varied;
   - when the eligibility test is bypassed, the evaluation check alone refuses
     a modification that falsifies the condition, and returns the model as it
     was.
     dune build test/vary_derived_arrays.exe && ./_build/default/test/vary_derived_arrays.exe *)
open Core
open Ast
open Ast.LogicOld
module V = PCSatCommon.VaryArrays

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let arr = T_array.mk_array_sort int int
let i n = T_int.mk_int (Z.of_int n)
let var x s = Term.mk_var (Ident.Tvar x) s
let const v = T_array.mk_const_array int int (i v)
let store a k v = T_array.mk_store int int a (i k) (i v)
let sel a k = T_array.mk_select int int a k
let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi
let a = var "a" arr
let b = var "b" arr
let iv = var "i" int
let ta = Ident.Tvar "a"
let tb = Ident.Tvar "b"
let ti = Ident.Tvar "i"

let atom_of args =
  Atom.mk_pvar_app (Ident.Pvar "I") (List.map args ~f:Term.sort_of) args

let atm = atom_of [ a; b; iv; i 1 ]
let sub_of l = Map.Poly.of_alist_exn l
let read t k = Evaluator.eval_term (sel t (i k))
let value_int = function Value.Int n -> Some n | _ -> None
let is_varied = function V.Varied _ -> true | _ -> false
let is_nothing = function V.Nothing_to_vary _ -> true | _ -> false
let eval_true phi = try Evaluator.eval phi with _ -> false

let () =
  let cond = Formula.eq (sel a (i 0)) (sel b iv) in
  let sub = sub_of [ (ta, const 0); (tb, const 0); (ti, i 2) ] in
  (* the switch off *)
  let sub_off, out_off = V.apply ~on:false ~cond ~atm sub in
  check "switch off: substitution unchanged"
    (Map.Poly.equal Stdlib.( = ) sub_off sub);
  check "switch off: outcome Off"
    (match out_off with V.Off -> true | _ -> false);
  (* the switch on *)
  let sub', out = V.apply ~on:true ~cond ~atm sub in
  print_endline ("two arrays: " ^ V.str_of_outcome out);
  check "on: varied" (is_varied out);
  let a' = Map.Poly.find_exn sub' ta and b' = Map.Poly.find_exn sub' tb in
  check "on: integer argument untouched"
    (Stdlib.( = ) (Map.Poly.find_exn sub' ti) (i 2));
  check "on: a agrees with the model at its read 0"
    (Value.eq (read a' 0) (Value.Int Z.zero));
  check "on: b agrees with the model at its read 2"
    (Value.eq (read b' 2) (Value.Int Z.zero));
  let da = value_int (read a' 100) and db = value_int (read b' 100) in
  check "on: defaults distinct" (Option.is_some da && Stdlib.(da <> db));
  check "on: defaults beyond every integer of the model, condition and atom"
    (match (da, db) with
    | Some x, Some y -> Z.(gt (abs x) (of_int 2)) && Z.(gt (abs y) (of_int 2))
    | _ -> false);
  check "on: the condition evaluates to true"
    (eval_true (Formula.subst sub' cond));
  check "on: the condition is valid on the new arrays (Z3)"
    (valid (Formula.subst sub' cond));
  check "on: the example disagrees off the diagonal (a[1] <> b[5])"
    (not (Value.eq (read a' 1) (read b' 5)));
  (* the other recorded derivation: [0 = 1 - b[0]] with [a = const 1] fixed by
     the source example, b |-> const 1 *)
  let cond1 = Formula.eq (i 0) (T_int.mk_sub (i 1) (sel b (i 0))) in
  let atm1 = atom_of [ const 1; b; i 0; i 1 ] in
  let sub1', out1 =
    V.apply ~on:true ~cond:cond1 ~atm:atm1 (sub_of [ (tb, const 1) ])
  in
  print_endline ("one array: " ^ V.str_of_outcome out1);
  check "one array: b becomes store (const 2) 0 1"
    (Stdlib.( = ) (Map.Poly.find_exn sub1' tb) (store (const 2) 0 1));
  check "one array: condition valid (Z3)" (valid (Formula.subst sub1' cond1));
  (* a literal of the condition bounds the defaults too *)
  let cond100 = Formula.and_of [ cond; Formula.lt (sel a (i 0)) (i 100) ] in
  let sub100, out100 = V.apply ~on:true ~cond:cond100 ~atm sub in
  check "literal: varied" (is_varied out100);
  check "literal: defaults exceed the condition's literal 100"
    (match value_int (read (Map.Poly.find_exn sub100 ta) 7) with
    | Some x -> Z.(gt (abs x) (of_int 100))
    | None -> false);
  check "literal: condition valid (Z3)" (valid (Formula.subst sub100 cond100));
  (* a read whose index reads another array: a[b[0]] = 7 with b = const 3 *)
  let condn = Formula.eq (sel a (sel b (i 0))) (i 7) in
  let subn = sub_of [ (ta, store (const 0) 3 7); (tb, const 3); (ti, i 0) ] in
  let subn', outn = V.apply ~on:true ~cond:condn ~atm subn in
  print_endline ("nested read: " ^ V.str_of_outcome outn);
  check "nested: varied" (is_varied outn);
  check "nested: b kept at 0"
    (Value.eq (read (Map.Poly.find_exn subn' tb) 0) (Value.Int (Z.of_int 3)));
  check "nested: a kept at 3"
    (Value.eq (read (Map.Poly.find_exn subn' ta) 3) (Value.Int (Z.of_int 7)));
  check "nested: a varied elsewhere"
    (not (Value.eq (read (Map.Poly.find_exn subn' ta) 0) (Value.Int Z.zero)));
  check "nested: condition valid (Z3)" (valid (Formula.subst subn' condn));
  (* a read whose index is a tuple component *)
  let ps = [ int; int ] in
  let pv = var "p" (T_tuple.STuple ps) and tp = Ident.Tvar "p" in
  let condt = Formula.eq (sel a (T_tuple.mk_tuple_sel ps pv 1)) (sel b iv) in
  let subt =
    sub_of
      [
        (ta, const 0);
        (tb, const 0);
        (ti, i 2);
        (tp, T_tuple.mk_tuple_cons ps [ i 9; i 4 ]);
      ]
  in
  let subt', outt = V.apply ~on:true ~cond:condt ~atm subt in
  print_endline ("tuple index: " ^ V.str_of_outcome outt);
  check "tuple index: varied" (is_varied outt);
  check "tuple index: a kept at 4"
    (Value.eq (read (Map.Poly.find_exn subt' ta) 4) (Value.Int Z.zero));
  check "tuple index: condition valid (Z3)" (valid (Formula.subst subt' condt));
  (* an array compared by equality is not varied *)
  let conde = Formula.eq a b in
  let sube, oute = V.apply ~on:true ~cond:conde ~atm sub in
  print_endline ("array equality: " ^ V.str_of_outcome oute);
  check "equality: nothing to vary" (is_nothing oute);
  check "equality: substitution unchanged"
    (Map.Poly.equal Stdlib.( = ) sube sub);
  (* a curried array is not varied *)
  let arr2 = T_array.mk_array_sort int arr in
  let c2 = var "c" arr2 and tc = Ident.Tvar "c" in
  let condc =
    Formula.eq
      (T_array.mk_select int int (T_array.mk_select int arr c2 (i 0)) (i 1))
      (i 0)
  in
  let atmc = atom_of [ c2; iv ] in
  let subc =
    sub_of [ (tc, T_array.mk_const_array int arr (const 0)); (ti, i 0) ]
  in
  let _, outc = V.apply ~on:true ~cond:condc ~atm:atmc subc in
  check "curried: nothing to vary" (is_nothing outc);
  (* a condition with a binder is not varied *)
  let k = var "k" int in
  let condq =
    Formula.mk_forall [ (Ident.Tvar "k", int) ] (Formula.eq (sel a k) (sel b k))
  in
  let _, outq = V.apply ~on:true ~cond:condq ~atm sub in
  check "binder: nothing to vary" (is_nothing outq);
  (* the evaluation check alone refuses a falsifying modification *)
  let subu, outu = V.vary ~unsafe_vary_all:true ~cond:conde ~atm sub in
  print_endline ("check alone on a = b: " ^ V.str_of_outcome outu);
  check "check: refused"
    (match outu with V.Refused_by_check -> true | _ -> false);
  check "check: model kept" (Map.Poly.equal Stdlib.( = ) subu sub);
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
