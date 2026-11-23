(* How a counterexample's array is read into CELLS, and what the trie answers.

   A cell is an index tuple -- one index per level of the array's sort -- and
   the value at the end of the chain.  The reader takes the array the way a
   solver model writes it (a constant, stores over one, a lambda) and the cell
   route then asks it three things: what is stored at a level, what the array
   holds at a tuple, and what a read at a parameter's index means.  None of
   this is stated by any benchmark -- an input records a problem and not the
   value a run builds from a counterexample model -- and until 2026-09-24 the
   reader sat inside the synthesizer's functor, where no test could reach it.
   Its contract, pinned here: a stored index is found at its level and nowhere
   else, a tuple reads through stores and defaults level by level, a leaf that
   is an array-sorted PARAMETER is read by a select chain, a lambda over an
   integer index is sampled at the literals it mentions and read as a function
   off them unless its body is constant there, a lambda over any
   other index is kept as the function it is, and a variable the example does
   not bind is refused rather than read.
     dune build test/cell_array.exe && ./_build/default/test/cell_array.exe *)
open Core
open Ast
open Ast.LogicOld
module A = PCSatCommon.CellArray

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let bool = T_bool.SBool
let i n = T_int.mk_int (Z.of_int n)
let of_old = Logic.ExtTerm.of_old_term
let key t = A.term_key t
let same a b = String.equal (key a) (key b)
let arr si se = T_array.mk_array_sort si se
let const si se v = T_array.mk_const_array si se v
let store si se a idx v = T_array.mk_store si se a idx v
let ite c a b = T_bool.mk_if_then_else (T_bool.of_formula c) a b

(* the example's parameters with their sorts, as the reader wants them *)
let params xs =
  Logic.of_old_sort_env_map
    (Map.Poly.of_alist_exn (List.map xs ~f:(fun (x, s) -> (Ident.Tvar x, s))))

let none = Map.Poly.empty
let read ~params t = A.eval_array_expr ~params (of_old t)

let at ~sorts ~elem arr idxs =
  A.value_at ~index_sorts:sorts ~elem_sort:elem (A.Node arr)
    (List.map idxs ~f:of_old)

(* --- 1. a constant array stores nothing and holds its default everywhere --- *)
let () =
  let a = read ~params:none (const int int (i 5)) in
  check "const: nothing stored" (List.is_empty (A.stored_at_level a 0));
  check "const: holds the default at any index"
    (same (at ~sorts:[ int ] ~elem:int a [ i 7 ]) (of_old (i 5)))

(* --- 2. a store is found at its level, and the read goes through it --- *)
let () =
  let a = read ~params:none (store int int (const int int (i 0)) (i 3) (i 9)) in
  check "store: the index is stored at level 0"
    (match A.stored_at_level a 0 with
     | [ t ] -> same t (of_old (i 3))
     | _ -> false);
  check "store: the stored value at its index"
    (same (at ~sorts:[ int ] ~elem:int a [ i 3 ]) (of_old (i 9)));
  check "store: the default elsewhere"
    (same (at ~sorts:[ int ] ~elem:int a [ i 4 ]) (of_old (i 0)));
  (* the same index stored twice keeps the LATER value, as store semantics says *)
  let a2 =
    read ~params:none
      (store int int (store int int (const int int (i 0)) (i 3) (i 9)) (i 3) (i 1))
  in
  check "store twice at one index: one stored index, the later value"
    (List.length (A.stored_at_level a2 0) = 1
    && same (at ~sorts:[ int ] ~elem:int a2 [ i 3 ]) (of_old (i 1)))

(* --- 3. a CURRIED array is one trie: a store one level down is found at level 1
       and not at level 0, and a tuple reads through both levels --- *)
let () =
  let sv = Sort.mk_fresh_svar () in
  let p = Term.mk_var (Ident.Tvar "$p") sv in
  let inner =
    store int bool (const int bool (T_bool.mk_false ())) (i 2) (T_bool.mk_true ())
  in
  let a = read ~params:(params [ ("$p", sv) ]) (const sv (arr int bool) inner) in
  check "curried const(store): nothing stored at level 0"
    (List.is_empty (A.stored_at_level a 0));
  check "curried const(store): the inner index is stored at level 1"
    (match A.stored_at_level a 1 with
     | [ t ] -> same t (of_old (i 2))
     | _ -> false);
  check "curried: the tuple reads through the default to the inner store"
    (same (at ~sorts:[ sv; int ] ~elem:bool a [ p; i 2 ]) (of_old (T_bool.mk_true ())));
  check "curried: elsewhere the inner default"
    (same (at ~sorts:[ sv; int ] ~elem:bool a [ p; i 5 ]) (of_old (T_bool.mk_false ())))

(* --- 4. a PARAMETER may index a store and may be a cell's index: the example means
       "for every $1", and so does the cell at $1 --- *)
let () =
  let sv = Sort.mk_fresh_svar () in
  let p1 = Term.mk_var (Ident.Tvar "$1") sv and p2 = Term.mk_var (Ident.Tvar "$2") sv in
  let tt = const int bool (T_bool.mk_true ()) and ff = const int bool (T_bool.mk_false ()) in
  let a =
    read ~params:(params [ ("$1", sv); ("$2", sv) ])
      (store sv (arr int bool) (const sv (arr int bool) tt) p1 ff)
  in
  check "parameter index: stored at level 0"
    (match A.stored_at_level a 0 with
     | [ t ] -> same t (of_old p1)
     | _ -> false);
  check "parameter index: read at that parameter"
    (same (at ~sorts:[ sv; int ] ~elem:bool a [ p1; i 0 ]) (of_old (T_bool.mk_false ())));
  check "parameter index: read at another parameter falls to the default"
    (same (at ~sorts:[ sv; int ] ~elem:bool a [ p2; i 0 ]) (of_old (T_bool.mk_true ())))

(* --- 5. a variable the example does NOT bind is refused, not read: a cell at it
       would be a cell at nothing --- *)
let () =
  let sv = Sort.mk_fresh_svar () in
  let q = Term.mk_var (Ident.Tvar "$q") sv in
  let tt = const int bool (T_bool.mk_true ()) in
  check "unbound index variable: refused"
    (match read ~params:none (store sv (arr int bool) (const sv (arr int bool) tt) q tt) with
     | _ -> false
     | exception PCSP.Problem.NoTemplate _ -> true);
  check "bare array variable the example does not bind: refused"
    (match read ~params:none (Term.mk_var (Ident.Tvar "a") (arr int int)) with
     | _ -> false
     | exception PCSP.Problem.NoTemplate _ -> true)

(* --- 6. an array-sorted PARAMETER met as a leaf is read at the remaining indices by
       a select chain, whose sorts are the remaining levels' --- *)
let () =
  let inner = Term.mk_var (Ident.Tvar "$a") (arr int int) in
  let a =
    read ~params:(params [ ("$a", arr int int) ])
      (store int (arr int int) (const int (arr int int) (const int int (i 0))) (i 1) inner)
  in
  let v = at ~sorts:[ int; int ] ~elem:int a [ i 1; i 4 ] in
  check "parameter leaf: read by a select at the remaining index"
    (String.is_substring (key v) ~substring:"select"
    && String.is_substring (key v) ~substring:"$a");
  check "parameter leaf: the other index reads the concrete default"
    (same (at ~sorts:[ int; int ] ~elem:int a [ i 2; i 4 ]) (of_old (i 0)))

(* --- 7. a lambda over an INTEGER index is sampled at the literals its body mentions --- *)
let () =
  let x = Ident.Tvar "x" in
  let xt = Term.mk_var x int in
  let body = ite (Formula.eq xt (i 3)) (i 9) (i 0) in
  let a = read ~params:none (T_array.mk_lambda (x, int) int body) in
  (* every integer literal the body mentions is sampled -- the value 9 as well as
     the index 3 -- so the stored set CONTAINS the index rather than equals it *)
  check "int lambda: the literal it mentions is a stored index"
    (List.exists (A.stored_at_level a 0) ~f:(fun t -> same t (of_old (i 3))));
  check "int lambda: sampled value at the literal"
    (same (at ~sorts:[ int ] ~elem:int a [ i 3 ]) (of_old (i 9)));
  check "int lambda: the default is the value at 0"
    (same (at ~sorts:[ int ] ~elem:int a [ i 0 ]) (of_old (i 0)));
  check "int lambda: an index the body does not test reads the else branch"
    (same (at ~sorts:[ int ] ~elem:int a [ i 4 ]) (of_old (i 0)));
  (* a body that does not test 0 stores nothing at 0, as it always did *)
  check "int lambda: 0 not stored when the body does not test it"
    (not (List.exists (A.stored_at_level a 0) ~f:(fun t -> same t (of_old (i 0)))))

(* --- 7a. a lambda over an integer index whose body TESTS 0, or varies off its
       literals, is not read as its value at 0 everywhere --- *)
let () =
  let x = Ident.Tvar "x" in
  let xt = Term.mk_var x int in
  (* [ite (x = 0) 5 7]: 5 at 0, 7 everywhere else *)
  let a =
    read ~params:none
      (T_array.mk_lambda (x, int) int (ite (Formula.eq xt (i 0)) (i 5) (i 7)))
  in
  check "int lambda testing 0: 5 at 0"
    (same (at ~sorts:[ int ] ~elem:int a [ i 0 ]) (of_old (i 5)));
  check "int lambda testing 0: 7 at an index it does not test"
    (same (at ~sorts:[ int ] ~elem:int a [ i 3 ]) (of_old (i 7)));
  check "int lambda testing 0: 7 at a negative index"
    (same (at ~sorts:[ int ] ~elem:int a [ i (-2) ]) (of_old (i 7)));
  check "int lambda testing 0: 0 is a stored index"
    (List.exists (A.stored_at_level a 0) ~f:(fun t -> same t (of_old (i 0))));
  (* [lambda x. x]: the identity, varying at every index *)
  let id = read ~params:none (T_array.mk_lambda (x, int) int xt) in
  check "identity lambda: 7 at 7"
    (same (at ~sorts:[ int ] ~elem:int id [ i 7 ]) (of_old (i 7)));
  check "identity lambda: -3 at -3"
    (same (at ~sorts:[ int ] ~elem:int id [ i (-3) ]) (of_old (i (-3))));
  check "identity lambda: kept as a function"
    (match id.A.defv with A.Lam _ -> true | _ -> false);
  (* [lambda x. x + 1] *)
  let succ =
    read ~params:none (T_array.mk_lambda (x, int) int (T_int.mk_add xt (i 1)))
  in
  check "successor lambda: 3 at 2"
    (same (at ~sorts:[ int ] ~elem:int succ [ i 2 ]) (of_old (i 3)));
  check "successor lambda: 2 at the literal 1"
    (same (at ~sorts:[ int ] ~elem:int succ [ i 1 ]) (of_old (i 2)));
  (* [ite (x >= 0) 1 (- 1)]: an order test, not an equality *)
  let sign =
    read ~params:none
      (T_array.mk_lambda (x, int) int
         (ite (Formula.geq xt (i 0)) (i 1) (i (-1))))
  in
  check "sign lambda: -1 at -5"
    (same (at ~sorts:[ int ] ~elem:int sign [ i (-5) ]) (of_old (i (-1))));
  check "sign lambda: 1 at 5"
    (same (at ~sorts:[ int ] ~elem:int sign [ i 5 ]) (of_old (i 1)));
  (* a read of the identity at a parameter is the parameter *)
  let p = Term.mk_var (Ident.Tvar "$k") int in
  let idp =
    read ~params:(params [ ("$k", int) ])
      (T_array.mk_lambda (x, int) int xt)
  in
  check "identity lambda: at a parameter, the parameter"
    (same (at ~sorts:[ int ] ~elem:int idp [ p ]) (of_old p));
  (* a lambda over an integer index whose values are DUMMY constants of a
     quantified sort, [ite (x = $k) d1 d2]: it is read as a function, and
     applying it at an index needs the dummies' sorts, which are not among the
     example's parameters (the conversion raised a Failure without them) *)
  let alpha = Sort.SVar (Ident.Svar "alpha") in
  let d1 = Ident.Tvar "dummy_cellarray_test_d1" in
  let d2 = Ident.Tvar "dummy_cellarray_test_d2" in
  add_dummy_term d1 alpha;
  add_dummy_term d2 alpha;
  let dl =
    read ~params:(params [ ("$k", int) ])
      (T_array.mk_lambda (x, int) alpha
         (ite (Formula.eq xt p) (Term.mk_var d1 alpha) (Term.mk_var d2 alpha)))
  in
  check "dummy-valued lambda: at the tested parameter, the first dummy"
    (match at ~sorts:[ int ] ~elem:alpha dl [ p ] with
     | v ->
         same v (of_old (Term.mk_var d1 alpha))
         || (print_endline ("  read " ^ key v); false)
     | exception Failure m -> print_endline ("  raised " ^ m); false);
  check "dummy-valued lambda: at a literal, read without raising, the second dummy among its values"
    (match at ~sorts:[ int ] ~elem:alpha dl [ i 4 ] with
     | v ->
         String.is_substring (key v) ~substring:"dummy_cellarray_test_d2"
         || (print_endline ("  read " ^ key v); false)
     | exception Failure m -> print_endline ("  raised " ^ m); false)

(* --- 8. a lambda over any OTHER index is kept as the function it is: nothing is
       enumerable, and the value at a parameter is the body at that parameter --- *)
let () =
  let sv = Sort.mk_fresh_svar () in
  let x = Ident.Tvar "x" in
  let xt = Term.mk_var x sv in
  let p1 = Term.mk_var (Ident.Tvar "$1") sv and p2 = Term.mk_var (Ident.Tvar "$2") sv in
  let ps = params [ ("$1", sv); ("$2", sv) ] in
  let body = ite (Formula.eq xt p1) (i 9) (i 0) in
  let a = read ~params:ps (T_array.mk_lambda (x, sv) int body) in
  check "sort-variable lambda: nothing enumerable at its level"
    (List.is_empty (A.stored_at_level a 0));
  check "sort-variable lambda: kept as a function node"
    (match a.A.defv with A.Lam _ -> true | _ -> false);
  check "sort-variable lambda: at the parameter the body decides"
    (same (at ~sorts:[ sv ] ~elem:int a [ p1 ]) (of_old (i 9)));
  let v = at ~sorts:[ sv ] ~elem:int a [ p2 ] in
  check "sort-variable lambda: at another parameter the value is a conditional over the two"
    (String.is_substring (key v) ~substring:"$1"
    && String.is_substring (key v) ~substring:"$2");
  check "sort-variable lambda: that value mentions only the example's parameters"
    (A.usable ~params:ps v);
  (* a store over such a lambda: the stored value where stored, the function elsewhere *)
  let a2 =
    read ~params:ps (store sv int (T_array.mk_lambda (x, sv) int body) p2 (i 4))
  in
  check "store over a sort-variable lambda: the stored index"
    (same (at ~sorts:[ sv ] ~elem:int a2 [ p2 ]) (of_old (i 4)));
  check "store over a sort-variable lambda: the function elsewhere"
    (same (at ~sorts:[ sv ] ~elem:int a2 [ p1 ]) (of_old (i 9)))

(* --- 9. the candidate indices of an INTEGER level: the stored index, its two
       neighbours, the prefix 0..5, the witnesses a refutation named and the extra
       terms the caller collected -- deduplicated and sorted; with the array's own
       contribution switched off, only the extra --- *)
let path sorts elem =
  { PCSatCommon.CellQual.container = PCSatCommon.CellQual.Array; param = 0; selectors = []; index_sorts = sorts; elem_sort = elem }

let ints ts =
  List.filter_map ts ~f:(fun t ->
      match t with Logic.Con (Logic.IntTerm.Int z, _) -> Some (Z.to_int z) | _ -> None)

let () =
  let a = read ~params:none (store int int (const int int (i 0)) (i 9) (i 1)) in
  let p = path [ int ] int in
  match A.level_candidates ~path:p ~extra:[ [ of_old (i 20) ] ] ~from_array:true ~witnesses:[ Z.of_int 13 ] a with
  | [ lvl ] ->
      let cs = ints lvl in
      check "int level: the stored index and both neighbours"
        (List.for_all [ 8; 9; 10 ] ~f:(List.mem cs ~equal:Int.equal));
      check "int level: the prefix 0..5" (List.for_all [ 0; 1; 2; 3; 4; 5 ] ~f:(List.mem cs ~equal:Int.equal));
      check "int level: the witness" (List.mem cs 13 ~equal:Int.equal);
      check "int level: the extra" (List.mem cs 20 ~equal:Int.equal);
      check "int level: deduplicated and sorted"
        (List.equal Int.equal cs (List.dedup_and_sort cs ~compare:Int.compare));
      check "int level: exactly those" (List.length cs = 11)
  | _ -> check "int level: one level" false

let () =
  let a = read ~params:none (store int int (const int int (i 0)) (i 9) (i 1)) in
  let p = path [ int ] int in
  match A.level_candidates ~path:p ~extra:[ [ of_old (i 20) ] ] ~from_array:false ~witnesses:[ Z.of_int 13 ] a with
  | [ lvl ] -> check "int level, from the arguments only: just the extra" (List.equal Int.equal (ints lvl) [ 20 ])
  | _ -> check "int level, arguments only: one level" false

(* --- 10. a level that cannot be counted offers what is stored, the extra terms of
       its sort, and every element of a finite enumeration --- *)
let () =
  let sv = Sort.mk_fresh_svar () in
  let p1 = Term.mk_var (Ident.Tvar "$1") sv and p2 = Term.mk_var (Ident.Tvar "$2") sv in
  let ps = params [ ("$1", sv); ("$2", sv) ] in
  let a = read ~params:ps (store sv int (const sv int (i 0)) p1 (i 7)) in
  let p = path [ sv ] int in
  (match A.level_candidates ~path:p ~extra:[ [ of_old p2 ] ] ~from_array:true ~witnesses:[] a with
  | [ lvl ] ->
      check "sort-variable level: the stored parameter and the extra one, nothing else"
        (List.length lvl = 2 && List.exists lvl ~f:(same (of_old p1)) && List.exists lvl ~f:(same (of_old p2)))
  | _ -> check "sort-variable level: one level" false);
  let b = read ~params:none (const bool int (i 0)) in
  match A.level_candidates ~path:(path [ bool ] int) ~extra:[ [] ] ~from_array:true ~witnesses:[] b with
  | [ lvl ] -> check "boolean level: both elements of the enumeration" (List.length lvl = 2)
  | _ -> check "boolean level: one level" false

(* --- 11. the tuples are the product of the levels, each with the value the array
       holds there, and an empty level makes the array offer nothing --- *)
let () =
  let sv = Sort.mk_fresh_svar () in
  let p1 = Term.mk_var (Ident.Tvar "$1") sv in
  let ps = params [ ("$1", sv) ] in
  let inner = store int int (const int int (i 0)) (i 2) (i 5) in
  let a = read ~params:ps (const sv (arr int int) inner) in
  let p = path [ sv; int ] int in
  let lv = [ [ of_old p1 ]; List.map [ 1; 2 ] ~f:(fun n -> of_old (i n)) ] in
  let ts = A.cell_tuples ~path:p a lv in
  check "tuples: the product of the levels" (List.length ts = 2);
  check "tuples: each carries the value at its tuple"
    (List.for_all ts ~f:(fun (idxs, v) ->
         match idxs with
         | [ _; k ] when same k (of_old (i 2)) -> same v (of_old (i 5))
         | [ _; _ ] -> same v (of_old (i 0))
         | _ -> false));
  check "tuples: an empty level offers nothing" (List.is_empty (A.cell_tuples ~path:p a [ []; lv |> List.last_exn ]))

(* --- 12. the read at a SYMBOLIC index is written out as an ite chain over the
       stored indices, ending in the default --- *)
let () =
  let a = read ~params:none (store int int (const int int (i 0)) (i 3) (i 9)) in
  let j = Term.mk_var (Ident.Tvar "j") int in
  let r = Term.str_of (A.read_at_symbolic ~path:(path [ int ] int) a [ j ]) in
  check "symbolic read: a conditional on the stored index with both values"
    (String.is_substring r ~substring:"j" && String.is_substring r ~substring:"9" && String.is_substring r ~substring:"3")

(* --- 13. the exhaustive expansion over several arrays: the product of one cell
       per array, bounded, with the related-tuple filter on the first integer index --- *)
let () =
  let cell n v = ([ of_old (i n) ], of_old (i v)) in
  let a1 = [ cell 0 0; cell 1 0; cell 2 0 ] and a2 = [ cell 0 0; cell 5 0 ] in
  (match A.array_product ~bound:64 [ a1; a2 ] with
   | A.Tuples ts ->
       check "product: every pair, in the arrays' order"
         (List.length ts = 6 && List.for_all ts ~f:(fun t -> List.length t = 2))
   | _ -> check "product: tuples" false);
  check "product: an array with no cell offers nothing"
    (match A.array_product ~bound:64 [ a1; [] ] with A.Empty -> true | _ -> false);
  check "product: above the bound it declines with the size"
    (match A.array_product ~bound:5 [ a1; a2 ] with A.Over 6 -> true | _ -> false);
  (match A.array_product ~bound:64 ~related:[ Z.zero; Z.one ] [ a1; a2 ] with
   | A.Tuples ts ->
       (* pairs (0,0) (1,0) and (0,5)? no: |5-0|=5, |5-1|=4, |5-2|=3 -> only the
          first-index pairs within 0 or 1 of each other survive: (0,0) (1,0) *)
       check "related: only the pairs whose first indices differ by an offset"
         (List.length ts = 2
         && List.for_all ts ~f:(function
              | [ ([ x ], _); ([ y ], _) ] ->
                  let dx = List.hd_exn (ints [ x ]) and dy = List.hd_exn (ints [ y ]) in
                  abs (dx - dy) <= 1
              | _ -> false))
   | _ -> check "related: tuples" false);
  (match A.array_product ~bound:64 ~related:[ Z.zero ] [ a1 ] with
   | A.Tuples ts -> check "related with one array: the filter does not apply" (List.length ts = 3)
   | _ -> check "related with one array" false)

(* --- 14. a head atom's cells as PARAMETERS: fresh indices with their sorts, the
       appended columns, and the two forms of the value -- the read written out, or
       the default under a guard that excludes every stored index --- *)
let () =
  let a = read ~params:none (store int int (const int int (i 0)) (i 3) (i 9)) in
  let p = path [ int ] int in
  let ps, ss, args, cs = A.parametric_cells ~full:false ~path:p a ~qpa:1 in
  check "parametric (complement): one fresh index of the level's sort"
    (match ps with [ (_, s) ] -> Stdlib.(s = int) | _ -> false);
  check "parametric (complement): the appended columns are index then value"
    (Stdlib.(ss = [ int; int ]) && List.length args = 2);
  check "parametric (complement): the guard excludes the stored index"
    (match cs with [ c ] -> String.is_substring (Formula.str_of c) ~substring:"3" | _ -> false);
  check "parametric (complement): the value is the default"
    (match args with [ _; v ] -> Stdlib.(Term.str_of v = Term.str_of (i 0)) | _ -> false);
  let ps2, _, args2, cs2 = A.parametric_cells ~full:true ~path:p a ~qpa:2 in
  check "parametric (full): one fresh index per cell, no guard"
    (List.length ps2 = 2 && List.is_empty cs2);
  check "parametric (full): the value is the read written out over the stored index"
    (match args2 with
     | [ _; v; _; _ ] ->
         let s = Term.str_of v in
         String.is_substring s ~substring:"9" && String.is_substring s ~substring:"3"
     | _ -> false);
  (* a curried array: one fresh index per LEVEL, and the complement guard covers the
     level that stores something *)
  let sv = Sort.mk_fresh_svar () in
  let p1 = Term.mk_var (Ident.Tvar "$1") sv in
  let tt = const int bool (T_bool.mk_true ()) and ff = const int bool (T_bool.mk_false ()) in
  let b = read ~params:(params [ ("$1", sv) ]) (store sv (arr int bool) (const sv (arr int bool) tt) p1 ff) in
  let ps3, ss3, _, cs3 = A.parametric_cells ~full:false ~path:(path [ sv; int ] bool) b ~qpa:1 in
  check "parametric (curried): one fresh index per level, with the levels' sorts"
    (match ps3 with [ (_, s1); (_, s2) ] -> Stdlib.(s1 = sv) && Stdlib.(s2 = int) | _ -> false);
  check "parametric (curried): columns are both indices then the value"
    (Stdlib.(ss3 = [ sv; int; bool ]));
  check "parametric (curried): the guard excludes the stored parameter at its level and nothing else"
    (List.length cs3 = 1 && String.is_substring (Formula.str_of (List.hd_exn cs3)) ~substring:"$1")

(* Where a grounding dummy varies: the clause's integer arguments and their pairwise sums. *)
let () =
  let n k = T_int.from_int k in
  let ai = arr int int in
  let atom name args = Ast.ExAtom.mk_papp (Ident.Pvar name) (List.map args ~f:(fun _ -> int)) args in
  let a = Term.mk_var (Ident.Tvar "a") ai in
  let pr l = String.concat ~sep:"," (List.map l ~f:Int.to_string) in
  let is got want name =
    let got = List.map got ~f:Z.to_int in
    check (sprintf "argument indices: %s (got [%s], want [%s])" name (pr got) (pr want))
      (List.equal Int.equal got want)
  in
  is (A.argument_indices [ atom "I" [ a; n 0; n 2 ] ]) [ 0; 2 ] "one atom, a sum that repeats";
  is (A.argument_indices [ atom "I" [ a; a; n 3; n 1 ]; atom "J" [ n 5 ] ]) [ 1; 3; 4; 5; 6; 8 ]
    "across atoms, with their sums";
  is (A.argument_indices [ atom "I" [ a ] ]) [] "no integer argument gives none";
  is (A.argument_indices [ atom "I" [ a; Term.mk_var (Ident.Tvar "$1") int; n 4 ] ]) [ 4 ]
    "a parameter is not an index";
  is (A.argument_indices [ atom "I" (List.map [ 1; 2; 3; 4; 5; 6 ] ~f:n) ])
    [ 1; 2; 3; 4; 5; 6; 7; 8 ] "at most eight, the smallest";
  let x = [ atom "I" [ n 7; n 2 ]; atom "J" [ n 1 ] ] in
  is (A.argument_indices (List.rev x)) (List.map ~f:Z.to_int (A.argument_indices x))
    "independent of the atoms' order"

(* --- Collapsing a constant level's indices into classes.  Over a level the
       array stores nothing at, every cell holds one value, so two indices the
       candidate space compares only through [a * j + b <op> 0] forms are
       indistinguishable when every form has the same sign at both; one cell per
       class is kept, the least index of it on an ascending list --- *)
let () =
  let p = path [ int ] int in
  let cells_at a ns = A.cell_tuples ~path:p a [ List.map ns ~f:(fun n -> of_old (i n)) ] in
  let idx_of cells = List.concat_map cells ~f:(fun (is, _) -> ints is) in
  let z = Z.of_int in
  let c = read ~params:none (const int int (i 7)) in
  let all = cells_at c [ 0; 1; 2; 3; 4; 5; 6 ] in
  (* one form, j - 3: the classes are below, at and above 3 *)
  let got = idx_of (A.collapse_constant_levels ~forms:[ Some [ (z 1, z (-3)) ] ] c all) in
  check (sprintf "collapse: j-3 over a constant array keeps 0,3,4 (got %s)"
           (String.concat ~sep:"," (List.map got ~f:Int.to_string)))
    (List.equal Int.equal got [ 0; 3; 4 ]);
  (* an index EQUAL to a comparison term is its own class, on either side of it *)
  let got2 =
    idx_of
      (A.collapse_constant_levels ~forms:[ Some [ (z 1, z (-2)); (z (-1), z 5) ] ] c all)
  in
  check (sprintf "collapse: j-2 and 5-j keep 0,2,3,5,6 (got %s)"
           (String.concat ~sep:"," (List.map got2 ~f:Int.to_string)))
    (List.equal Int.equal got2 [ 0; 2; 3; 5; 6 ]);
  check "collapse: every value is the constant's"
    (List.for_all (A.collapse_constant_levels ~forms:[ Some [ (z 1, z (-3)) ] ] c all)
       ~f:(fun (_, v) -> same v (of_old (i 7))));
  (* no forms at all: every index is one class *)
  check "collapse: no comparison at all leaves one representative"
    (List.equal Int.equal (idx_of (A.collapse_constant_levels ~forms:[ Some [] ] c all)) [ 0 ]);
  (* a level whose forms are unknown is never collapsed *)
  check "collapse: forms unknown, nothing collapsed"
    (List.length (A.collapse_constant_levels ~forms:[ None ] c all) = 7);
  (* a STORED level is not collapsed, whatever the forms say: two of its cells
     hold different values, and even the ones holding the default are left
     alone, since the level is not constant *)
  let s = read ~params:none (store int int (const int int (i 7)) (i 4) (i 1)) in
  let sall = cells_at s [ 0; 1; 2; 3; 4; 5; 6 ] in
  check "collapse: a stored level is not constant" (not (A.constant_level s 0));
  check "collapse: a stored level keeps every cell"
    (List.length (A.collapse_constant_levels ~forms:[ Some [ (z 1, z (-3)) ] ] s sall) = 7);
  (* deterministic: a function of the input, idempotent, and first-occurrence *)
  let once = A.collapse_constant_levels ~forms:[ Some [ (z 1, z (-3)) ] ] c all in
  check "collapse: idempotent"
    (List.equal Int.equal (idx_of once)
       (idx_of (A.collapse_constant_levels ~forms:[ Some [ (z 1, z (-3)) ] ] c once)));
  let rev = A.collapse_constant_levels ~forms:[ Some [ (z 1, z (-3)) ] ] c (List.rev all) in
  check "collapse: the first cell of each class is kept, in input order"
    (List.equal Int.equal (idx_of rev) [ 6; 3; 2 ]);
  (* a curried array constant at the outer level and stored at the inner one *)
  let sv = Sort.mk_fresh_svar () in
  let inner = store int int (const int int (i 0)) (i 2) (i 5) in
  let cu = read ~params:none (const int (arr int int) inner) in
  check "constant level: the outer level of const (store ..) is constant" (A.constant_level cu 0);
  check "constant level: the inner level of const (store ..) is not" (not (A.constant_level cu 1));
  (* a leaf above the level reads the index symbolically *)
  let pa = Term.mk_var (Ident.Tvar "$a") (arr int int) in
  let lf = read ~params:(params [ ("$a", arr int int) ]) (const sv (arr int int) pa) in
  check "constant level: a parameter array below is not constant at its level"
    (not (A.constant_level lf 1))

(* --- The same collapse over a level that STORES values.  Every non-stored
       index reads the default, so the non-stored indices are collapsed by
       class exactly as over a constant level; every stored index keeps its own
       cell, and a non-stored index is never merged with a stored one --- *)
let () =
  let p = path [ int ] int in
  let cells_at a ns = A.cell_tuples ~path:p a [ List.map ns ~f:(fun n -> of_old (i n)) ] in
  let idx_of cells = List.concat_map cells ~f:(fun (is, _) -> ints is) in
  let pr l = String.concat ~sep:"," (List.map l ~f:Int.to_string) in
  let z = Z.of_int in
  let j3 = [ Some [ (z 1, z (-3)) ] ] in
  let s = read ~params:none (store int int (const int int (i 7)) (i 4) (i 1)) in
  let sall = cells_at s [ 0; 1; 2; 3; 4; 5; 6 ] in
  check "default level: a level storing a literal is admitted" (A.default_level s 0);
  check "default level: a constant level is admitted too"
    (A.default_level (read ~params:none (const int int (i 7))) 0);
  check "default value: the default a stored level's other indices read"
    (match A.default_value s 0 with Some v -> same v (of_old (i 7)) | None -> false);
  let got = idx_of (A.collapse_default_levels ~forms:j3 s sall) in
  check (sprintf "default collapse: j-3 keeps 0,3, the stored 4, and 5 (got %s)" (pr got))
    (List.equal Int.equal got [ 0; 3; 4; 5 ]);
  check "default collapse: the stored cell keeps its own value"
    (List.exists (A.collapse_default_levels ~forms:j3 s sall) ~f:(fun (is, v) ->
         List.equal Int.equal (ints is) [ 4 ] && same v (of_old (i 1))));
  (* a stored index whose value EQUALS the default is still not merged with the
     non-stored class: the separation is by storage, not by value *)
  let sd = read ~params:none (store int int (const int int (i 7)) (i 4) (i 7)) in
  let got2 = idx_of (A.collapse_default_levels ~forms:[ Some [] ] sd (cells_at sd [ 0; 1; 2; 3; 4; 5; 6 ])) in
  check (sprintf "default collapse: a stored index equal in value to the default stays apart (got %s)" (pr got2))
    (List.equal Int.equal got2 [ 0; 4 ]);
  (* two stored indices in one class are both kept *)
  let s2 = read ~params:none (store int int (store int int (const int int (i 7)) (i 4) (i 1)) (i 5) (i 1)) in
  let got3 = idx_of (A.collapse_default_levels ~forms:[ Some [] ] s2 (cells_at s2 [ 0; 1; 2; 3; 4; 5; 6 ])) in
  check (sprintf "default collapse: two stored indices of one class are both kept (got %s)" (pr got3))
    (List.equal Int.equal got3 [ 0; 4; 5 ]);
  check "default collapse: forms unknown, nothing collapsed"
    (List.length (A.collapse_default_levels ~forms:[ None ] s sall) = 7);
  check "default collapse: a forms value the cells do not hold gives no class"
    (List.length (A.collapse_default_levels ~forms:j3 ~values:[ Some (of_old (i 99)) ] s sall) = 7);
  check "default collapse: the default as the forms value changes nothing"
    (List.equal Int.equal
       (idx_of (A.collapse_default_levels ~forms:j3 ~values:[ Some (of_old (i 7)) ] s sall))
       [ 0; 3; 4; 5 ]);
  let once = A.collapse_default_levels ~forms:j3 s sall in
  check "default collapse: idempotent"
    (List.equal Int.equal (idx_of once) (idx_of (A.collapse_default_levels ~forms:j3 s once)));
  let got4 = idx_of (A.collapse_default_levels ~forms:j3 s (List.rev sall)) in
  check (sprintf "default collapse: first cell of each class kept, in input order (got %s)" (pr got4))
    (List.equal Int.equal got4 [ 6; 4; 3; 2 ]);
  (* the constant collapse still refuses the same level *)
  check "default collapse: the constant collapse leaves a stored level alone"
    (List.length (A.collapse_constant_levels ~forms:j3 s sall) = 7);
  (* a stored index that is a parameter could denote any literal: refused *)
  let sp =
    read ~params:(params [ ("$1", int) ])
      (store int int (const int int (i 7)) (Term.mk_var (Ident.Tvar "$1") int) (i 1))
  in
  check "default level: a stored parameter index refuses the level" (not (A.default_level sp 0));
  (* a curried array: constant outer level, stored inner one *)
  let inner = store int int (const int int (i 0)) (i 2) (i 5) in
  let cu = read ~params:none (const int (arr int int) inner) in
  check "default level: the inner stored level of const (store ..) is admitted" (A.default_level cu 1);
  check "default value: the inner level's default"
    (match A.default_value cu 1 with Some v -> same v (of_old (i 0)) | None -> false);
  check "stored in tuple: (0, 2) is stored at the inner level"
    (Option.equal Bool.equal (A.stored_in_tuple cu [ of_old (i 0); of_old (i 2) ] 1) (Some true));
  check "stored in tuple: (0, 3) is not"
    (Option.equal Bool.equal (A.stored_in_tuple cu [ of_old (i 0); of_old (i 3) ] 1) (Some false));
  (* a function default below the level refuses it, as for a constant level *)
  let pa = Term.mk_var (Ident.Tvar "$a") (arr int int) in
  let lf = read ~params:(params [ ("$a", arr int int) ]) (const int (arr int int) pa) in
  check "default level: a parameter array above the level refuses it" (not (A.default_level lf 1))

(* --- The forms a qualifier reads an index through, after the other columns have
       been replaced by the example's values; [None] where one occurrence is not
       a linear comparison with literals --- *)
let () =
  let j = Ident.Tvar "cell_idx_j" and x = Ident.Tvar "x" and y = Ident.Tvar "y" in
  let jv = Term.mk_var j int and xv = Term.mk_var x int and yv = Term.mk_var y int in
  let subst = Map.Poly.of_alist_exn [ (x, i 4); (y, i 1) ] in
  let forms phi = A.index_forms ~idx:j ~subst phi in
  let z = Z.of_int in
  check "forms: j >= x reads j - 4"
    (match forms (Formula.geq jv xv) with
     | Some [ (a, b) ] -> Z.equal a Z.one && Z.equal b (z (-4))
     | _ -> false);
  check "forms: a conjunction contributes both comparisons"
    (match forms (Formula.and_of [ Formula.leq jv xv; Formula.eq jv (T_int.mk_add yv (i 2)) ]) with
     | Some l -> List.length l = 2
     | None -> false);
  check "forms: a qualifier not mentioning j contributes nothing"
    (match forms (Formula.geq xv yv) with Some [] -> true | _ -> false);
  check "forms: j mod 2 = 0 is refused"
    (Option.is_none (forms (Formula.eq (T_int.mk_rem Value.Euclidean jv (i 2)) (i 0))));
  check "forms: j compared with a variable left unsubstituted is refused"
    (Option.is_none (forms (Formula.geq jv (Term.mk_var (Ident.Tvar "w") int))));
  check "forms: j under a quantifier is refused"
    (Option.is_none
       (forms (Formula.forall [ (Ident.Tvar "k", int) ] (Formula.geq jv (Term.mk_var (Ident.Tvar "k") int)))))

(* --- Does a template read an index column outside its qualifier holes? --- *)
let () =
  let j = Ident.Tvar "cell_idx_j" and h = Ident.Tvar "hole1" and c = Ident.Tvar "c0" in
  let lj = Logic.Term.mk_var j and lh = Logic.Term.mk_var h in
  let holes = Set.Poly.singleton h in
  let hole_app = Logic.Term.mk_apps lh [ lj ] in
  check "outside holes: an application of a hole does not count"
    (not (A.mentions_outside_holes ~holes ~x:j hole_app));
  check "outside holes: an affine atom beside the hole does"
    (A.mentions_outside_holes ~holes ~x:j
       (Logic.BoolTerm.and_of
          [ hole_app;
            Logic.ExtTerm.of_old_formula
              (Formula.geq (T_int.mk_add (Term.mk_var j int) (Term.mk_var c int)) (i 0)) ]))

(* --- An OPEN array or sequence: an argument the term does not construct -- a
       parameter of the example, or the dummy constant the instantiation grounded
       one at.  Its cells are symbolic reads at the cell index ([select v i],
       [seq.nth s i]); an open sequence, whose length is unknown, offers only the
       sentinel cell, and its parametric cell's range is [seq.len s].  Until
       2026-09-26 both were refused, which ended the whole run --- *)
let () =
  let ai = arr int int in
  let p = path [ int ] int in
  let va = Term.mk_var (Ident.Tvar "$a") ai in
  let open_read ~params t = A.eval_path ~params p t in
  (match open_read ~params:(params [ ("$a", ai) ]) va with
  | a ->
      check "open array (parameter): nothing stored" (List.is_empty (A.stored_at_level a 0));
      let v = at ~sorts:[ int ] ~elem:int a [ i 3 ] in
      check "open array (parameter): the value at an index is the select read there"
        (String.is_substring (key v) ~substring:"select"
        && String.is_substring (key v) ~substring:"$a"
        && String.is_substring (key v) ~substring:"3");
      (match A.level_candidates ~path:p ~extra:[ [] ] ~from_array:true ~witnesses:[] a with
      | [ lvl ] -> check "open array: the prefix 0..5 is offered" (List.equal Int.equal (ints lvl) [ 0; 1; 2; 3; 4; 5 ])
      | _ -> check "open array: one level" false);
      check "open array: every cell's value is a read of the parameter, at its own index"
        (List.for_all (A.cell_tuples ~path:p a [ [ of_old (i 0); of_old (i 2) ] ]) ~f:(fun (is, v) ->
             match is with
             | [ ix ] ->
                 String.is_substring (key v) ~substring:"select"
                 && String.is_substring (key v) ~substring:(key ix)
             | _ -> false));
      check "open array: the symbolic read is the select at the symbolic index"
        (let j = Term.mk_var (Ident.Tvar "j") int in
         let r = Term.str_of (A.read_at_symbolic ~path:p a [ j ]) in
         String.is_substring r ~substring:"$a" && String.is_substring r ~substring:"j")
  | exception PCSP.Problem.NoTemplate _ -> check "open array (parameter): read, not refused" false);
  (* a dummy constant is read the same way, with no parameter in scope *)
  let dummy = Ident.Tvar "dummy_ai_$test" in
  LogicOld.add_dummy_term dummy ai;
  (match open_read ~params:none (Term.mk_var dummy ai) with
  | a ->
      check "open array (dummy): the read mentions the dummy"
        (String.is_substring (key (at ~sorts:[ int ] ~elem:int a [ i 1 ])) ~substring:"dummy_ai_$test")
  | exception PCSP.Problem.NoTemplate _ -> check "open array (dummy): read, not refused" false);
  (* a curried open array: the outer read is an array, read on by a select chain *)
  let aai = arr int ai in
  let vc = Term.mk_var (Ident.Tvar "$c") aai in
  (match A.eval_path ~params:(params [ ("$c", aai) ]) (path [ int; int ] int) vc with
  | a ->
      let v = at ~sorts:[ int; int ] ~elem:int a [ i 1; i 2 ] in
      check "open curried array: two selects deep"
        (List.length (String.substr_index_all (key v) ~may_overlap:false ~pattern:"select") >= 2)
  | exception PCSP.Problem.NoTemplate _ -> check "open curried array: read, not refused" false);
  (* a variable that is neither a parameter nor a dummy is still refused *)
  check "open array (unbound, not a dummy): refused"
    (match open_read ~params:none (Term.mk_var (Ident.Tvar "a_free") ai) with
    | _ -> false
    | exception PCSP.Problem.NoTemplate _ -> true)

let () =
  let sq = T_seq.mk_seq_sort int in
  let sp =
    match PCSatCommon.CellQual.array_paths ~sequences:true [ sq ] with
    | [ p ] -> p
    | _ -> failwith "setup: a Seq Int parameter must be one path"
  in
  let s = Term.mk_var (Ident.Tvar "$s") sq in
  let ps = params [ ("$s", sq) ] in
  (match A.eval_path ~sentinel:true ~params:ps sp s with
  | a ->
      check "open sequence: carries the sentinel" (A.has_seq_sentinel a);
      check "open sequence: not vacuous (its length is unknown, not zero)"
        (not (A.vacuous_sequence a));
      (match A.level_candidates ~path:sp ~extra:[ [] ] ~from_array:true ~witnesses:[] a with
      | [ lvl ] ->
          check "open sequence: only the sentinel is offered"
            (List.equal Int.equal (ints lvl) [ A.seq_sentinel_index ])
      | _ -> check "open sequence: one level" false);
      check "open sequence: the sentinel cell holds the constant, not a read"
        (List.for_all
           (A.cell_tuples ~path:sp a [ [ of_old (i A.seq_sentinel_index) ] ])
           ~f:(fun (_, v) -> not (String.is_substring (key v) ~substring:"$s")));
      let _, _, args, cs = A.parametric_cells ~full:true ~path:sp a ~qpa:1 in
      check "open sequence (parametric): the range guard is against seq.len s"
        (List.exists cs ~f:(fun c ->
             let t = Formula.str_of c in
             String.is_substring t ~substring:"seq.len"
             && String.is_substring t ~substring:"$s"));
      check "open sequence (parametric): the value reads the sequence by seq.nth"
        (match args with
        | [ _; v ] -> String.is_substring (Term.str_of v) ~substring:"seq.nth"
        | _ -> false)
  | exception PCSP.Problem.NoTemplate _ -> check "open sequence: read, not refused" false);
  check "open sequence without the sentinel: refused, there is no cell to offer"
    (match A.eval_path ~params:ps sp s with
    | _ -> false
    | exception PCSP.Problem.NoTemplate _ -> true);
  check "open sequence over an unbound variable: refused"
    (match A.eval_path ~sentinel:true ~params:none sp (Term.mk_var (Ident.Tvar "s_free") sq) with
    | _ -> false
    | exception PCSP.Problem.NoTemplate _ -> true)

(* --- VALUES as candidate indices: the integer values other arrays hold at
       their offered cells ([int_values_of_cells]) added at each integer level of
       one more array ([add_at_int_levels]).  A sequence holding 42 makes an
       array's integer level offer 42 with a limit of one or more, and not with a
       limit of zero; a value two arrays hold is offered once; the limit caps the
       number of values; a level of another sort is left alone --- *)
let () =
  let sq = T_seq.mk_seq_sort int in
  let sp =
    match PCSatCommon.CellQual.array_paths ~sequences:true [ sq ] with
    | [ p ] -> p
    | _ -> failwith "setup: a Seq Int parameter must be one path"
  in
  let seq_cells t =
    let a = A.eval_path ~params:none sp t in
    A.cell_tuples ~path:sp a
      (A.level_candidates ~path:sp ~extra:[] ~from_array:true ~witnesses:[] a)
  in
  (* the sequence [42] and the array storing 42 at index 9 *)
  let s42 = seq_cells (T_seq.mk_unit int (i 42)) in
  let a = read ~params:none (store int int (const int int (i 0)) (i 9) (i 42)) in
  let p = path [ int ] int in
  let a_cells = A.cell_tuples ~path:p a (A.level_candidates ~path:p ~extra:[] ~from_array:true ~witnesses:[] a) in
  let offered limit others =
    match
      A.level_candidates ~path:p
        ~extra:(A.add_at_int_levels ~path:p [ [] ] (A.int_values_of_cells ~limit others))
        ~from_array:true ~witnesses:[] a
    with
    | [ lvl ] -> ints lvl
    | _ -> []
  in
  check "cell values: the sequence's cell holds 42"
    (List.exists s42 ~f:(fun (_, v) -> same v (of_old (i 42))));
  check "cell values: 42 is not offered by the array itself" (not (List.mem (offered 0 []) 42 ~equal:Int.equal));
  check "cell values: limit 1 offers the sequence's 42" (List.mem (offered 1 [ s42 ]) 42 ~equal:Int.equal);
  check "cell values: limit 0 does not" (not (List.mem (offered 0 [ s42 ]) 42 ~equal:Int.equal));
  check "cell values: limit 0 gives no values" (List.is_empty (A.int_values_of_cells ~limit:0 [ s42 ]));
  check "cell values: a value two arrays hold is offered once"
    (List.equal Int.equal (ints (A.int_values_of_cells ~limit:5 [ s42; a_cells; s42 ])) [ 42; 0 ]);
  let many =
    seq_cells
      (List.fold (List.init 4 ~f:(fun k -> 100 + k)) ~init:(T_seq.mk_unit int (i 99)) ~f:(fun acc v ->
           T_seq.mk_concat int acc (T_seq.mk_unit int (i v))))
  in
  let vs = ints (A.int_values_of_cells ~limit:3 [ many ]) in
  check "cell values: the limit caps the values" (List.length vs = 3);
  check "cell values: without a cap all five distinct values"
    (List.length (A.int_values_of_cells ~limit:100 [ many ]) = 5);
  check "cell values: the first values in offer order" (List.equal Int.equal vs [ 99; 100; 101 ]);
  let sv = Sort.mk_fresh_svar () in
  check "cell values: a level of another sort is left alone"
    (match A.add_at_int_levels ~path:(path [ sv; int ] int) [ []; [] ] [ of_old (i 42) ] with
    | [ l0; l1 ] -> List.is_empty l0 && List.equal Int.equal (ints l1) [ 42 ]
    | _ -> false)

(* --- a GOAL example's variant cells ([goal_cell_variants]).  Two shapes whose
       failing tuple no offer contained: [q(c, v[k])] fails at the sequence's
       position [k] paired with the index [v[k]] of the curried array [q], and a
       lower bound on [q]'s integer index over a constant array fails only at a
       negative index.  Pinned: those tuples are among the variants; every
       changed cell holds what the array holds there; a changed sequence cell is
       in range; a level of another sort keeps its index; no variant is the
       base tuple or a repeat; the limit caps the list and [0] gives none --- *)
let () =
  let sv = Sort.mk_fresh_svar () in
  let sq = T_seq.mk_seq_sort int in
  let sp =
    match PCSatCommon.CellQual.array_paths ~sequences:true [ sq ] with
    | [ p ] -> p
    | _ -> failwith "setup: a Seq Int parameter must be one path"
  in
  let qp = path [ sv; int ] bool in
  let ps = params [ ("$c", sv) ] in
  let c = of_old (Term.mk_var (Ident.Tvar "$c") sv) in
  let q_of v = read ~params:ps (const sv (arr int bool) (const int bool v)) in
  let seq3 = A.eval_path ~sentinel:true ~params:none sp (T_seq.mk_unit int (i 3)) in
  let cell_key (k, (idxs, v)) = (k, List.map idxs ~f:key, key v) in
  let apply base changes =
    List.map2_exn base changes ~f:(fun (k, cell) ch -> (k, Option.value ch ~default:cell))
  in
  let true_cells ~paths ~arrays base changes =
    List.for_all changes ~f:(fun ch ->
        List.for_all2_exn base ch ~f:(fun (k, _) -> function
          | None -> true
          | Some (idxs, v) -> (
              let pth = List.nth_exn paths k in
              let a = List.Assoc.find_exn arrays ~equal:Int.equal k in
              same v
                (A.value_at ~index_sorts:pth.PCSatCommon.CellQual.index_sorts
                   ~elem_sort:pth.PCSatCommon.CellQual.elem_sort (A.Node a) idxs)
              &&
              match (PCSatCommon.CellQual.is_sequence pth, a.A.seq_len, idxs) with
              | true, Some n, [ Logic.Con (Logic.IntTerm.Int z, _) ] ->
                  0 <= Z.to_int z && Z.to_int z < n
              | true, _, _ -> false
              | false, _, _ -> true)))
  in
  (* decuple's shape: [q] false everywhere, the base tuple reading [q] at
     [(c, 1)] and the sequence [3] at its sentinel *)
  let paths = [ qp; sp ] in
  let arrays = [ (0, q_of (T_bool.mk_false ())); (1, seq3) ] in
  let base =
    [ (0, ([ c; of_old (i 1) ], of_old (T_bool.mk_false ())));
      (1, ([ of_old (i A.seq_sentinel_index) ], A.seq_sentinel_value int)) ]
  in
  let changes = A.goal_cell_variants ~level_terms:(fun _ -> []) ~paths ~arrays ~extra_values:[ of_old (i (-1)) ] ~limit:20 base in
  let variants = List.map changes ~f:(apply base) in
  let wanted =
    [ (0, ([ c; of_old (i 3) ], of_old (T_bool.mk_false ()))); (1, ([ of_old (i 0) ], of_old (i 3))) ]
  in
  check "goal variants: (q at (c, v[0]), v at 0) is offered"
    (List.exists variants ~f:(fun v ->
         List.equal Stdlib.( = ) (List.map v ~f:cell_key) (List.map wanted ~f:cell_key)));
  check "goal variants: every changed cell is a true, in-range cell of its array"
    (true_cells ~paths ~arrays base changes);
  check "goal variants: the non-integer level keeps its index"
    (List.for_all variants ~f:(fun v ->
         match List.Assoc.find v ~equal:Int.equal 0 with
         | Some (x :: _, _) -> same x c
         | _ -> false));
  check "goal variants: at most two columns change"
    (List.for_all changes ~f:(fun ch -> List.count ch ~f:Option.is_some <= 2));
  check "goal variants: none is the base tuple, none repeats"
    (let keys = List.map variants ~f:(List.map ~f:cell_key) in
     (not (List.mem keys (List.map base ~f:cell_key) ~equal:Stdlib.( = )))
     && not (List.contains_dup keys ~compare:Stdlib.compare));
  check "goal variants: the limit caps the list"
    (List.length
       (A.goal_cell_variants ~level_terms:(fun _ -> []) ~paths ~arrays ~extra_values:[ of_old (i (-1)) ] ~limit:2 base)
    = 2);
  check "goal variants: limit 0 gives none"
    (List.is_empty (A.goal_cell_variants ~level_terms:(fun _ -> []) ~paths ~arrays ~extra_values:[] ~limit:0 base));
  (* generic_sum's shape: [q] true everywhere, one array, base at [(c, 0)] *)
  let arrays1 = [ (0, q_of (T_bool.mk_true ())) ] in
  let base1 = [ (0, ([ c; of_old (i 0) ], of_old (T_bool.mk_true ()))) ] in
  let changes1 =
    A.goal_cell_variants ~level_terms:(fun _ -> []) ~paths:[ qp ] ~arrays:arrays1 ~extra_values:[ of_old (i (-1)) ] ~limit:5
      base1
  in
  check "goal variants: the negative index (c, -1) is offered over a constant array"
    (List.exists changes1 ~f:(function
      | [ Some ([ x; j ], v) ] ->
          same x c && same j (of_old (i (-1))) && same v (of_old (T_bool.mk_true ()))
      | _ -> false));
  check "goal variants: (c, -1) is a true cell"
    (true_cells ~paths:[ qp ] ~arrays:arrays1 base1 changes1);
  (* a level of another sort moves to the argument terms of that sort: [q]
     stores [true] at [d] only, so the variant at [(d, 0)] reads [true] *)
  let d = of_old (Term.mk_var (Ident.Tvar "$d") sv) in
  let arrays2 =
    [ (0, read ~params:(params [ ("$c", sv); ("$d", sv) ])
            (store sv (arr int bool) (const sv (arr int bool) (const int bool (T_bool.mk_false ())))
               (Term.mk_var (Ident.Tvar "$d") sv) (const int bool (T_bool.mk_true ())))) ]
  in
  let base2 = [ (0, ([ c; of_old (i 0) ], of_old (T_bool.mk_false ()))) ] in
  let changes2 =
    A.goal_cell_variants ~level_terms:(fun _ -> [ c; d ]) ~paths:[ qp ] ~arrays:arrays2
      ~extra_values:[] ~limit:5 base2
  in
  check "goal variants: a non-integer level moves to an argument term of its sort"
    (List.exists changes2 ~f:(function
      | [ Some ([ x; j ], v) ] ->
          same x d && same j (of_old (i 0)) && same v (of_old (T_bool.mk_true ()))
      | _ -> false));
  check "goal variants: the moved non-integer cell is a true cell"
    (true_cells ~paths:[ qp ] ~arrays:arrays2 base2 changes2);
  (* two levels of one cell: from [(c, 0)] to [(d, -1)] *)
  let changes3 =
    A.goal_cell_variants ~level_terms:(fun _ -> [ c; d ]) ~paths:[ qp ] ~arrays:arrays2
      ~extra_values:[ of_old (i (-1)) ] ~limit:20 base2
  in
  check "goal variants: a cell moved at two levels, (d, -1), is offered"
    (List.exists changes3 ~f:(function
      | [ Some ([ x; j ], v) ] ->
          same x d && same j (of_old (i (-1))) && same v (of_old (T_bool.mk_true ()))
      | _ -> false));
  check "goal variants: the two-level cells are true cells"
    (true_cells ~paths:[ qp ] ~arrays:arrays2 base2 changes3);
  check "goal variants: with no value held and none extra, nothing is added"
    (List.is_empty
       (A.goal_cell_variants ~level_terms:(fun _ -> []) ~paths:[ qp ] ~arrays:arrays1 ~extra_values:[] ~limit:5 base1))

(* --- [linked_first]: with the limit too small for the plain order to reach
       it, the tuple pairing the array's integer index with the sequence
       cell's value, (q at (c, v[0]), v at 0), is offered; the plain order
       at the same limit offers the sequence move alone.  The order changes
       and the set does not: at a large limit both give the same variants.
       [offers_value_variants]: a goal's body always (limit > 0), a step's
       body only when asked, and never with limit 0 --- *)
let () =
  let sv = Sort.mk_fresh_svar () in
  let sq = T_seq.mk_seq_sort int in
  let sp =
    match PCSatCommon.CellQual.array_paths ~sequences:true [ sq ] with
    | [ p ] -> p
    | _ -> failwith "setup: a Seq Int parameter must be one path"
  in
  let qp = path [ sv; int ] bool in
  let ps = params [ ("$c", sv) ] in
  let c = of_old (Term.mk_var (Ident.Tvar "$c") sv) in
  let q = read ~params:ps (const sv (arr int bool) (const int bool (T_bool.mk_false ()))) in
  let seq3 = A.eval_path ~sentinel:true ~params:none sp (T_seq.mk_unit int (i 3)) in
  let paths = [ qp; sp ] and arrays = [ (0, q); (1, seq3) ] in
  let base =
    [ (0, ([ c; of_old (i 1) ], of_old (T_bool.mk_false ())));
      (1, ([ of_old (i A.seq_sentinel_index) ], A.seq_sentinel_value int)) ]
  in
  let run ?linked_first limit =
    A.goal_cell_variants ?linked_first ~level_terms:(fun _ -> []) ~paths ~arrays
      ~extra_values:[ of_old (i (-1)) ] ~limit base
  in
  let is_linked = function
    | [ Some ([ x; j ], _); Some ([ k ], v) ] ->
        same x c && same j (of_old (i 3)) && same k (of_old (i 0)) && same v (of_old (i 3))
    | _ -> false
  in
  check "linked first: the linked tuple is the first variant at limit 1"
    (match run ~linked_first:true 1 with [ ch ] -> is_linked ch | _ -> false);
  check "linked first: the plain order at limit 1 does not offer it"
    (not (List.exists (run 1) ~f:is_linked));
  let keys l =
    List.sort ~compare:Stdlib.compare
      (List.map l ~f:(List.map ~f:(Option.map ~f:(fun (idxs, v) -> (List.map idxs ~f:key, key v)))))
  in
  check "linked first: the same variants at a large limit"
    (Stdlib.( = ) (keys (run ~linked_first:true 100)) (keys (run 100)));
  check "offer: a goal's body gets variants"
    (A.offers_value_variants ~limit:8 ~step_bodies:false ~has_positive:false);
  check "offer: a step's body does not, unless asked"
    (not (A.offers_value_variants ~limit:8 ~step_bodies:false ~has_positive:true));
  check "offer: a step's body does when asked"
    (A.offers_value_variants ~limit:8 ~step_bodies:true ~has_positive:true);
  check "offer: limit 0 offers nothing"
    (not (A.offers_value_variants ~limit:0 ~step_bodies:true ~has_positive:false))

(* --- 20. model integers beyond a native int.  A counterexample may hold any
       integer, and the cell route keeps them in [Z]: an index beyond 63 bits
       is stored, offered with its neighbours, keyed numerically, related by
       exact differences and summed without wrapping.  And for integers that
       fit, every result is the one the native-int arithmetic gave, which the
       reference functions below restate in that arithmetic. --- *)
let () =
  let big = Z.add (Z.shift_left Z.one 62) (Z.of_int 5) in
  (* 2^62 + 5, above [max_int] = 2^62 - 1 *)
  let huge = Z.shift_left Z.one 70 in
  let zi z = T_int.mk_int z in
  let lz z = Logic.IntTerm.mk_int z in
  let zs ts =
    List.filter_map ts ~f:(function Logic.Con (Logic.IntTerm.Int z, _) -> Some z | _ -> None)
  in
  let zequal = List.equal Z.equal in
  let p = path [ int ] int in
  (* stores at [big] and [-huge]: read, offered, neighbours in [Z] *)
  let a =
    read ~params:none
      (store int int (store int int (const int int (i 0)) (zi big) (zi huge)) (zi (Z.neg huge)) (i 1))
  in
  check "big: the stored indices are read"
    (zequal (List.sort ~compare:Z.compare (zs (A.stored_at_level a 0))) [ Z.neg huge; big ]);
  check "big: the value at the big index"
    (same (at ~sorts:[ int ] ~elem:int a [ zi big ]) (of_old (zi huge)));
  (match
     A.level_candidates ~path:p ~extra:[ [ lz (Z.neg big) ] ] ~from_array:true
       ~witnesses:[ huge; Z.of_int 13 ] a
   with
  | [ lvl ] ->
      let cs = zs lvl in
      let want =
        List.dedup_and_sort ~compare:Z.compare
          ([ Z.pred big; big; Z.succ big; Z.pred (Z.neg huge); Z.neg huge; Z.succ (Z.neg huge) ]
          @ List.init 6 ~f:Z.of_int @ [ huge; Z.of_int 13; Z.neg big ])
      in
      check "big: candidates are the big indices, their neighbours, witnesses and extra, in Z order"
        (zequal cs want)
  | _ -> check "big: one level" false);
  (* the same candidates over small values are the native-int computation's *)
  let small_ref ~stored ~witnesses ~extra =
    List.dedup_and_sort ~compare:Int.compare
      (List.concat_map stored ~f:(fun i -> [ i - 1; i; i + 1 ]) @ List.init 6 ~f:Fn.id @ witnesses @ extra)
  in
  let sa = read ~params:none (store int int (store int int (const int int (i 0)) (i 9) (i 1)) (i (-4)) (i 2)) in
  (match
     A.level_candidates ~path:p ~extra:[ [ lz (Z.of_int 20); lz (Z.of_int (-7)) ] ] ~from_array:true
       ~witnesses:[ Z.of_int 13; Z.of_int 3 ] sa
   with
  | [ lvl ] ->
      check "small: candidates are the native-int ones, in the same order"
        (List.equal Int.equal (ints lvl) (small_ref ~stored:[ -4; 9 ] ~witnesses:[ 13; 3 ] ~extra:[ 20; -7 ]))
  | _ -> check "small: one level" false);
  (* cell keys and dedup: numeric in Z, a printed term before every integer *)
  let cell idx v = ([ lz idx ], lz v) in
  let pcell = ([ Logic.Term.mk_var (Ident.Tvar "$1") ], lz Z.zero) in
  let got = A.dedup_cells [ cell big Z.one; pcell; cell Z.one Z.zero; cell big Z.one; cell (Z.neg huge) big ] in
  check "big: dedup keeps one of each and orders the indices numerically"
    (List.length got = 4
    && Stdlib.( = ) (List.hd_exn got) pcell
    && zequal (List.concat_map (List.tl_exn got) ~f:(fun (is, _) -> zs is)) [ Z.neg huge; Z.one; big ]);
  (* over small values, the order the native-int key under polymorphic compare gave *)
  let old_key (idxs, v) =
    let k t =
      match t with
      | Logic.Con (Logic.IntTerm.Int z, _) -> (Some (Z.to_int z), "")
      | _ -> (None, A.term_key t)
    in
    (List.map idxs ~f:k, k v)
  in
  let smalls =
    [ cell (Z.of_int 3) (Z.of_int 1); pcell; cell (Z.of_int (-2)) Z.zero; cell (Z.of_int 3) Z.zero;
      ([ lz Z.one; lz Z.zero ], lz Z.zero); cell (Z.of_int 3) (Z.of_int 1);
      ([ Logic.Term.mk_var (Ident.Tvar "$2") ], Logic.Term.mk_var (Ident.Tvar "$3")) ]
  in
  let ref_dedup =
    List.dedup_and_sort smalls ~compare:(fun a b -> Stdlib.compare (old_key a) (old_key b))
  in
  check "small: dedup gives the native-int key's cells in its order"
    (List.equal (fun x y -> Stdlib.( = ) (old_key x) (old_key y)) (A.dedup_cells smalls) ref_dedup);
  (* the related filter: exact differences in Z, a difference that would wrap
     a native int is not mistaken for an offset *)
  let a1 = [ cell big Z.zero ] and a2 = [ cell (Z.add big (Z.of_int 3)) Z.zero; cell (Z.of_int 7) Z.zero ] in
  (match A.array_product ~bound:64 ~related:[ Z.zero; Z.of_int 3 ] [ a1; a2 ] with
  | A.Tuples [ [ _; ([ y ], _) ] ] ->
      check "big: related keeps the pair three apart" (zequal (zs [ y ]) [ Z.add big (Z.of_int 3) ])
  | _ -> check "big: related keeps exactly one pair" false);
  let m = Z.of_int Int.max_value in
  (match
     A.array_product ~bound:64 ~related:[ Z.of_int (-2) ]
       [ [ cell m Z.zero ]; [ cell (Z.neg m) Z.zero ] ]
   with
  | A.Tuples ts -> check "big: a wrapping difference is not an offset" (List.is_empty ts)
  | _ -> check "big: related over max_int gives tuples" false);
  (match A.array_product ~bound:64 ~related:[ huge ] [ [ cell Z.zero Z.zero ]; [ cell huge Z.zero ] ] with
  | A.Tuples ts -> check "big: a huge offset relates" (List.length ts = 1)
  | _ -> check "big: huge offset gives tuples" false);
  (* argument indices and their sums in Z *)
  let atom args = Ast.ExAtom.mk_papp (Ident.Pvar "I") (List.map args ~f:(fun _ -> int)) args in
  check "big: argument indices and sums without wrapping"
    (zequal (A.argument_indices [ atom [ zi big; zi big; zi Z.one ] ])
       [ Z.one; big; Z.succ big ]);
  check "big: a sum above a native int"
    (zequal (A.argument_indices [ atom [ zi big; zi huge ] ]) [ big; huge; Z.add big huge ]);
  (* collect_const, through a lambda over an integer index mentioning a big literal *)
  let x = Ident.Tvar "x" in
  let lam =
    T_array.mk_lambda (x, int) int
      (ite (Formula.eq (Term.mk_var x int) (zi big)) (i 1) (i 0))
  in
  check "big: a lambda is sampled at a big literal it mentions"
    (let la = read ~params:none lam in
     List.exists (zs (A.stored_at_level la 0)) ~f:(Z.equal big)
     && same (at ~sorts:[ int ] ~elem:int la [ zi big ]) (of_old (i 1)));
  (* a sequence store at an index beyond a native int changes no element *)
  let s1 = T_seq.mk_concat int (T_seq.mk_unit int (i 4)) (T_seq.mk_unit int (i 5)) in
  check "big: a sequence store far outside changes nothing"
    (match A.seq_elements_old (T_seq.mk_store int s1 (zi big) (i 9)) with
     | Some es -> List.equal (fun a b -> String.equal (Term.str_of a) (Term.str_of b)) es [ i 4; i 5 ]
     | None -> false);
  check "small: a sequence store inside replaces the element"
    (match A.seq_elements_old (T_seq.mk_store int s1 (i 1) (i 9)) with
     | Some es -> List.equal (fun a b -> String.equal (Term.str_of a) (Term.str_of b)) es [ i 4; i 9 ]
     | None -> false);
  (* the witness channel *)
  let module Q = PCSatCommon.CellQual in
  let witness_state = Q.WitnessState.create () in
  let other_witness_state = Q.WitnessState.create () in
  Q.record_witness witness_state huge;
  check "big: a fresh witness state does not inherit another run's witness"
    (List.is_empty (Q.witnesses other_witness_state));
  check "big: a big witness outside the offer is reported"
    (zequal (Q.note_offer witness_state [ Z.zero; big ]) [ huge ]);
  check "big: another state does not inherit a reported miss"
    (List.is_empty (Q.unoffered other_witness_state));
  Q.record_witness witness_state big;
  check "big: a big witness inside the offer is not"
    (List.is_empty (Q.note_offer witness_state [ big ]));
  check "big: witnesses in Z order"
    (zequal (Q.witnesses witness_state) [ big; huge ]);
  Q.clear_witnesses witness_state

let () =
  printf "cell array: %d ok, %d violations\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
