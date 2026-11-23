(* Does the hypothesis space keep both families of terms a sequence contributes?

   A sequence gives the space its LENGTH, which is an integer, and its ELEMENTS
   at the index terms in scope, which have the element sort.  Those are two
   destinations, and for a sequence of integers they are the same destination --
   which is the common case, and the one where writing them one after another
   dropped the first.  The lengths were lost for every `Seq Int` and kept for
   every `Seq Real`, so a corpus of real-valued sequences would show nothing.

   This is a property of one function and needs no solver, which is why it is a
   test rather than a benchmark: nothing in the corpus states what the term map
   should contain.

   The second half is the curried-array leaf read ([QualArr.update_term_map
   ?curried_leaf_reads]): an array [x : a -> seq(int) -> a -> bool] must reach
   [x[t1][t2][t3] : bool] in one step with each [ti] one of the map's terms of
   that position's sort, no default instance of the sort variable [a] (a
   variable no parameter binds), no intermediate array filed by the new step,
   nothing when the product exceeds the limit, an integer leaf filed under
   [int], and with the switch off exactly the old one-level update.

   Build and run with
     dune build test/qual_term_map.exe && ./_build/default/test/qual_term_map.exe *)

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

(* the term map a sequence variable and an integer variable start from *)
let updated_for se =
  let sq = Term.mk_var (Ident.Tvar "s") (T_seq.SSeq se) in
  let i = Term.mk_var (Ident.Tvar "i") T_int.SInt in
  let terms = Set.Poly.singleton (sq, []) in
  let tm =
    Map.Poly.of_alist_exn
      [
        (T_seq.SSeq se, terms);
        (T_int.SInt, Set.Poly.singleton (i, []));
      ]
  in
  (QualSeq.update_term_map ~depth:1 (T_seq.SSeq se) terms tm, i)

let has set ~f = Set.exists set ~f:(fun (t, _) -> f t)


(* ---- curried leaf reads ---- *)

let rec depth_of_select t =
  match T_array.let_select t with
  | exception _ -> 0
  | _, _, a, _, _ -> 1 + depth_of_select a

let is_dummy_var t =
  match t with
  | Term.Var (Ident.Tvar n, _, _) -> String.is_prefix n ~prefix:"dummy_"
  | _ -> false

let rec mentions_dummy t =
  is_dummy_var t
  ||
  match T_array.let_select t with
  | exception _ -> false
  | _, _, a, i, _ -> mentions_dummy a || mentions_dummy i

let curried_cases () =
  let a = Sort.SVar (Ident.Svar "a") in
  let sq = T_seq.SSeq T_int.SInt in
  let xs = T_array.SArray (a, T_array.SArray (sq, T_array.SArray (a, T_bool.SBool))) in
  let x = Term.mk_var (Ident.Tvar "x") xs in
  let c = Term.mk_var (Ident.Tvar "c") a in
  let d = Term.mk_var (Ident.Tvar "d") a in
  let s = Term.mk_var (Ident.Tvar "s") sq in
  let xterms = Set.Poly.singleton (x, []) in
  let tm =
    Map.Poly.of_alist_exn
      [
        (xs, xterms);
        (a, Set.Poly.of_list [ (c, []); (d, []) ]);
        (sq, Set.Poly.singleton (s, []));
      ]
  in
  let bools m =
    Option.value ~default:Set.Poly.empty (Map.Poly.find m T_bool.SBool)
  in
  let leaf_reads m = Set.filter (bools m) ~f:(fun (t, _) -> depth_of_select t = 3) in
  let on = QualArr.update_term_map ~depth:1 ~curried_leaf_reads:1000 xs xterms tm in
  let off = QualArr.update_term_map ~depth:1 xs xterms tm in
  let want = T_array.mk_select a T_bool.SBool
      (T_array.mk_select sq (T_array.SArray (a, T_bool.SBool))
         (T_array.mk_select a (T_array.SArray (sq, T_array.SArray (a, T_bool.SBool))) x c)
         s) d in
  check "curried: x[c][s][d] is a Boolean term with the switch on"
    (Set.exists (bools on) ~f:(fun (t, _) -> Stdlib.(t = want)));
  (* index sets: a -> {c, d}; seq(int) -> {s, empty} (the empty sequence is a
     closed default instance and stays) *)
  check "curried: 2 x 2 x 2 leaf reads, no more"
    (Set.length (leaf_reads on) = 8);
  check "curried: no leaf read mentions a sort-variable dummy"
    (Set.for_all (leaf_reads on) ~f:(fun (t, _) -> not (mentions_dummy t)));
  check "curried: no one-level read at a sort-variable dummy with the switch on"
    (Map.Poly.for_all on ~f:(Set.for_all ~f:(fun (t, _) -> not (mentions_dummy t))));
  check "curried: the old update still reads at the dummy with the switch off"
    (Map.Poly.exists off ~f:(Set.exists ~f:(fun (t, _) -> mentions_dummy t)));
  check "curried: switch off adds no leaf read" (Set.is_empty (leaf_reads off));
  check "curried: no term of the second intermediate sort a -> bool"
    (not (Map.Poly.mem on (T_array.SArray (a, T_bool.SBool))));
  let limited = QualArr.update_term_map ~depth:1 ~curried_leaf_reads:7 xs xterms tm in
  check "curried: a product above the limit adds nothing"
    (Set.is_empty (leaf_reads limited));
  (* an integer leaf over integer indices: {i, 0, 1} at each of two positions *)
  let ys = T_array.SArray (T_int.SInt, T_array.SArray (T_int.SInt, T_int.SInt)) in
  let y = Term.mk_var (Ident.Tvar "y") ys in
  let i = Term.mk_var (Ident.Tvar "i") T_int.SInt in
  let yterms = Set.Poly.singleton (y, []) in
  let tm = Map.Poly.of_alist_exn [ (ys, yterms); (T_int.SInt, Set.Poly.singleton (i, [])) ] in
  let on = QualArr.update_term_map ~depth:1 ~curried_leaf_reads:1000 ys yterms tm in
  let ints = Map.Poly.find_exn on T_int.SInt in
  check "curried: an integer leaf gets 3 x 3 reads under int"
    (Set.count ints ~f:(fun (t, _) -> depth_of_select t = 2) = 9);
  (* a one-index array is left to the ordinary update *)
  let zs = T_array.SArray (a, T_bool.SBool) in
  let z = Term.mk_var (Ident.Tvar "z") zs in
  let zterms = Set.Poly.singleton (z, []) in
  let tm = Map.Poly.of_alist_exn [ (zs, zterms); (a, Set.Poly.singleton (c, [])) ] in
  let on = QualArr.update_term_map ~depth:1 ~curried_leaf_reads:1000 zs zterms tm in
  check "curried: a one-index array keeps its one read at the parameter"
    (Set.length (bools on) = 1)

let () =
  (* a sequence of integers: length and element share the integer key *)
  let updated, i = updated_for T_int.SInt in
  let ints = Map.Poly.find_exn updated T_int.SInt in
  check "Seq Int contributes its length" (has ints ~f:T_seq.is_len);
  check "Seq Int contributes its elements" (has ints ~f:T_seq.is_nth);
  check "Seq Int keeps the terms already there"
    (Set.exists ints ~f:(fun (t, _) -> Stdlib.(t = i)));
  (* a sequence of reals: the two destinations differ, which is why this one
     never showed the defect *)
  let updated, i = updated_for T_real.SReal in
  let ints = Map.Poly.find_exn updated T_int.SInt in
  let reals = Map.Poly.find_exn updated T_real.SReal in
  check "Seq Real contributes its length" (has ints ~f:T_seq.is_len);
  check "Seq Real contributes its elements" (has reals ~f:T_seq.is_nth);
  check "Seq Real keeps the terms already there"
    (Set.exists ints ~f:(fun (t, _) -> Stdlib.(t = i)));
  curried_cases ();
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
