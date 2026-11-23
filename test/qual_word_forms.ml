(* With [Transpositions { keep_words = true }] (the qualifier generator's
 * [families.arg_transpositions]), are the swapped forms of an extracted qualifier
 * kept exactly when they put no non-word parameter under [int_to_bv]
 * ([Qual.drop_non_word_forms])?  Held:
 *   - over [w b n1 n2 : Int] with words [w b], the swaps of the bit atom
 *     [bit_b(w) = 0] keep the atom itself and its mirror [bit_w(b) = 0], and
 *     drop every form with [n1] or [n2] under [int_to_bv];
 *   - an extracted qualifier is kept whatever it mentions;
 *   - a qualifier with no [int_to_bv] (an order between two counts) and all
 *     its swaps are kept;
 *   - the result is a subset of the swaps, and with every parameter a word it
 *     is all of them.
 *
 * Build and run from the repository root with
 *   dune build test/qual_word_forms.exe && ./_build/default/test/qual_word_forms.exe *)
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

let si = T_int.SInt
let tv x = Ident.Tvar x
let v x = Term.mk_var (tv x) si
let bv t = T_irb.mk_int_to_bv ~size:(Some 64) t
let bit w b =
  Formula.eq
    (T_bv.mk_bvand ~size:(Some 64)
       (T_bv.mk_bvlshr ~size:(Some 64) (bv (v w)) (bv (v b)))
       (bv (T_int.mk_int Z.one)))
    (bv (T_int.zero ()))

let params = List.map [ "w"; "b"; "n1"; "n2" ] ~f:(fun x -> (tv x, si))
let pset = Set.Poly.of_list (List.map params ~f:fst)
let words = Set.Poly.of_list [ tv "w"; tv "b" ]
let q phi = (params, phi)

let mentions_count_under_bv (_, phi) =
  Set.exists (Qual.int_to_bv_vars phi) ~f:(fun x ->
      Set.mem (Set.Poly.of_list [ tv "n1"; tv "n2" ]) x)

let () =
  let extracted = Set.Poly.of_list [ q (bit "w" "b") ] in
  let permuted = Qual.add_arg_permutations ?limit:None extracted in
  let kept = Qual.drop_non_word_forms ~words ~params:pset ~extracted permuted in
  check "the swaps put a count under int_to_bv (the shape being guarded)"
    (Set.exists permuted ~f:mentions_count_under_bv);
  check "the extracted atom is kept" (Set.mem kept (q (bit "w" "b")));
  check "its mirror over the two words is kept"
    (Set.exists kept ~f:(fun (_, phi) ->
         Set.equal (Qual.int_to_bv_vars phi) words
         && not (Stdlib.( = ) phi (bit "w" "b"))));
  check "no kept form has a count under int_to_bv"
    (not (Set.exists kept ~f:mentions_count_under_bv));
  check "the kept set is a subset of the swaps" (Set.is_subset kept ~of_:permuted);
  check "with every parameter a word, nothing is dropped"
    (Set.equal permuted
       (Qual.drop_non_word_forms ~words:pset ~params:pset ~extracted permuted));
  let foreign = Set.Poly.of_list [ q (bit "n1" "n2") ] in
  check "an extracted qualifier over counts is kept"
    (Set.mem
       (Qual.drop_non_word_forms ~words ~params:pset ~extracted:foreign
          (Qual.add_arg_permutations ?limit:None foreign))
       (q (bit "n1" "n2")));
  let order = Set.Poly.of_list [ q (Formula.leq (v "n1") (v "n2")) ] in
  let order_perm = Qual.add_arg_permutations ?limit:None order in
  check "a qualifier with no int_to_bv keeps all its swaps"
    (Set.equal order_perm
       (Qual.drop_non_word_forms ~words ~params:pset ~extracted:order order_perm));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
