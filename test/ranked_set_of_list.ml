(* Does [ClauseSubsume.of_list_ranked] build the very tree [Set.Poly.of_list]
 * builds?
 *
 * The subsumption's result set is built by inserting the kept clauses with
 * their ranks compared instead of the clauses; the claim is that the tree is
 * the same node for node (same shape, same elements), since every insertion
 * sees comparisons of the same signs.  Checked on 3000 random clause sets
 * (1 to 60 clauses, pure parts drawn from a pool with large members), each
 * with a random subset kept in a random order: the trees, compared with
 * [Stdlib.compare] (which stops at physically equal elements, so the
 * comparator closures inside the clauses are never reached), must be equal.
 * A mutant that numbers the ranks in descending order must be told apart on
 * some set, so the comparison is not vacuous.  No solver runs.
 *
 *   dune build test/ranked_set_of_list.exe && ./_build/default/test/ranked_set_of_list.exe *)

open Core
open Ast
open Ast.LogicOld
module CS = Preprocessing.PvarEliminator.ClauseSubsume

let int_s = T_int.SInt
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z" |]

let pool =
  Array.init 40 ~f:(fun i ->
      let base = Formula.geq (v vars.(i mod 3)) (num i) in
      if i mod 5 = 0 then
        Formula.or_of
          (base
          :: List.init 25 ~f:(fun j ->
                 Formula.leq (T_int.mk_add (v vars.(j mod 3)) (num j)) (num (i + j))))
      else base)

let clause () =
  let phi =
    Formula.or_of
      (List.init (1 + Random.int 3) ~f:(fun _ -> pool.(Random.int (Array.length pool))))
  in
  let atoms () =
    Set.Poly.of_list
      (List.init (Random.int 2) ~f:(fun _ ->
           Atom.mk_pvar_app (Ident.Pvar (if Random.bool () then "P" else "Q"))
             [ int_s ] [ v vars.(Random.int 3) ]))
  in
  (Map.Poly.empty, atoms (), atoms (), phi)

let tree s = Base.Set.Using_comparator.to_tree s

let () =
  Random.init 20261028;
  let ok = ref 0 and bad = ref 0 and mutant_caught = ref false in
  for _ = 1 to 3000 do
    let cls = Set.Poly.of_list (List.init (1 + Random.int 60) ~f:(fun _ -> clause ())) in
    let ranked = List.mapi (Set.to_list cls) ~f:(fun r cl -> (cl, r)) in
    let kept =
      List.filter ranked ~f:(fun _ -> Random.int 3 > 0)
      |> List.map ~f:(fun x -> (Random.bits (), x))
      |> List.sort ~compare:(fun (a, _) (b, _) -> Int.compare a b)
      |> List.map ~f:snd
    in
    let expected = Set.Poly.of_list (List.map kept ~f:fst) in
    let got = CS.of_list_ranked kept in
    if Stdlib.compare (tree expected) (tree got) = 0 then incr ok else incr bad;
    let mutant = CS.of_list_ranked (List.map kept ~f:(fun (cl, r) -> (cl, -r))) in
    if Stdlib.compare (tree expected) (tree mutant) <> 0 then mutant_caught := true
  done;
  printf "%d sets, %d equal trees, %d violations, mutant %s\n" (!ok + !bad) !ok !bad
    (if !mutant_caught then "caught" else "NOT caught");
  if !bad > 0 || not !mutant_caught then exit 1;
  print_endline "OK"
