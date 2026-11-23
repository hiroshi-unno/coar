(* Two exact rewrites on the labeling's propositional path.
 *
 * Part 1: does [PropLogic.Formula.cnf_of], built onto an accumulator, return
 * the very list the appending form ([cnf_of_appending]) returns?  3,000 random
 * formulas over a few atoms with constants, negated atoms, double negations
 * and conjunctions and disjunctions, half of them built by the left-nesting
 * [and_of]/[or_of] the labeling uses; plus one unsupported formula (a negated
 * conjunction), which both must refuse with the same message.
 *
 * Part 2: is sorting a list of formulas and dropping repeats
 * ([List.dedup_and_sort ~compare:Stdlib.compare]) the list a [Set.Poly] of them
 * returns?  2,000 random lists with repeats.  A mutant that sorts without
 * dropping repeats must be told apart.
 *
 * Part 3: the labeling shares one clause set's abstractions between the
 * queries of a search and converts each conjunct once.  Is the clausal form
 * of [and_of l] the concatenation of its conjuncts' clausal forms, in list
 * order?  And is [merge_sorted] of two sorted, repeat-free lists the sorted,
 * repeat-free list of their concatenation?  2,000 random pairs of lists with
 * shared elements; a mutant merge that keeps both copies of a shared formula
 * must be told apart.
 *
 *   dune build test/prop_cnf_accumulate.exe && ./_build/default/test/prop_cnf_accumulate.exe *)

open Core
open Ast.PropLogic

let atoms = [| "A1"; "A2"; "A3"; "A4" |]
let pick a = a.(Random.int (Array.length a))

let rec gen d =
  match if d <= 0 then Random.int 5 else Random.int 9 with
  | 0 -> Formula.mk_atom (pick atoms)
  | 1 -> Formula.mk_neg (Formula.mk_atom (pick atoms))
  | 2 -> Formula.mk_true ()
  | 3 -> Formula.mk_false ()
  | 4 -> Formula.mk_neg (Formula.mk_neg (Formula.mk_atom (pick atoms)))
  | 5 | 6 -> Formula.mk_and (gen (d - 1)) (gen (d - 1))
  | 7 -> Formula.mk_or (gen (d - 1)) (gen (d - 1))
  | _ ->
      (if Random.bool () then Formula.and_of else Formula.or_of)
        (List.init (1 + Random.int 6) ~f:(fun _ -> gen (d - 2)))

let () =
  Random.init 20261027;
  let bad = ref 0 and clauses = ref 0 in
  for _ = 1 to 3000 do
    let phi = gen 5 in
    let a = Formula.cnf_of phi and b = Formula.cnf_of_appending phi in
    clauses := !clauses + List.length a;
    if not (Stdlib.( = ) a b) then (
      incr bad;
      printf "MISMATCH on %s\n" (Formula.str_of phi))
  done;
  let unsupported =
    Formula.mk_and (Formula.mk_atom "A1")
      (Formula.mk_neg (Formula.mk_and (Formula.mk_atom "A2") (Formula.mk_atom "A3")))
  in
  let msg f = try ignore (f unsupported); "none" with Failure m -> m in
  let same_refusal =
    String.equal (msg Formula.cnf_of) (msg Formula.cnf_of_appending)
    && not (String.equal (msg Formula.cnf_of) "none")
  in
  printf "part 1: formulas 3000, clauses %d, mismatches %d, same refusal %b\n" !clauses !bad
    same_refusal;
  let bad2 = ref 0 and caught = ref false in
  for _ = 1 to 2000 do
    let l = List.init (Random.int 30) ~f:(fun _ -> gen 2) in
    let by_set = Set.to_list (Set.Poly.of_list l) in
    let by_sort = List.dedup_and_sort ~compare:Stdlib.compare l in
    if not (Stdlib.( = ) by_set by_sort) then incr bad2;
    if not (Stdlib.( = ) by_set (List.sort ~compare:Stdlib.compare l)) then caught := true
  done;
  printf "part 2: lists 2000, mismatches %d, mutant told apart %b\n" !bad2 !caught;
  let sd l = List.dedup_and_sort ~compare:Stdlib.compare l in
  let pair l = List.map l ~f:(fun phi -> (phi, Formula.cnf_of phi)) in
  let rec mutant xs ys =
    match (xs, ys) with
    | [], r | r, [] -> r
    | (x :: xs' as xl), (y :: ys' as yl) ->
        if Stdlib.compare (fst x) (fst y) <= 0 then x :: mutant xs' yl
        else y :: mutant xl ys'
  in
  let bad3 = ref 0 and caught3 = ref false and shared = ref 0 in
  for _ = 1 to 2000 do
    let common = List.init (Random.int 5) ~f:(fun _ -> gen 3) in
    let xs = common @ List.init (Random.int 20) ~f:(fun _ -> gen 3) in
    let ys = List.init (Random.int 20) ~f:(fun _ -> gen 3) @ common in
    let whole = sd (xs @ ys) in
    let merged = Formula.merge_sorted (pair (sd xs)) (pair (sd ys)) in
    if not (List.is_empty common) then incr shared;
    if not (Stdlib.( = ) (List.map merged ~f:fst) whole) then incr bad3;
    if
      not
        (Stdlib.( = )
           (Formula.cnf_of (Formula.and_of whole))
           (List.concat_map merged ~f:snd))
    then incr bad3;
    if
      not
        (Stdlib.( = )
           (List.map (mutant (pair (sd xs)) (pair (sd ys))) ~f:fst)
           whole)
    then caught3 := true
  done;
  printf "part 3: pairs 2000, with shared formulas %d, mismatches %d, mutant told apart %b\n"
    !shared !bad3 !caught3;
  if !bad > 0 || !bad2 > 0 || !bad3 > 0 || (not same_refusal) || (not !caught) || not !caught3
  then exit 1
