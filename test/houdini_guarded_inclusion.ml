(* The guarded inclusions of the Houdini pre-pass
 * ([houdini.candidates.guarded_inclusions], [HoudiniCandidates.range_guards],
 * [HoudiniCandidates.guarded_inclusions]): [forall x. g(x) /\ R[t1][x] =>
 * R[t2][x]] for a constant range [g] the input states on a bound integer.
 * What is held, over an unknown with parameters a, b : A and a relation
 * R : A -> Int -> Bool (and R2 : A -> A -> Bool, with no integer argument):
 *
 *   guard read:   from [forall q. -8 <= q /\ q < 8 => (R[a][q] => R[b][q])]
 *                 one guard, over the one variable the function names, with
 *                 two conjuncts; the same from the existential
 *                 [exists q. -8 <= q /\ q < 8 /\ R[a][q]];
 *   guard refused: a binder whose integer literals mention another variable
 *                 ([forall k. 0 <= k /\ k < n => R[a][k]]) gives none, and the
 *                 constant half ([0 <= k]) is not taken alone; a body that is
 *                 the range only gives none; [limit <= 0] gives none;
 *   offered:      with that guard, each ordered pair of [a], [b] gives one
 *                 atom, a universal over one integer binder whose free
 *                 variables are parameters, none of them an unguarded
 *                 inclusion; R2, with no integer argument, gives none;
 *   bounds:       no guard gives none; the limit bounds it; 0 gives none.
 *
 * No solver is asked.  Build and run from the repository root with
 *   dune build test/houdini_guarded_inclusion.exe && ./_build/default/test/houdini_guarded_inclusion.exe *)

open Core
open Ast
open Ast.LogicOld

module HC = Houdini.Candidates

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let sa = T_dt.SUS ("A", [])
let srel = T_array.SArray (sa, T_array.SArray (T_int.SInt, T_bool.SBool))
let srel2 = T_array.SArray (sa, T_array.SArray (sa, T_bool.SBool))
let x name sort = (Ident.Tvar name, sort)
let a = x "a" sa
let b = x "b" sa
let r = x "r" srel
let n = x "n" T_int.SInt
let var (v, srt) = Term.mk_var v srt
let mem rel t i = Formula.eq (T_array.mk_select_app (var rel) [ t; i ]) (T_bool.mk_true ())
let q = x "q" T_int.SInt
let k = x "k" T_int.SInt
let int i = T_int.from_int i

let range v =
  Formula.mk_and (Formula.geq (var v) (int (-8))) (Formula.lt (var v) (int 8))

(* forall q. -8 <= q < 8 => (R[a][q] => R[b][q]) *)
let phi_const =
  Formula.forall [ q ]
    (Formula.mk_imply (range q)
       (Formula.mk_imply (mem r (var a) (var q)) (mem r (var b) (var q))))

(* exists q. -8 <= q /\ q < 8 /\ R[a][q] *)
let phi_exists =
  Formula.exists [ q ] (Formula.mk_and (range q) (mem r (var a) (var q)))

(* forall k. 0 <= k /\ k < n => R[a][k] *)
let phi_open =
  Formula.forall [ k ]
    (Formula.mk_imply
       (Formula.mk_and (Formula.geq (var k) (int 0)) (Formula.lt (var k) (var n)))
       (mem r (var a) (var k)))

(* forall q. -8 <= q => q < 8: a range only, nothing stated under it *)
let phi_range_only =
  Formula.forall [ q ]
    (Formula.mk_imply (Formula.geq (var q) (int (-8))) (Formula.lt (var q) (int 8)))

let () =
  let gs = HC.range_guards ~limit:4 [ phi_const ] in
  check "guard read: one guard from the universal" (List.length gs = 1);
  (match gs with
  | [ (y, g) ] ->
      check "guard read: over its one variable"
        (Set.equal (Formula.tvs_of g) (Set.Poly.singleton y));
      check "guard read: two conjuncts" (List.length (Formula.conjuncts_list_of g) = 2)
  | _ -> ());
  check "guard read: one guard from the existential"
    (List.length (HC.range_guards ~limit:4 [ phi_exists ]) = 1);
  check "guard refused: a range mentioning another variable"
    (List.is_empty (HC.range_guards ~limit:4 [ phi_open ]));
  check "guard refused: a body that is the range only"
    (List.is_empty (HC.range_guards ~limit:4 [ phi_range_only ]));
  check "guard refused: limit 0"
    (List.is_empty (HC.range_guards ~limit:0 [ phi_const ]));
  let params = [ a; b; r ] in
  let pnames = Set.Poly.of_list (List.map params ~f:fst) in
  let defs = Map.Poly.empty in
  let gi = HC.guarded_inclusions ~guards:gs ~limit:24 ~defs params in
  let plain =
    List.map (HC.inclusions ~limit:24 ~defs params) ~f:Formula.str_of
  in
  printf "%d guarded atoms: %s\n" (List.length gi)
    (String.concat ~sep:" | " (List.map gi ~f:Formula.str_of));
  check "offered: one atom per ordered pair" (List.length gi = 2);
  check "offered: a universal over one integer binder"
    (List.for_all gi ~f:(function
      | Formula.Bind (Formula.Forall, [ (_, s) ], _, _) -> Term.is_int_sort s
      | _ -> false));
  check "offered: free variables among the parameters"
    (List.for_all gi ~f:(fun phi -> Set.is_subset (Formula.tvs_of phi) ~of_:pnames));
  check "offered: no unguarded inclusion among them"
    (List.for_all gi ~f:(fun phi ->
         not (List.mem plain (Formula.str_of phi) ~equal:String.equal)));
  let r2 = x "r2" srel2 in
  check "offered: none for a relation with no integer argument"
    (List.is_empty (HC.guarded_inclusions ~guards:gs ~limit:24 ~defs [ a; b; r2 ]));
  check "bounds: no guard gives none"
    (List.is_empty (HC.guarded_inclusions ~guards:[] ~limit:24 ~defs params));
  check "bounds: the limit bounds it"
    (List.length (HC.guarded_inclusions ~guards:gs ~limit:1 ~defs params) <= 1);
  check "bounds: 0 gives none"
    (List.is_empty (HC.guarded_inclusions ~guards:gs ~limit:0 ~defs params));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
