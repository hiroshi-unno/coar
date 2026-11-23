(* Does unit propagation over example clauses keep each derived unit's sources without copies?
 *
 * [ExClauseSet.unit_propagation] pairs every example clause with the examples it was derived
 * from.  A unit derived through a clause with two removed literals carries the sources of both
 * units that removed them, and in a ladder of such clauses the two branches share every source
 * below them.  Appending the sources as lists kept a shared source once per path, so the list of
 * the top unit doubled with every rung: on a termination problem's dual, whose head disjunctions
 * are exactly such clauses, one list passed 150 000 entries over a few hundred distinct examples,
 * and on another run the labeling phase exhausted 20 GB.
 *
 * The ladder below has [depth] rungs over the atoms P(i) and Q(i):
 *
 *   negative   P(depth) => ,  Q(depth) =>
 *   undecided  P(i) => P(i+1) \/ Q(i+1),  Q(i) => P(i+1) \/ Q(i+1)    for i < depth
 *
 * What is held: propagation makes every P(i) and Q(i) negative (the verdict); each derived unit's
 * source list has no duplicate; and the sources of P(0) are exactly the input examples other
 * than the clause of Q(0), 2 * depth + 1 of them.  With list appends the last two fail at once:
 * P(0)'s list has 2^(depth+1) - 1 entries, 524 287 at depth 18.
 *
 * Build and run with
 *   dune build test/unit_propagation_sources.exe && ./_build/default/test/unit_propagation_sources.exe *)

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

let depth = 18
let sorts = [ T_int.SInt ]
let int n = T_int.mk_int (Z.of_int n)
let atom name i = ExAtom.mk_papp (Ident.Pvar name) sorts [ int i ]
let p i = atom "P" i
let q i = atom "Q" i

let clause pos neg =
  ExClause.canon
    { ExClause.positive = Set.Poly.of_list pos; negative = Set.Poly.of_list neg }

let negatives = [ clause [] [ p depth ]; clause [] [ q depth ] ]

let undecided =
  List.concat
  @@ List.init depth ~f:(fun i ->
         [
           clause [ p (i + 1); q (i + 1) ] [ p i ];
           clause [ p (i + 1); q (i + 1) ] [ q i ];
         ])

let inputs = negatives @ undecided
let tag exs = Set.Poly.of_list @@ List.map exs ~f:(fun ex -> (ex, [ ex ]))

let () =
  printf "=== a ladder of %d rungs, %d input examples\n" depth (List.length inputs);
  match
    ExClauseSet.unit_propagation Set.Poly.empty Set.Poly.empty (tag negatives)
      (tag undecided)
  with
  | `Unsat _ -> check "propagation does not conflict" false
  | `Result (pos, neg, und) ->
      check "propagation does not conflict" true;
      check "no positive unit is derived" (Set.is_empty pos);
      check "no undecided clause is left" (Set.is_empty und);
      let negated =
        Set.Poly.map neg ~f:(fun (ex, _) -> ExClause.exatom_of_uclause ex)
      in
      check "every P(i) and Q(i) is negative"
        (List.for_all (List.init (depth + 1) ~f:Fn.id) ~f:(fun i ->
             Set.exists negated ~f:(ExAtom.equal (p i))
             && Set.exists negated ~f:(ExAtom.equal (q i))));
      let longest =
        Set.fold neg ~init:0 ~f:(fun acc (_, srcs) -> max acc (List.length srcs))
      in
      printf "     longest source list: %d\n" longest;
      check "no source list holds a copy"
        (Set.for_all neg ~f:(fun (_, srcs) ->
             List.length srcs = Set.length (Set.Poly.of_list srcs)));
      let top =
        Set.find_map neg ~f:(fun (ex, srcs) ->
            if ExAtom.equal (ExClause.exatom_of_uclause ex) (p 0) then Some srcs
            else None)
      in
      let expected =
        List.filter inputs ~f:(fun ex ->
            not (ExClause.equal ex (clause [ p 1; q 1 ] [ q 0 ])))
      in
      check "the sources of P(0) are exactly the inputs other than Q(0)'s clause"
        (match top with
        | None -> false
        | Some srcs ->
            List.length srcs = List.length expected
            && List.for_all expected ~f:(fun ex ->
                   List.exists srcs ~f:(ExClause.equal ex)));
      printf "%d ok, %d violations\n" !ok !bad;
      if !bad > 0 then exit 1
