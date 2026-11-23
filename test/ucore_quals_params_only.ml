(* Does reading an unsat core's solution back as qualifiers, with
   [learning.ucore_params_only] on, recognise a qualifier it has already learned?

   A celled template's solution comes back as [forall j. phi(x, j, a[j])], and
   the learning step takes the atoms of it, which leaves [j] free.  The name of
   [j] is drawn afresh whenever the solution is rebuilt, so the same learned
   solution arrives, round after round, as alpha-variants of itself.  Held
   here, over two such variants [s1] and [s2] of one solution, with
   [learned s] the set of atoms the learning step takes out of [s]:
     (a) the switch is needed: [learned s1] and [learned s2] differ, so a
         test "is anything new?" against the qualifiers already held says yes
         every round;
     (b) with the filter, the two sets are equal, so the second round learns
         nothing new -- the condition under which a synthesis round goes on to
         widen the template's shape;
     (c) every kept qualifier has its free variables among the parameters;
     (d) nothing over the parameters is lost: an atom of the solution that
         mentions only parameters, or no variable at all, is kept;
     (e) the filter only removes: its result is a subset of its input.
   No solver is run.
     dune build test/ucore_quals_params_only.exe \
       && ./_build/default/test/ucore_quals_params_only.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let arr_sort = T_array.SArray (int, int)
let x1 = Ident.Tvar "x1"
let x3 = Ident.Tvar "x3"
let x4 = Ident.Tvar "x4"
let params = [ (x1, arr_sort); (x3, int); (x4, int) ]
let v x s = Term.mk_var x s

(* [forall j. (j <= x3 - 1 \/ a[j] >= 0)] /\ x3 >= x4 /\ 0 <= 1, with [j]
   named [jname] -- one variant of the learned solution per name *)
let solution jname =
  let j = Ident.Tvar jname in
  Formula.and_of
    [
      Formula.forall
        [ (j, int) ]
        (Formula.or_of
           [
             Formula.leq (v j int) (T_int.mk_sub (v x3 int) (T_int.one ()));
             Formula.geq
               (T_array.mk_select int int (v x1 arr_sort) (v j int))
               (T_int.zero ());
           ]);
      Formula.geq (v x3 int) (v x4 int);
      Formula.leq (T_int.zero ()) (T_int.one ());
    ]

(* the atoms the learning step takes out of a solution, as it takes them *)
let learned phi =
  let pos, neg = Formula.atoms_of phi in
  Set.union
    (Set.Poly.map ~f:Formula.mk_atom pos)
    (Set.Poly.map ~f:Formula.mk_atom neg)

let filtered phi =
  Synthesis.SolutionTemplate.params_only_quals ~params (learned phi)

let () =
  let s1 = solution "#tvar100" and s2 = solution "#tvar200" in
  check "(a) the unfiltered atoms of two variants differ"
    (not (Set.equal (learned s1) (learned s2)));
  check "(b) the filtered atoms of two variants are equal"
    (Set.equal (filtered s1) (filtered s2));
  check "(b) the second round learns nothing new"
    (Set.is_empty (Set.diff (filtered s2) (filtered s1)));
  let pvs = Set.Poly.of_list @@ List.map ~f:fst params in
  check "(c) every kept qualifier is over the parameters"
    (Set.for_all (filtered s1) ~f:(fun q ->
         Set.is_subset (Formula.tvs_of q) ~of_:pvs));
  let over_params =
    Set.filter (learned s1) ~f:(fun q ->
        Set.is_subset (Formula.tvs_of q) ~of_:pvs)
  in
  check "(d) the solution has atoms over the parameters to keep"
    (Set.length over_params >= 2);
  check "(d) every atom over the parameters is kept"
    (Set.is_subset over_params ~of_:(filtered s1));
  check "(e) the filter only removes"
    (Set.is_subset (filtered s1) ~of_:(learned s1));
  printf "ucore_quals_params_only: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
