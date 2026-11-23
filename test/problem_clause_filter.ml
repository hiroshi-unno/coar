(* Does the resolution phase's [problem_clause_resolvents_parametric_only]
 * filter ([Resolution.ProblemClauseFilter.keep]) act only on what the
 * problem-clause site added, and on nothing with the site off?
 *
 * Held, over random sets of integers standing for examples (an even number a
 * parametric example, an odd one a ground point), [before] the set before the
 * site and [after] a superset of it:
 *   - with the site on and the filter on, the result is exactly the members
 *     of [after] that are in [before] or parametric (an independent
 *     reference), so every example present before the site is kept and every
 *     ground point the site added is dropped;
 *   - with the site off, or the filter off, the result is [after] itself
 *     (physically), whatever [after] added: with the site off the step's
 *     additions are unit propagation's and the acquisition's, not the site's.
 * Mutation: a [keep] that ignores [site_on] (the code before the filter was
 * made to follow its documentation) drops the added ground points with the
 * site off and fails the second group on every draw that adds one.
 *
 *   dune build test/problem_clause_filter.exe &&
 *   ./_build/default/test/problem_clause_filter.exe *)

open Core

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let parametric n = n % 2 = 0

let () =
  let rng = Random.State.make [| 20261017 |] in
  let ints k = List.init k ~f:(fun _ -> Random.State.int rng 40) in
  let added_ground = ref 0 in
  for _ = 1 to 2000 do
    let before = Set.Poly.of_list (ints (Random.State.int rng 12)) in
    let after =
      Set.union before (Set.Poly.of_list (ints (Random.State.int rng 12)))
    in
    if Set.exists (Set.diff after before) ~f:(Fn.non parametric) then
      incr added_ground;
    let keep ~site_on ~parametric_only =
      Resolution.ProblemClauseFilter.keep ~site_on ~parametric_only ~parametric
        ~before after
    in
    let reference =
      Set.union before (Set.filter after ~f:parametric)
      |> Set.inter after
    in
    check "site on, filter on: the reference"
      (Set.equal (keep ~site_on:true ~parametric_only:true) reference);
    check "site on, filter on: everything present before is kept"
      (Set.is_subset before ~of_:(keep ~site_on:true ~parametric_only:true));
    check "site off, filter on: nothing dropped"
      (phys_equal (keep ~site_on:false ~parametric_only:true) after);
    check "site on, filter off: nothing dropped"
      (phys_equal (keep ~site_on:true ~parametric_only:false) after);
    check "site off, filter off: nothing dropped"
      (phys_equal (keep ~site_on:false ~parametric_only:false) after)
  done;
  check "some draw adds a ground point (the mutation can be seen)"
    (!added_ground > 0);
  printf "problem_clause_filter: %d ok, %d failed (%d draws adding a ground point)\n"
    !ok !bad !added_ground;
  if !bad > 0 then exit 1
