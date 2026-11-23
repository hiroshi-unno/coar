(* The key the upper-bound definition probe keeps its candidate filter's
 * answers under ([PCSat.Solver.ub_filter_key]; the memo is
 * [probes.upper_bound_definition.filter_memo] of the PCSat configuration).
 * The probe reads the input once per candidate and every reading draws the
 * reader's [#tvar<n>] names afresh, so a filter question asked again in a later
 * reading is the earlier one with those names renamed; the memo is exact only
 * if the key identifies a question up to exactly such a renaming.  Checked:
 *
 *   renamed:   a formula and its copy with every [#tvar] name drawn afresh
 *              (bound and free, numbers of other lengths) have one key, and
 *              a formula over reals and its renamed copy too;
 *   sorts:     [x = y] over integers and over reals print alike (the printer
 *              leaves free variables' sorts out) and have different keys;
 *   shape:     a formula with two free variables identified, and one with a
 *              constant changed, have keys different from the original's;
 *   names:     a name that is not a [#tvar] one is not renamed: [x] and [y]
 *              give different keys;
 *   prefix:    [#tvar1] and [#tvar12] in one formula stay two names, and the
 *              formula with them exchanged has the same key as the original
 *              (a renaming), while the one with both made [#tvar1] has not;
 *   order:     the formula with its disjuncts in the other order and its
 *              names drawn afresh has another key (the key is not
 *              order-blind) but the same [ub_filter_fingerprint], which the
 *              probe compares beside the question's position; another
 *              constant, or a free variable at another sort, changes the
 *              fingerprint.
 *
 * Mutation (by hand): with the free variables' sorts left out of the key,
 * [sorts] fails; with the free variables listed in the order of their drawn
 * names rather than of their renamed ones, [prefix]'s exchange fails (the
 * first version of the key had that defect). 
 *
 * Build and run with
 *   dune build test/ub_filter_key.exe && ./_build/default/test/ub_filter_key.exe *)

open Core
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let key = PCSat.Solver.ub_filter_key
let v name sort = Term.mk_var (Ast.Ident.Tvar name) sort
let int n = T_int.mk_int (Z.of_int n)

(* forall (b:int). b >= x + 1 \/ y >= c *)
let sample ~b ~x ~y ?(c = 0) () =
  Formula.or_of
    [
      Formula.mk_forall
        [ (Ast.Ident.Tvar b, T_int.SInt) ]
        (Formula.geq (v b T_int.SInt) (T_int.mk_add (v x T_int.SInt) (int 1)));
      Formula.geq (v y T_int.SInt) (int c);
    ]

let () =
  let base = sample ~b:"#tvar100" ~x:"#tvar7" ~y:"#tvar8" () in
  check "renamed: fresh names of other lengths give the same key"
    (String.equal (key base)
       (key (sample ~b:"#tvar25813" ~x:"#tvar11836" ~y:"#tvar11837" ())));
  let eq x y sort = Formula.eq (v x sort) (v y sort) in
  check "sorts: the same equation over integers and over reals prints alike"
    (String.equal
       (Formula.str_of (eq "#tvar7" "#tvar8" T_int.SInt))
       (Formula.str_of (eq "#tvar7" "#tvar8" T_real.SReal)));
  check "sorts: ... and has different keys"
    (not
       (String.equal
          (key (eq "#tvar7" "#tvar8" T_int.SInt))
          (key (eq "#tvar7" "#tvar8" T_real.SReal))));
  check "renamed: an equation over reals and its renamed copy have one key"
    (String.equal
       (key (eq "#tvar7" "#tvar8" T_real.SReal))
       (key (eq "#tvar30561" "#tvar30575" T_real.SReal)));
  check "shape: two free variables identified give another key"
    (not
       (String.equal (key base)
          (key (sample ~b:"#tvar100" ~x:"#tvar7" ~y:"#tvar7" ()))));
  check "shape: another constant gives another key"
    (not
       (String.equal (key base)
          (key (sample ~b:"#tvar100" ~x:"#tvar7" ~y:"#tvar8" ~c:1 ()))));
  check "names: names other than #tvar ones are not renamed"
    (not
       (String.equal
          (key (sample ~b:"b" ~x:"x" ~y:"z" ()))
          (key (sample ~b:"b" ~x:"y" ~y:"z" ()))));
  let p = sample ~b:"#tvar5" ~x:"#tvar1" ~y:"#tvar12" () in
  check "prefix: #tvar1 and #tvar12 exchanged is a renaming"
    (String.equal (key p)
       (key (sample ~b:"#tvar5" ~x:"#tvar12" ~y:"#tvar1" ())));
  check "prefix: #tvar1 and #tvar12 are two names"
    (not
       (String.equal (key p)
          (key (sample ~b:"#tvar5" ~x:"#tvar1" ~y:"#tvar1" ()))));
  let fp = PCSat.Solver.ub_filter_fingerprint in
  let swapped ~b ~x ~y ?(c = 0) () =
    Formula.or_of
      [
        Formula.geq (v y T_int.SInt) (int c);
        Formula.mk_forall
          [ (Ast.Ident.Tvar b, T_int.SInt) ]
          (Formula.geq (v b T_int.SInt) (T_int.mk_add (v x T_int.SInt) (int 1)));
      ]
  in
  let reordered = swapped ~b:"#tvar9001" ~x:"#tvar77" ~y:"#tvar78" () in
  check "order: the reordered copy has another key"
    (not (String.equal (key base) (key reordered)));
  check "order: ... and the same fingerprint"
    (String.equal (fp base) (fp reordered));
  check "order: another constant changes the fingerprint"
    (not
       (String.equal (fp base)
          (fp (sample ~b:"#tvar100" ~x:"#tvar7" ~y:"#tvar8" ~c:1 ()))));
  check "order: a free variable at another sort changes the fingerprint"
    (not
       (String.equal
          (fp (eq "#tvar7" "#tvar8" T_int.SInt))
          (fp (eq "#tvar7" "#tvar8" T_real.SReal))));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
