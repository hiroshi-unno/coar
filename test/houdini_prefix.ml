(* The prefix family of the Houdini-style pre-pass
 * ([HoudiniCandidates.prefix_elements], behind [houdini.candidates.prefix_elements]) and
 * the literals it is given ([HoudiniCandidates.int_literals]).  What is held:
 *
 *   shape:     every atom is a universal over one integer whose free
 *              variables are among the parameters, and it is equivalent (Z3)
 *              to [forall i. 0 <= i < x => s[i] = c] for the sequence, bound
 *              and constant it was built from;
 *   bounds:    a bound is a reached integer term or the length of ANOTHER
 *              reached sequence, never the sequence's own length (that is the
 *              full-range fact, which other families state);
 *   count:     over [s; t; a] (two integer sequences, one integer) and two
 *              constants there are exactly 2 * 2 * 2 atoms; one sequence and
 *              one integer give one per constant;
 *   order:     the atoms come in the order of the constants, then of the
 *              sequences, then of the bounds (checked with the shape);
 *   limits:    the limit bounds the family, 0 gives none, no constant gives
 *              none, no integer sequence gives none, a sequence with no bound
 *              gives none;
 *   capture:   a parameter named like the bound variable is not captured;
 *   literals:  the integer literals of a formula list, each once, smallest
 *              in absolute value first, at most [n];
 *   difference: [prefix_difference_elements] bounds each integer sequence by
 *              the difference of the lengths of two OTHER reached sequences,
 *              in the order constants, sequences, pairs, under its limit.
 *
 * Z3 is asked only the equivalence of each atom with its intended form.
 * Build and run from the repository root with
 *   dune build test/houdini_prefix.exe && ./_build/default/test/houdini_prefix.exe *)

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

let v name sort = (Ident.Tvar name, sort)
let var (x, s) = Term.mk_var x s
let int n = T_int.mk_int (Z.of_int n)
let iseq = T_seq.SSeq T_int.SInt
let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi

let intended s x c =
  let i = (Ident.Tvar "k", T_int.SInt) in
  let iv = var i in
  Formula.forall [ i ]
    (Formula.mk_imply
       (Formula.and_of [ Formula.leq (int 0) iv; Formula.lt iv x ])
       (Formula.eq (T_seq.mk_nth T_int.SInt s iv) c))

let () =
  let s = v "s" iseq and t = v "t" iseq and a = v "a" T_int.SInt in
  let ps = [ s; t; a ] in
  let pset = Set.Poly.of_list (List.map ps ~f:fst) in
  let consts = [ int 0; int 1 ] in
  let pre = HC.prefix_elements ~limit:100 ~consts ps in
  check "count: 2 sequences x 2 bounds x 2 constants" (List.length pre = 8);
  check "shape: each a universal over the parameters only"
    (List.for_all pre ~f:(fun phi ->
         Formula.is_forall phi && Set.is_subset (Formula.tvs_of phi) ~of_:pset));
  let len u = T_seq.mk_len T_int.SInt (var u) in
  let expected =
    List.concat_map consts ~f:(fun c ->
        [
          intended (var s) (var a) c;
          intended (var s) (len t) c;
          intended (var t) (var a) c;
          intended (var t) (len s) c;
        ])
  in
  check "shape: each equivalent to its intended form, in order"
    (List.length expected = List.length pre
    && List.for_all2_exn pre expected ~f:(fun p e -> valid (Formula.mk_iff p e))
    );
  check "bounds: no atom bounds a sequence by its own length"
    (List.for_all pre ~f:(fun phi ->
         not
           (List.exists
              [ (s, len s); (t, len t) ]
              ~f:(fun (u, l) ->
                valid (Formula.mk_iff phi (intended (var u) l (int 0)))
                || valid (Formula.mk_iff phi (intended (var u) l (int 1)))))));
  check "count: one sequence and one integer give one per constant"
    (List.length (HC.prefix_elements ~limit:100 ~consts [ s; a ]) = 2);
  check "limits: the limit bounds it"
    (List.length (HC.prefix_elements ~limit:3 ~consts ps) = 3);
  check "limits: limit 0 gives none"
    (List.is_empty (HC.prefix_elements ~limit:0 ~consts ps));
  check "limits: no constant gives none"
    (List.is_empty (HC.prefix_elements ~limit:100 ~consts:[] ps));
  check "limits: no integer sequence gives none"
    (List.is_empty
       (HC.prefix_elements ~limit:100 ~consts
          [ v "b" (T_seq.SSeq T_bool.SBool); a ]));
  check "limits: a sequence with no bound gives none"
    (List.is_empty (HC.prefix_elements ~limit:100 ~consts [ s ]));
  let h = v "hpre" T_int.SInt in
  let cap = HC.prefix_elements ~limit:100 ~consts:[ int 0 ] [ s; h ] in
  check "capture: a parameter named like the binder stays free"
    (List.length cap = 1
    && List.for_all cap ~f:(fun phi ->
        valid (Formula.mk_iff phi (intended (var s) (var h) (int 0)))))

let () =
  let x = v "x" T_int.SInt in
  let phis =
    [
      Formula.eq (var x) (int 3);
      Formula.leq (int (-1)) (var x);
      Formula.eq (var x) (int 7);
      Formula.lt (int 0) (T_int.mk_add (var x) (int 3));
    ]
  in
  let lits n = List.map (HC.int_literals ~n phis) ~f:T_int.let_int in
  check "literals: each once, smallest in absolute value first"
    (List.equal Z.equal (lits 10) (List.map [ 0; -1; 3; 7 ] ~f:Z.of_int));
  check "literals: at most n" (List.length (lits 2) = 2)

(* [HoudiniCandidates.prefix_difference_elements]: over [s; t; u] (three
   integer sequences) and one constant, each sequence is bounded by the
   difference of the lengths of the other two, in both orders: 3 * 2 atoms,
   each equivalent to [forall i. 0 <= i < len a - len b => s[i] = c], never
   with [s] among [a], [b]; two sequences give none (no pair apart from [s]) *)
let () =
  let s = v "s" iseq and t = v "t" iseq and u = v "u" iseq in
  let a = v "a" T_int.SInt in
  let ps = [ s; t; u; a ] in
  let pset = Set.Poly.of_list (List.map ps ~f:fst) in
  let len w = T_seq.mk_len T_int.SInt (var w) in
  let diff p q = T_int.mk_sub (len p) (len q) in
  let consts = [ int 0 ] in
  let pd = HC.prefix_difference_elements ~limit:100 ~consts ps in
  check "difference: count 3 sequences x 2 ordered pairs" (List.length pd = 6);
  check "difference: each a universal over the parameters only"
    (List.for_all pd ~f:(fun phi ->
         Formula.is_forall phi && Set.is_subset (Formula.tvs_of phi) ~of_:pset));
  let expected =
    [
      intended (var s) (diff t u) (int 0);
      intended (var s) (diff u t) (int 0);
      intended (var t) (diff s u) (int 0);
      intended (var t) (diff u s) (int 0);
      intended (var u) (diff s t) (int 0);
      intended (var u) (diff t s) (int 0);
    ]
  in
  check "difference: each equivalent to its intended form, in order"
    (List.length expected = List.length pd
    && List.for_all2_exn pd expected ~f:(fun p e -> valid (Formula.mk_iff p e)));
  check "difference: the limit bounds it"
    (List.length (HC.prefix_difference_elements ~limit:4 ~consts ps) = 4);
  check "difference: limit 0 gives none"
    (List.is_empty (HC.prefix_difference_elements ~limit:0 ~consts ps));
  check "difference: no constant gives none"
    (List.is_empty (HC.prefix_difference_elements ~limit:100 ~consts:[] ps));
  check "difference: two sequences give none"
    (List.is_empty (HC.prefix_difference_elements ~limit:100 ~consts [ s; t; a ]));
  let h = v "hpdf" T_int.SInt in
  let ph = [ s; t; u; h ] in
  let pdh = HC.prefix_difference_elements ~limit:100 ~consts ph in
  check "difference: a parameter named like the binder is not captured"
    (List.length pdh = 6
    && List.for_all2_exn pdh expected ~f:(fun p e -> valid (Formula.mk_iff p e)))

let () =
  printf "houdini_prefix: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
