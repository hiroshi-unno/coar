(* Does the sat-side solution checker refuse to pass a constraint that some model of the
 * background theory falsifies, and refuse to fail one that every model satisfies?
 *
 * [WitnessChecker.check_sat_solution] substitutes a solution into each constraint and asks Z3
 * whether the negation has a model.  A solution is correct only if every constraint is valid in
 * EVERY model of the theory, including the values it leaves open: [div x 0], [mod x 0],
 * [x / 0.0] and a sequence read out of range ([seq.nth]) are total functions whose values the
 * theory does not fix.  Each constraint below is checked alone, with the empty solution (the
 * substitution step is the identity, so what is exercised is the simplifier and the query), and
 * the report is classified as passed, failed or unchecked:
 *
 *   - "wrong" constraints are invalid in some model and must NOT be passed: one correct on all
 *     but one value, one valid over the integers but not over the reals, one whose truth depends
 *     on the open value of a division by zero or an out-of-range read, a ground one of the same
 *     kind (which a constant folder could decide by fixing the open value), and one stated with
 *     the wrong rounding mode;
 *   - "right" constraints are valid in every model and must NOT be failed: the same open value
 *     compared with itself, an out-of-range read compared with itself, and truncating division
 *     with its own rounding.
 *
 * Build and run from the repository root with
 *   dune build test/sat_check_adversarial.exe && ./_build/default/test/sat_check_adversarial.exe *)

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

let si = T_seq.SSeq T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let real n = T_real.mk_real (Q.of_int n)
let v name srt = (Ident.Tvar name, srt)
let var (x, srt) = Term.mk_var x srt
let x = v "x" T_int.SInt
let y = v "y" T_int.SInt
let r = v "r" T_real.SReal
let s = v "s" si
let ediv = T_int.mk_div Value.Euclidean
let tdiv = T_int.mk_div Value.Truncated
let erem = T_int.mk_rem Value.Euclidean
let ratom a = Formula.mk_atom a

(* 8-bit vectors: SMT-LIB fixes division by zero ([bvudiv x 0] is all ones,
   [bvurem x 0] is [x], and the signed forms follow from them), so these values
   are not open and a constraint stating them is valid *)
let b8 = Some 8
let bv n = T_bv.mk_bvnum ~size:b8 (Z.of_int n)
let bvx = v "bx" (T_bv.SBV b8)
let udiv = T_bv.mk_bvdiv ~size:b8 ~signed:(Some false)
let sdiv = T_bv.mk_bvdiv ~size:b8 ~signed:(Some true)
let urem = T_bv.mk_bvrem ~size:b8 ~signed:(Some false)
let srem = T_bv.mk_bvrem ~size:b8 ~signed:(Some true)
let smod = T_bv.mk_bvsmod ~size:b8

(* (name, free variables, constraint) *)
let wrong =
  [
    ("x >= 0 => x > 0 (fails at one value)", [ x ],
     Formula.mk_imply (Formula.geq (var x) (int 0)) (Formula.gt (var x) (int 0)));
    ("real r > 0 => r >= 1 (valid only over Int)", [ r ],
     Formula.mk_imply
       (ratom (T_real.mk_rgt (var r) (real 0)))
       (ratom (T_real.mk_rgeq (var r) (real 1))));
    ("x div 0 = 0", [ x ], Formula.eq (ediv (var x) (int 0)) (int 0));
    ("5 div 0 = 0 (ground)", [], Formula.eq (ediv (int 5) (int 0)) (int 0));
    ("5 div 0 = 5 div 0 + 0 => 5 div 0 = 1 (ground)", [],
     Formula.eq (ediv (int 5) (int 0)) (int 1));
    ("5 mod 0 = 5 (ground)", [], Formula.eq (erem (int 5) (int 0)) (int 5));
    ("x mod 0 = x", [ x ], Formula.eq (erem (var x) (int 0)) (var x));
    ("x div 0 = y div 0", [ x; y ],
     Formula.eq (ediv (var x) (int 0)) (ediv (var y) (int 0)));
    ("1.0 / 0.0 = 0.0 (ground)", [],
     Formula.eq (T_real.mk_rdiv (real 1) (real 0)) (real 0));
    ("r / 0.0 = 0.0", [ r ], Formula.eq (T_real.mk_rdiv (var r) (real 0)) (real 0));
    ("nth empty 0 = 0 (ground)", [],
     Formula.eq (T_seq.mk_nth T_int.SInt (T_seq.mk_empty T_int.SInt) (int 0)) (int 0));
    ("nth [1] 5 = 0 (ground)", [],
     Formula.eq
       (T_seq.mk_nth T_int.SInt (T_seq.mk_unit T_int.SInt (int 1)) (int 5))
       (int 0));
    ("nth s (len s) = 0", [ s ],
     Formula.eq
       (T_seq.mk_nth T_int.SInt (var s) (T_seq.mk_len T_int.SInt (var s)))
       (int 0));
    ("nth [1] 5 = nth [2] 5 (ground)", [],
     Formula.eq
       (T_seq.mk_nth T_int.SInt (T_seq.mk_unit T_int.SInt (int 1)) (int 5))
       (T_seq.mk_nth T_int.SInt (T_seq.mk_unit T_int.SInt (int 2)) (int 5)));
    ("-7 tdiv 2 = -4 (Euclidean value, truncating mode)", [],
     Formula.eq (tdiv (int (-7)) (int 2)) (int (-4)));
    ("x = -7 => x tdiv 2 = -4", [ x ],
     Formula.mk_imply
       (Formula.eq (var x) (int (-7)))
       (Formula.eq (tdiv (var x) (int 2)) (int (-4))));
    ("bvudiv 5 0 = 0 (ground)", [], Formula.eq (udiv (bv 5) (bv 0)) (bv 0));
    ("bvsdiv -5 0 = -1 (ground; it is 1)", [],
     Formula.eq (sdiv (bv 251) (bv 0)) (bv 255));
    ("bvurem bx 0 = 0", [ bvx ], Formula.eq (urem (var bvx) (bv 0)) (bv 0));
  ]

let right =
  [
    ("x div 0 = x div 0", [ x ], Formula.eq (ediv (var x) (int 0)) (ediv (var x) (int 0)));
    ("x = y => x div 0 = y div 0", [ x; y ],
     Formula.mk_imply
       (Formula.eq (var x) (var y))
       (Formula.eq (ediv (var x) (int 0)) (ediv (var y) (int 0))));
    ("5 div 0 = 5 div 0 (ground)", [],
     Formula.eq (ediv (int 5) (int 0)) (ediv (int 5) (int 0)));
    ("nth [1] 5 = nth [1] 5 (ground)", [],
     Formula.eq
       (T_seq.mk_nth T_int.SInt (T_seq.mk_unit T_int.SInt (int 1)) (int 5))
       (T_seq.mk_nth T_int.SInt (T_seq.mk_unit T_int.SInt (int 1)) (int 5)));
    ("real r > 0 => r >= 0", [ r ],
     Formula.mk_imply
       (ratom (T_real.mk_rgt (var r) (real 0)))
       (ratom (T_real.mk_rgeq (var r) (real 0))));
    ("-7 tdiv 2 = -3 (ground)", [], Formula.eq (tdiv (int (-7)) (int 2)) (int (-3)));
    ("x = -7 => x tdiv 2 = -3", [ x ],
     Formula.mk_imply
       (Formula.eq (var x) (int (-7)))
       (Formula.eq (tdiv (var x) (int 2)) (int (-3))));
    ("x = -7 => x div 2 = -4", [ x ],
     Formula.mk_imply
       (Formula.eq (var x) (int (-7)))
       (Formula.eq (ediv (var x) (int 2)) (int (-4))));
    ("bvudiv bx 0 = 255", [ bvx ], Formula.eq (udiv (var bvx) (bv 0)) (bv 255));
    ("bvudiv 5 0 = 255 (ground)", [], Formula.eq (udiv (bv 5) (bv 0)) (bv 255));
    ("bvurem bx 0 = bx", [ bvx ], Formula.eq (urem (var bvx) (bv 0)) (var bvx));
    ("bvurem 5 0 = 5 (ground)", [], Formula.eq (urem (bv 5) (bv 0)) (bv 5));
    ("bvsdiv 5 0 = -1 (ground)", [], Formula.eq (sdiv (bv 5) (bv 0)) (bv 255));
    ("bvsdiv -5 0 = 1 (ground)", [], Formula.eq (sdiv (bv 251) (bv 0)) (bv 1));
    ("bvsrem -5 0 = -5 (ground)", [], Formula.eq (srem (bv 251) (bv 0)) (bv 251));
    ("bvsmod -5 0 = -5 (ground)", [], Formula.eq (smod (bv 251) (bv 0)) (bv 251));
    ("bvsdiv bx 0 = (bx <s 0 ? 1 : -1)", [ bvx ],
     Formula.eq (sdiv (var bvx) (bv 0))
       (T_bool.ifte
          (Formula.mk_atom (T_bv.mk_bvlt ~size:b8 ~signed:(Some true) (var bvx) (bv 0)))
          (bv 1) (bv 255)));
  ]

let report id (_, vars, phi) =
  let pcsp =
    PCSP.Problem.of_old_formulas
      (Set.Poly.singleton (Map.Poly.of_alist_exn vars, phi))
  in
  let r =
    PCSat.WitnessChecker.check_sat_solution ~id:(Some id) pcsp Map.Poly.empty
  in
  ( r.passed,
    List.length r.failed,
    List.sum (module Int) r.unchecked ~f:snd,
    PCSat.WitnessChecker.str_of_report "sat" r )

(* Through the substitution: an unknown [P] with a candidate solution.
   [(name, sort of P's argument, clauses as (free variables, formula), the
   solution's parameter, its body, whether the solution is right)].  The
   capture cases bind the name of the clause's variable inside the solution, so
   a substitution that captured it would read [forall y. y = y] (valid) where
   the clause means [forall y. y = x] at [x := y] (invalid), or conversely. *)
let p = Ident.Pvar "P"
let papp srt t = Formula.mk_atom (Atom.mk_pvar_app p [ srt ] [ t ])
let z = v "z" T_int.SInt

let solved =
  [
    ( "P := x >= 0, correct on two clauses, wrong on the third",
      T_int.SInt,
      [ ([ x ], Formula.mk_imply (Formula.eq (var x) (int 0)) (papp T_int.SInt (var x)));
        ([ x ], Formula.mk_imply (papp T_int.SInt (var x)) (Formula.geq (var x) (int (-1))));
        ([ x ], Formula.mk_imply (papp T_int.SInt (var x)) (Formula.leq (var x) (int 100))) ],
      x, Formula.geq (var x) (int 0), false );
    ( "P := r <= 0 \\/ r >= 1 over Real (right only over Int)",
      T_real.SReal,
      [ ([ r ], papp T_real.SReal (var r)) ],
      r,
      Formula.or_of
        [ ratom (T_real.mk_rleq (var r) (real 0)); ratom (T_real.mk_rgeq (var r) (real 1)) ],
      false );
    ( "P := forall y. y = x, clause P(y) (capture would make it valid)",
      T_int.SInt,
      [ ([ y ], papp T_int.SInt (var y)) ],
      x, Formula.mk_forall [ y ] (Formula.eq (var y) (var x)), false );
    ( "P := exists y. y != x, clause P(y) (capture would make it invalid)",
      T_int.SInt,
      [ ([ y ], papp T_int.SInt (var y)) ],
      x, Formula.mk_exists [ y ] (Formula.neq (var y) (var x)), true );
    (* a solution with a free term variable [z] (no closed answer), put into a
       constraint whose own universal variable is also called [z] *)
    ( "P := x = z with z free, clause P(z)",
      T_int.SInt,
      [ ([ z ], papp T_int.SInt (var z)) ],
      x, Formula.eq (var x) (var z), false );
    ( "P := x div 0 = z div 0 with z free, clause P(z)",
      T_int.SInt,
      [ ([ z ], papp T_int.SInt (var z)) ],
      x, Formula.eq (ediv (var x) (int 0)) (ediv (var z) (int 0)), false );
  ]

let report_solved id (_, srt, clauses, (px, _), body, _) =
  let senv = Map.Poly.singleton (Ident.pvar_to_tvar p) (Logic.ExtTerm.of_old_sort (Sort.mk_arrow srt T_bool.SBool)) in
  let pcsp =
    PCSP.Problem.of_old_formulas ~params:(PCSP.Params.make senv)
      (Set.Poly.of_list
         (List.map clauses ~f:(fun (vars, phi) -> (Map.Poly.of_alist_exn vars, phi))))
  in
  let sol =
    Map.Poly.singleton (Ident.pvar_to_tvar p)
      (Logic.ExtTerm.mk_lambda
         [ (px, Logic.ExtTerm.of_old_sort srt) ]
         (Logic.ExtTerm.of_old_formula body))
  in
  let r = PCSat.WitnessChecker.check_sat_solution ~id:(Some id) pcsp sol in
  ( r.passed,
    List.length r.failed,
    List.sum (module Int) r.unchecked ~f:snd,
    PCSat.WitnessChecker.str_of_report "sat" r )

let () =
  List.iteri solved ~f:(fun i ((name, _, clauses, _, _, right) as c) ->
      let p, f, u, str = report_solved (300 + i) c in
      printf "  [%s] %s: passed %d failed %d unchecked %d\n"
        (if right then "right" else "wrong") name p f u;
      if right then (
        if f > 0 then printf "%s\n" str;
        check ("not failed: " ^ name) (f = 0))
      else (
        if u > 0 then printf "%s\n" str;
        check ("not passed: " ^ name) (p < List.length clauses)));
  List.iteri wrong ~f:(fun i ((name, _, _) as c) ->
      let p, f, u, str = report (100 + i) c in
      printf "  [wrong] %s: passed %d failed %d unchecked %d\n" name p f u;
      if p > 0 || u > 0 then printf "%s\n" str;
      check ("not passed: " ^ name) (p = 0));
  List.iteri right ~f:(fun i ((name, _, _) as c) ->
      let p, f, u, str = report (200 + i) c in
      printf "  [right] %s: passed %d failed %d unchecked %d\n" name p f u;
      if f > 0 then printf "%s\n" str;
      check ("not failed: " ^ name) (f = 0));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
