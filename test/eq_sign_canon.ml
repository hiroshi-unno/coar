(* Does [ExAtom.canon_eq_signs] merge the two spellings of one equation, and only those?
 *
 * An example atom is normalised before its parameters get their canonical names, so the sign the
 * normaliser gives an equation [a - b = 0] or [b - a = 0] follows the fresh names one derivation
 * happened to draw.  Two derivations of the same example then reach the example set as two
 * values.  Where a recursive clause adds one equation per step -- a list membership test whose
 * result is [(= x e) \/ z] -- every step doubles the spellings, and the example set grew
 * geometrically.  [canon_eq_signs] fixes each equation's sign from the names the atom has after
 * the renaming.  What must hold:
 *   - the two spellings of an equation become one value, in the guard AND inside an argument
 *     (a Boolean argument embeds a formula, which is where the membership test puts it);
 *   - the same for a disequation;
 *   - it is idempotent;
 *   - it preserves meaning: the guard evaluates alike before and after at every point tried;
 *   - different constraints stay different ([x - y = 0] is not [x + y = 0]);
 *   - an atom that is not an integer equation is left as it is.
 *
 * No benchmark can state this: the spellings arise from fresh names inside the resolver, and
 * the printed trace already shows them renamed, so the atoms are built here.
 *
 * Build and run with
 *   dune build test/eq_sign_canon.exe && ./_build/default/test/eq_sign_canon.exe *)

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

let x = Ident.Tvar "x"
let y = Ident.Tvar "y"
let e = Ident.Tvar "e"
let tv n = Term.mk_var n T_int.SInt
let pvar = Ident.Pvar "SF"
let sorts = [ T_int.SInt; T_bool.SBool ]
let params = Map.Poly.of_alist_exn [ (x, T_int.SInt); (e, T_int.SInt) ]

(* an atom as the resolver stores it: a guard, and an argument embedding a formula; both go
   through [ExAtom.normalize] first, which is what [normalize_params] does before renaming *)
let atom ~guard ~arg =
  ExAtom.normalize
  @@ ExAtom.PPApp ((params, guard), ((pvar, sorts), [ tv e; T_bool.of_formula arg ]))

(* compared as strings: an atom holds a [Map.Poly], whose comparator is a closure, so
   [Stdlib.( = )] on one raises *)
let s = ExAtom.str_of
let canon = ExAtom.canon_eq_signs

let guard_of = function
  | ExAtom.PPApp ((_, g), _) -> g
  | ExAtom.FCon (_, g) -> g
  | ExAtom.PApp _ -> Formula.mk_true ()

let () =
  let t = Formula.mk_true () in
  let a1 = atom ~guard:t ~arg:(Formula.eq (tv x) (tv e)) in
  let a2 = atom ~guard:t ~arg:(Formula.eq (tv e) (tv x)) in
  if String.(s a1 = s a2) then
    printf "note the normaliser already spells [x = e] and [e = x] alike: %s\n" (s a1);
  check "an equation inside an argument: both spellings become one value"
    String.(s (canon a1) = s (canon a2));

  let g1 = atom ~guard:(Formula.eq (tv x) (tv y)) ~arg:t in
  let g2 = atom ~guard:(Formula.eq (tv y) (tv x)) ~arg:t in
  check "an equation in the guard: both spellings become one value"
    String.(s (canon g1) = s (canon g2));

  let n1 = atom ~guard:(Formula.neq (tv x) (tv y)) ~arg:t in
  let n2 = atom ~guard:(Formula.neq (tv y) (tv x)) ~arg:t in
  check "a disequation: both spellings become one value"
    String.(s (canon n1) = s (canon n2));

  (* the membership shape: a disjunction of equations, each oriented either way *)
  let m1 =
    atom ~guard:t
      ~arg:(Formula.or_of [ Formula.eq (tv x) (tv e); Formula.eq (tv e) (tv y) ])
  in
  let m2 =
    atom ~guard:t
      ~arg:(Formula.or_of [ Formula.eq (tv e) (tv x); Formula.eq (tv y) (tv e) ])
  in
  check "a disjunction of equations: every sign choice becomes one value"
    String.(s (canon m1) = s (canon m2));

  check "idempotent"
    (List.for_all [ a1; g1; n1; m1 ] ~f:(fun a ->
         String.(s (canon (canon a)) = s (canon a))));

  let d1 = atom ~guard:(Formula.eq (tv x) (tv y)) ~arg:t in
  let d2 =
    atom ~guard:(Formula.eq (T_int.mk_add (tv x) (tv y)) (T_int.zero ())) ~arg:t
  in
  check "different constraints stay different"
    String.(s (canon d1) <> s (canon d2));

  let l = atom ~guard:(Formula.leq (tv x) (tv y)) ~arg:t in
  check "an inequality is left as it is" String.(s (canon l) = s l);

  (* meaning: evaluate each guard before and after at a grid of points *)
  let agree a =
    let g = guard_of a and g' = guard_of (canon a) in
    List.for_all [ -2; 0; 1; 3 ] ~f:(fun vx ->
        List.for_all [ -2; 0; 1; 3 ] ~f:(fun vy ->
            let sub =
              Map.Poly.of_alist_exn
                [ (x, T_int.from_int vx); (y, T_int.from_int vy) ]
            in
            Bool.equal
              (Evaluator.eval (Formula.subst sub g))
              (Evaluator.eval (Formula.subst sub g'))))
  in
  check "meaning preserved in the guard at every point tried"
    (List.for_all [ g1; g2; n1; n2; d1; d2; l ] ~f:agree);

  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
