(* Does MuVal's certificate check refuse to pass an invariant whose free variable is not one of
 * its predicate's parameters?
 *
 * [MuVal.Certificate.check] substitutes each invariant (a formula over its predicate's
 * parameters) for that predicate's applications in every body and in the query, and asks Z3
 * whether each obligation is valid.  Validity reads a free variable as universally quantified
 * over the whole obligation, so a name that is not a parameter is shared between the invariants
 * of one obligation and with the variables of the body it is substituted into.  An invariant is
 * printed over its parameters only; a name outside them has no meaning a consumer could give it
 * (a program variable of that name, or "any value", both make the claim false below), so the
 * check must not report such an assignment as inductive.
 *
 * The problem is [P(x) =nu x <= 1] with the query [P(0) \/ P(1)]:
 *   - "open" is [P := (x = 0 /\ y >= 0) \/ (x = 1 /\ y < 0)], [y] free: every obligation is valid
 *     with [y] universally read, so a check that does not look at free variables passes it,
 *     although with [y] standing for any value the invariant is [false] and the query fails;
 *   - "open, named like a parameter elsewhere" is the same with [Q(y) =nu Q(y)] added, so [y] is
 *     also a parameter of another predicate;
 *   - "right" is [P := x = 0 \/ x = 1], closed: it must pass;
 *   - "wrong" is [P := x = 2], closed: the query fails, so it must not pass.
 *
 * Build and run from the repository root with
 *   dune build test/muval_certificate_check.exe && ./_build/default/test/muval_certificate_check.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let report name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let int n = T_int.mk_int (Z.of_int n)
let tx = Term.mk_var (Ident.Tvar "x") T_int.SInt
let ty = Term.mk_var (Ident.Tvar "y") T_int.SInt
let p_name = Ident.Pvar "P"
let q_name = Ident.Pvar "Q"
let app p t = Formula.mk_atom (Atom.mk_pvar_app p [ T_int.SInt ] [ t ])

let p =
  MuCLP.Pred.make Predicate.Nu p_name [ (Ident.Tvar "x", T_int.SInt) ]
    (Formula.leq tx (int 1))

let q = MuCLP.Pred.make Predicate.Nu q_name [ (Ident.Tvar "y", T_int.SInt) ] (app q_name ty)
let query = Formula.mk_or (app p_name (int 0)) (app p_name (int 1))

let open_inv =
  Formula.mk_or
    (Formula.mk_and (Formula.eq tx (int 0)) (Formula.geq ty (int 0)))
    (Formula.mk_and (Formula.eq tx (int 1)) (Formula.lt ty (int 0)))

let passes preds invs =
  match MuVal.Certificate.check ~id:None (MuCLP.Problem.make preds query) invs with
  | Ok () -> true
  | Error _ -> false

let () =
  report "open invariant (free y) is not passed" (not (passes [ p ] [ (p, open_inv) ]));
  report "open invariant (free y, a parameter of Q) is not passed"
    (not (passes [ p; q ] [ (p, open_inv); (q, Formula.mk_true ()) ]));
  report "right closed invariant is passed"
    (passes [ p ] [ (p, Formula.mk_or (Formula.eq tx (int 0)) (Formula.eq tx (int 1))) ]);
  report "wrong closed invariant is not passed" (not (passes [ p ] [ (p, Formula.eq tx (int 2)) ]));
  printf "%d ok, %d FAIL\n" !ok !bad;
  if !bad > 0 then exit 1
