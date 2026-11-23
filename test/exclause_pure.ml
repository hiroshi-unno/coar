(* Is an example clause left with no atom decided, never turned into a refutation by default?
 *
 * `ExClause.make ps ns phi` builds the example a clause instance gives: the atoms `ps`, `ns` and
 * the pure part `phi`.  When the evaluator cannot decide `phi` (a quantifier, a parameter, an open
 * term), the atoms carry the guard `not phi` instead.  With NO atom left there is nothing to carry
 * the guard, and the guarded form is the empty clause -- an unconditional refutation, whatever
 * `phi` says.  A counterexample to a clause whose predicate applications all disappear under the
 * model (every relation in it a universal the model assigns) reaches exactly that point; it used to
 * stop the run on an assertion.
 *
 * The contract pinned here: with no atom, the empty clause is returned only when the `discharge`
 * callback says `not phi` is VALID (so `phi` fails in every model); `phi` valid, undecided, or no
 * callback at all gives no example.  A clause that still has an atom keeps its guarded form.
 *
 * Build and run with
 *   dune build test/exclause_pure.exe && ./_build/default/test/exclause_pure.exe *)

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
let tx = Term.mk_var x T_int.SInt
let ty = Term.mk_var y T_int.SInt
let zero = T_int.mk_int Z.zero

(* closed and valid: exists x. x > 0 *)
let valid_closed = Formula.mk_exists [ (x, T_int.SInt) ] (Formula.gt tx zero)

(* closed and false: exists x. x > x *)
let false_closed = Formula.mk_exists [ (x, T_int.SInt) ] (Formula.gt tx tx)

(* with a parameter: y > 0 \/ exists x. x > y *)
let with_param =
  Formula.mk_or (Formula.gt ty zero)
    (Formula.mk_exists [ (x, T_int.SInt) ] (Formula.gt tx ty))

let empty = Set.Poly.empty
let calls = ref 0

let answering a =
 fun _ ->
  incr calls;
  a

let make ?discharge ps phi = ExClause.make ?discharge Map.Poly.empty ps empty phi

let is_refutation = function Some cl -> ExClause.is_false cl | None -> false

let () =
  print_endline "=== no atom, closed pure part the evaluator cannot decide";
  calls := 0;
  let r = make ~discharge:(answering `Sat) empty false_closed in
  check "not phi valid: the empty clause (a refutation)" (is_refutation r);
  check "the decision was asked (the fallback path was reached)" (!calls = 1);
  check "not phi unsatisfiable (phi valid): no example"
    (Option.is_none (make ~discharge:(answering `Unsat) empty valid_closed));
  check "undecided: no example, never the empty clause"
    (Option.is_none (make ~discharge:(answering `Unknown) empty false_closed));
  check "no callback: no example, and no exception"
    (Option.is_none (make empty false_closed));

  print_endline "=== no atom, a parameter left in the pure part";
  check "no callback: no example"
    (Option.is_none (make empty with_param));
  check "not phi valid: the empty clause"
    (is_refutation (make ~discharge:(answering `Sat) empty with_param));
  check "undecided: no example"
    (Option.is_none (make ~discharge:(answering `Unknown) empty with_param));

  print_endline "=== an atom left: the guarded form, unchanged";
  let p = Atom.mk_pvar_app (Ident.Pvar "P") [ T_int.SInt ] [ ty ] in
  (match make (Set.Poly.singleton p) with_param with
  | Some cl ->
      check "one positive atom, no negative" (Set.length cl.positive = 1 && Set.is_empty cl.negative);
      check "the atom is guarded (not discharged)"
        (Set.for_all cl.positive ~f:(fun a ->
             let _, cond, _ = ExAtom.to_old_formula_and_cond a in
             not (Formula.is_true cond)))
  | None -> check "an atom left gives an example" false);

  printf "\n%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
