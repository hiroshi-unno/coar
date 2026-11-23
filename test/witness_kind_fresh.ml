(* Do the fresh output copies in FN/Uniq witness checks avoid parameter names?

   The checker compares [phi(x,y)] with a renamed copy [phi(x,y2)].  The old
   spelling [name(y) ^ "#2"] can already be the name of x.  This relation is
   non-functional only at x=1, while substituting the colliding x for y2 makes
   the second copy false there and hides the counterexample.

   Build and run with
     dune build test/witness_kind_fresh.exe &&
     ./_build/default/test/witness_kind_fresh.exe *)

open Core
open Ast
open Ast.LogicOld

let x = Ident.Tvar "y#2"
let y = Ident.Tvar "y"
let pv = Ident.Tvar "P"
let vint v = Term.mk_var v T_int.SInt
let int n = T_int.mk_int (Z.of_int n)

let relation =
  Formula.or_of
    [
      Formula.eq (vint y) (int 0);
      Formula.and_of
        [ Formula.eq (vint x) (int 1); Formula.eq (vint y) (int 2) ];
    ]

let solution =
  Logic.ExtTerm.mk_lambda
    [ (x, Logic.IntTerm.SInt); (y, Logic.IntTerm.SInt) ]
    (Logic.ExtTerm.of_old_formula relation)

let senv =
  Map.Poly.singleton pv
    (Logic.Sort.mk_fun
       [ Logic.ExtTerm.SInt; Logic.ExtTerm.SInt; Logic.ExtTerm.SBool ])

let check name kind expected_passed =
  let pcsp =
    PCSP.Problem.of_clauses
      ~params:(PCSP.Params.make ~kind_map:(Map.Poly.singleton pv kind) senv)
      Set.Poly.empty
  in
  let r =
    PCSat.WitnessChecker.check_kind_constraints ~id:None pcsp
      (Map.Poly.singleton pv solution)
      PCSat.WitnessChecker.empty
  in
  printf "%s: %s\n" name (PCSat.WitnessChecker.str_of_report "kind" r);
  if List.length r.failed <> 1 || r.passed <> expected_passed then (
    eprintf "expected %s to reject the non-functional relation once\n" name;
    exit 1)

let () =
  check "FN" Kind.FN 1;
  check "Uniq" (Kind.Uniq (1, Kind.Declared)) 0
