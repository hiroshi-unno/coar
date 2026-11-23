(* With [zero_unknown.pins.scalars (Point_pin binder_free_chain_bound)], does the point
 * pin's binder-free relaxation count its integer instances along a chain of
 * nested universals, so that one-variable blocks no longer multiply?
 *
 * The piece [exists x1. (x1 y >= z /\ exists x2. (10 x2 y >= z /\ exists x3.
 * (100 x3 y >= z /\ exists x4. 1000 x4 y >= z)))] has nine integer
 * candidates (0 and the coefficients with their negations); its negation's
 * four universals, separated by disjunctions so that no normal form merges
 * them, pass the per-block bound (9 instances each) and multiply to 6561
 * instances of the innermost off; on, the second block would bring the
 * product past 64 and is instantiated once at fresh variables, and so is
 * every block below it.  Both
 * relaxations are quantifier-free and the one with the switch is at most a
 * hundredth of the other.  No solver.
 *
 * Build and run with
 *   dune build test/binder_free_chain.exe && ./_build/default/test/binder_free_chain.exe *)

open Core
open Ast
open Ast.LogicOld
module SP = PCSatCommon.ScalarPin

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let iv n = Term.mk_var (Ident.Tvar n) T_int.SInt

let piece =
  let xs = [ ("x1", 1); ("x2", 10); ("x3", 100); ("x4", 1000) ] in
  let atom (x, c) =
    Formula.geq
      (T_int.mk_mul (T_int.mk_mul (T_int.mk_int (Z.of_int c)) (iv x)) (iv "y"))
      (iv "z")
  in
  List.fold_right xs ~init:(Formula.mk_true ()) ~f:(fun ((x, _) as xc) acc ->
      Formula.mk_exists
        [ (Ident.Tvar x, T_int.SInt) ]
        (Formula.and_of [ atom xc; acc ]))

let () =
  if Option.is_some (Sys.getenv "DEBUG_BFC") then (
    let neg =
      Formula.nnf_of @@ Formula.mk_neg
      @@ Ast.Evaluator.elim_onepoint_and_split_binders piece
    in
    printf "piece %s\nneg %s\n" (Formula.str_of piece) (Formula.str_of neg);
    match SP.binder_free_relaxation piece with
    | Some r -> printf "relax %s\n" (Formula.str_of r)
    | None -> ())

let size_with on =
  SP.binder_free_chain_bound := on;
  let r = SP.binder_free_relaxation piece in
  SP.binder_free_chain_bound := false;
  Option.map r ~f:Formula.ast_size

let () =
  let off = size_with false and on = size_with true in
  printf "     sizes: off %s, on %s\n"
    (Option.value_map off ~default:"none" ~f:Int.to_string)
    (Option.value_map on ~default:"none" ~f:Int.to_string);
  check "off: a quantifier-free relaxation" (Option.is_some off);
  check "on: a quantifier-free relaxation" (Option.is_some on);
  check "on: smaller than off"
    (match (off, on) with Some a, Some b -> b < a | _ -> false);
  check "on: at most a hundredth of off"
    (match (off, on) with Some a, Some b -> 100 * b <= a | _ -> false);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
