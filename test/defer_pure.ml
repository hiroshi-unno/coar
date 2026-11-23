(* Does the predicate eliminator's deferral of a large pure clause's validity
 * question ([PvarEliminator.DeferPure], switched by
 * [preprocessor.elimination.questions.defer_pure_min_disjuncts]) ask exactly the
 * questions it should?
 *
 * A clause with no predicate application whose question has at least the
 * threshold's number of disjuncts is answered "unknown" without a question,
 * which keeps the clause whole; below the threshold, with the switch off, and
 * for a clause with a predicate application, the question is asked as before.
 * At the last simplification of an elimination round the deferral is off when
 * an unknown remains, so the deferred clause is asked there, once.  Checked
 * with [ClauseOld.simplify] and a counting stand-in for the solver's check.
 *
 * Build and run with
 *   dune build test/defer_pure.exe && ./_build/default/test/defer_pure.exe *)

open Core
open Ast
open Ast.LogicOld
module DP = Preprocessing.PvarEliminator.DeferPure

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let vi n = Term.mk_var (Ident.Tvar n) T_int.SInt

(* x0 > 0 \/ x1 > 1 \/ ... : n distinct disjuncts over distinct variables *)
let pure_phi ?(prefix = "x") n =
  Formula.or_of
  @@ List.init n ~f:(fun i ->
      Formula.mk_atom
        (T_int.mk_gt (vi (sprintf "%s%d" prefix i)) (T_int.mk_int (Z.of_int i))))

let pure n : ClauseOld.t =
  (Map.Poly.empty, Set.Poly.empty, Set.Poly.empty, pure_phi n)

let papp = Atom.mk_pvar_app (Ident.Pvar "P") [ T_int.SInt ] [ vi "y" ]

let with_atom n : ClauseOld.t =
  ( Map.Poly.empty,
    Set.Poly.singleton papp,
    Set.Poly.empty,
    pure_phi ~prefix:"z" n )

let unknowns = Set.Poly.singleton (Ident.Tvar "P")

(* run [ClauseOld.simplify] on [cl] through the deferral, with a stand-in check
   answering [answer]; return the number of questions asked and the result *)
let run ?(defer = true) ~min_disjuncts ~answer cl =
  let asks = ref 0 and deferred = ref 0 in
  let check_valid _ =
    incr asks;
    answer
  in
  let check_valid =
    DP.wrap ~min_disjuncts ~defer
      ~on_defer:(fun _ -> incr deferred)
      check_valid cl
  in
  let r = ClauseOld.simplify unknowns check_valid cl in
  (!asks, !deferred, r)

let disjuncts = function
  | Some (_, _, _, phi) -> Set.length (Formula.disjuncts_of phi)
  | None -> -1

let () =
  (* above the threshold: not asked, deferred once, kept whole *)
  let asks, deferred, r = run ~min_disjuncts:(Some 5) ~answer:`Valid (pure 6) in
  check "pure clause of 6 disjuncts, threshold 5: not asked" (asks = 0);
  check "  ... deferred once" (deferred = 1);
  check "  ... kept with its 6 disjuncts" (disjuncts r = 6);
  (* exactly at the threshold: deferred *)
  let asks, _, _ = run ~min_disjuncts:(Some 6) ~answer:`Valid (pure 6) in
  check "pure clause of 6 disjuncts, threshold 6: not asked" (asks = 0);
  (* below the threshold: asked as before, and the answer applies *)
  let asks, deferred, r = run ~min_disjuncts:(Some 5) ~answer:`Valid (pure 3) in
  check "pure clause of 3 disjuncts, threshold 5: asked once" (asks = 1);
  check "  ... not deferred" (deferred = 0);
  check "  ... dropped on valid" (Option.is_none r);
  (* the switch off: asked *)
  let asks, deferred, _ = run ~min_disjuncts:None ~answer:`Unknown (pure 6) in
  check "switch off: a pure clause of 6 disjuncts is asked"
    (asks = 1 && deferred = 0);
  let asks, _, _ =
    run ~defer:false ~min_disjuncts:None ~answer:`Unknown (pure 6)
  in
  check "switch off, defer off: asked" (asks = 1);
  (* a clause with a predicate application: never deferred *)
  let asks, deferred, _ =
    run ~min_disjuncts:(Some 5) ~answer:`Unknown (with_atom 6)
  in
  check "clause with a predicate application: asked" (asks = 1 && deferred = 0);
  (* [unknowns_remain] *)
  check "no unknown in a set of pure clauses"
    (not (DP.unknowns_remain unknowns (Set.Poly.of_list [ pure 6; pure 3 ])));
  check "an unknown in a set with an applied predicate"
    (DP.unknowns_remain unknowns (Set.Poly.of_list [ pure 6; with_atom 2 ]));
  check "an unknown named in a pure part"
    (DP.unknowns_remain unknowns
       (Set.Poly.singleton
          ( Map.Poly.empty,
            Set.Poly.empty,
            Set.Poly.empty,
            Formula.mk_atom (T_int.mk_gt (vi "P") (T_int.zero ())) )));
  (* a round: deferred during the steps, asked once at the round's last
     simplification when an unknown remains, and left unasked when none does *)
  let round others =
    let cl = pure 6 in
    let total = ref 0 in
    let a1, _, r1 = run ~min_disjuncts:(Some 5) ~answer:`Valid cl in
    total := !total + a1;
    let cls = Set.Poly.of_list (Option.to_list r1 @ others) in
    let defer = not (DP.unknowns_remain unknowns cls) in
    let a2, _, r2 = run ~defer ~min_disjuncts:(Some 5) ~answer:`Valid cl in
    total := !total + a2;
    (!total, r2)
  in
  let asks, r = round [ with_atom 2 ] in
  check "unknown remaining: the deferred clause is asked once at the end"
    (asks = 1);
  check "  ... and the answer applies (valid drops it)" (Option.is_none r);
  let asks, r = round [ pure 3 ] in
  check "no unknown remaining: the deferred clause is never asked" (asks = 0);
  check "  ... and is kept for the verdict" (disjuncts r = 6);
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
