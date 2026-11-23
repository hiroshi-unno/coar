(* Does the probe of [false_probe_on_negative_examples] fire exactly when the
 * empty relation is consistent with the example set, and is what it proposes
 * that relation?
 *
 * [FalseProbe.applies] must hold of a non-empty example set in which no clause
 * has a predicate application among its positive atoms and every unknown is of
 * the ordinary kind, and of nothing else:
 *   - an empty set: no (the synthesizer's own answer there is kept);
 *   - negative atoms only, ground or guarded, beside a pure positive atom: yes;
 *   - a ground or a guarded positive atom anywhere: no;
 *   - one unknown of the well-founded, total or functional kind: no; an unknown
 *     absent from the kind map counts as ordinary.
 * [FalseProbe.candidate] must give every unknown a lambda of its arity whose
 * body is [false].  And the reason the probe is sound to propose is checked
 * semantically: with every predicate replaced by [false], each clause of a set
 * the probe fires on simplifies to [true], while a clause with a ground
 * positive atom does not -- so the positive-atom test is what keeps the probe
 * to the sets it satisfies.
 *
 * The examples arise inside a CEGIS round, which no input pins without a
 * solver run, so they are built directly.  No solver runs.
 *
 * Build and run with
 *   dune build test/false_probe.exe && ./_build/default/test/false_probe.exe *)

open Core
open Ast
open Ast.LogicOld
open PCSatCommon

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let p = Ident.Pvar "P"
let q = Ident.Pvar "Q"
let tp = Ident.pvar_to_tvar p
let tq = Ident.pvar_to_tvar q
let sorts = [ T_int.SInt; T_int.SInt ]
let one = Ident.Tvar "$1"
let params = Map.Poly.of_alist_exn [ (one, T_int.SInt) ]
let v1 = Term.mk_var one T_int.SInt
let int n = T_int.from_int n
let guard = Formula.geq v1 (int 0)
let papp pv a b = ExAtom.mk_papp pv sorts [ a; b ]
let ppapp pv a b = ExAtom.mk_ppapp (params, guard) pv sorts [ a; b ]
let pure = ExAtom.mk_fcon (Map.Poly.empty, Formula.eq (int 1) (int 2))

let clause ~pos ~neg =
  ExClause.canon
    { ExClause.positive = Set.Poly.of_list pos; negative = Set.Poly.of_list neg }

let lsort =
  Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.IntTerm.SInt; Logic.BoolTerm.SBool ]

let lsort1 = Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.BoolTerm.SBool ]
let senv = Map.Poly.of_alist_exn [ (tp, lsort); (tq, lsort1) ]
let ord = Map.Poly.of_alist_exn [ (tp, Kind.Ord); (tq, Kind.Ord) ]
let applies ?(kind_map = ord) exs = FalseProbe.applies ~kind_map ~senv (Set.Poly.of_list exs)

(* negative-only: a goal negative, a guarded two-atom goal clause, and a clause
   whose only positive atom is a pure constraint *)
let neg_only =
  [
    clause ~pos:[] ~neg:[ papp p (int 0) (int 0) ];
    clause ~pos:[] ~neg:[ ppapp p v1 (int 3); ppapp p (int 0) v1 ];
    clause ~pos:[ pure ] ~neg:[ papp p (int 1) (int 2) ];
  ]

let with_ground_pos = clause ~pos:[ papp q (int 5) (int 5) ] ~neg:[] :: neg_only

let with_guarded_pos =
  clause ~pos:[ ppapp p v1 v1 ] ~neg:[ papp p (int 0) (int 0) ] :: neg_only

let () =
  check "empty example set: no probe" (not (applies []));
  check "negative atoms only: probe" (applies neg_only);
  check "a ground positive atom: no probe" (not (applies with_ground_pos));
  check "a guarded positive atom: no probe" (not (applies with_guarded_pos));
  check "an unknown missing from the kind map counts as ordinary"
    (applies ~kind_map:(Map.Poly.singleton tp Kind.Ord) neg_only);
  List.iter
    [ ("WF", Kind.WF); ("Tot []", Kind.Tot []); ("FN", Kind.FN) ]
    ~f:(fun (name, k) ->
      check
        (sprintf "an unknown of kind %s: no probe" name)
        (not (applies ~kind_map:(Map.Poly.set ord ~key:tq ~data:k) neg_only)));
  let cand = FalseProbe.candidate senv in
  check "the candidate names every unknown and nothing else"
    (List.equal Ident.tvar_equal (Map.Poly.keys cand) (Map.Poly.keys senv));
  Map.Poly.iteri cand ~f:(fun ~key ~data:(sort, term) ->
      let xs, body = Logic.Term.let_lam term in
      check
        (sprintf "%s: lambda of its arity, body false" (Ident.name_of_tvar key))
        (List.length xs = Logic.Sort.arity_of sort
        && Logic.BoolTerm.is_false body
        && Stdlib.( = ) sort (Map.Poly.find_exn senv key)));
  (* semantics: every predicate replaced by false *)
  let psub =
    Map.Poly.of_alist_exn
      [
        (p, ([ (Ident.Tvar "x1", T_int.SInt); (Ident.Tvar "x2", T_int.SInt) ], Formula.mk_false ()));
        (q, ([ (Ident.Tvar "x1", T_int.SInt); (Ident.Tvar "x2", T_int.SInt) ], Formula.mk_false ()));
      ]
  in
  let holds cl =
    let _, phi = ExClause.to_old_formula cl in
    Formula.is_true (Evaluator.simplify (Formula.subst_preds psub phi))
  in
  List.iteri neg_only ~f:(fun i cl ->
      check (sprintf "clause %d of the probed set holds under false" i) (holds cl));
  check "a ground positive clause does not hold under false"
    (not (holds (List.hd_exn with_ground_pos)));
  printf "false_probe: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
