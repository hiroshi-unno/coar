open Core
open Ast
open Ast.LogicOld

type pred_sym += Closure_predicate of (unit -> unit)

let checks = ref 0
let failures = ref 0

let check what b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n" what)

let poly_sorts () =
  let a = Ident.Svar "pred_eq_a" in
  ( Sort.SPoly (Set.Poly.singleton a, Sort.SVar a),
    Sort.SPoly (Set.add Set.Poly.empty a, Sort.SVar a) )

let same_condition a b =
  match Resolution.AtomMatching.matching_condition_of (a, b) with
  | Some _ -> true
  | None -> false

let () =
  let poly, poly' = poly_sorts () in
  let p = Ident.Pvar "PredicateEquality" in
  let q = Ident.Pvar "PredicateEqualityOther" in
  let pp = Predicate.Var (p, [ poly ]) in
  let pp' = Predicate.Var (p, [ poly' ]) in
  let qp = Predicate.Var (q, [ poly' ]) in
  check "equal SPoly predicate signatures"
    (Resolution.AtomMatching.equal_predicate pp pp');
  check "different predicate names differ"
    (not (Resolution.AtomMatching.equal_predicate pp qp));
  let x = Term.mk_var (Ident.Tvar "predicate_equality_x") poly in
  check "matching accepts equal SPoly predicate signatures"
    (same_condition (Atom.mk_app pp [ x ]) (Atom.mk_app pp' [ x ]));
  let x' = Term.mk_var (Ident.Tvar "predicate_equality_x") poly' in
  check "term unification compares bound SPoly variables totally"
    (Option.is_some
       (Term.unify
          (Set.Poly.singleton (Ident.Tvar "predicate_equality_x"))
          x x'));
  let app = Atom.mk_app pp [ x ] and app' = Atom.mk_app pp' [ x' ] in
  check "atom unification accepts equal SPoly heads and arguments"
    (Option.is_some (Atom.unify Set.Poly.empty app app'));
  check "atom pattern matching accepts equal SPoly heads"
    (Option.is_some (Atom.pattern_match Set.Poly.empty app app'));
  let tuple = Predicate.Psym (T_tuple.IsTuple [ poly ]) in
  let tuple' = Predicate.Psym (T_tuple.IsTuple [ poly' ]) in
  let not_tuple = Predicate.Psym (T_tuple.NotIsTuple [ poly' ]) in
  check "equal tuple testers compare structurally"
    (Resolution.AtomMatching.equal_predicate tuple tuple');
  check "opposite tuple testers differ"
    (not (Resolution.AtomMatching.equal_predicate tuple not_tuple));
  let dt name param =
    Datatype.make name [ Datatype.mk_dt name [ param ] ] Datatype.FDt
  in
  let d = dt "PredicateEqualityBox" poly in
  let d' = dt "PredicateEqualityBox" poly' in
  let is_box = Predicate.Psym (T_dt.IsCons ("box", d)) in
  let is_box' = Predicate.Psym (T_dt.IsCons ("box", d')) in
  let not_box = Predicate.Psym (T_dt.NotIsCons ("box", d')) in
  let is_other = Predicate.Psym (T_dt.IsCons ("other", d')) in
  check "equal datatype testers compare structurally"
    (Resolution.AtomMatching.equal_predicate is_box is_box');
  check "opposite datatype testers differ"
    (not (Resolution.AtomMatching.equal_predicate is_box not_box));
  check "different datatype constructor names differ"
    (not (Resolution.AtomMatching.equal_predicate is_box is_other));
  let closure = Predicate.Psym (Closure_predicate (fun () -> ())) in
  let closure' = Predicate.Psym (Closure_predicate (fun () -> ())) in
  check "unsupported functional predicate payload declines"
    (not (Resolution.AtomMatching.equal_predicate closure closure'));
  printf "%d predicate-equality checks, %d violations\n" !checks !failures;
  if !failures <> 0 then exit 1
