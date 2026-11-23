(* A guarded atom is a literal [g => P], not the bare atom [P].  Resolving
   [g => P] against [(g => not P) or R] therefore leaves [not g or R]; it may
   not derive [R] by simply deleting the matching atom.

   The two formulas represented below are satisfiable.  The middle clause is
   true at every integer: at [x = 0] its second disjunct is true, and away from
   zero its first disjunct is true.  In particular it does not entail the
   guarded [Q] unit from the guarded [P] unit.

   Build and run with
     dune build test/guarded_unit_propagation.exe &&
     ./_build/default/test/guarded_unit_propagation.exe *)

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
let tx = Term.mk_var x T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let params = Map.Poly.singleton x T_int.SInt
let guard n = Formula.eq tx (int n)

let guarded name n =
  ExAtom.mk_ppapp (params, guard n) (Ident.Pvar name) [ T_int.SInt ] [ tx ]

let a = guarded "P" 0
let b = guarded "Q" 1
let q0 = guarded "Q" 0

let clause pos neg =
  ExClause.canon
    {
      ExClause.positive = Set.Poly.of_list pos;
      negative = Set.Poly.of_list neg;
    }

let positive_a = clause [ a ] []
let middle = clause [ b ] [ a ]
let tagged ex = (ex, [ ex ])

let propagate undecided =
  ExClauseSet.unit_propagation Set.Poly.empty
    (Set.Poly.singleton (tagged positive_a))
    Set.Poly.empty
    (Set.Poly.singleton (tagged undecided))

let () =
  check "different predicate applications are distinct"
    (not (ExAtom.equal a q0));
  (match propagate middle with
  | `Unsat _ -> check "the satisfiable guarded clauses are not refuted" false
  | `Result (pos, _, undecided) ->
      let derived_b =
        Set.exists pos ~f:(fun (ex, _) ->
            match ExAtom.pvar_of (ExClause.exatom_of_uclause ex) with
            | Some pvar -> Ident.pvar_equal pvar (Ident.Pvar "Q")
            | None -> false)
      in
      check "the guarded Q unit is not derived" (not derived_b);
      check "the mixed-guard clause remains undecided"
        (not (Set.is_empty undecided)));
  let same_polarity = clause [ q0; b ] [] in
  (match propagate same_polarity with
  | `Unsat _ -> check "different predicates do not conflict" false
  | `Result (_, _, undecided) ->
      check "a guarded P unit does not subsume a guarded Q clause"
        (not (Set.is_empty undecided)));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
