(* Two examples that differ only by a bijection on their parameters are the same
   example -- an example is universally quantified over them -- and every
   component that keys on the atom used to tell them apart, because the
   canonical form normalised the shape of the parameter map and not the names in
   it.  A refutation needs two atoms to BE the same one, so that mattered.

   Nothing in the benchmark corpus states what the canonical form should be, so
   this is a test and not a benchmark.
     dune build test/exatom_canon.exe && ./_build/default/test/exatom_canon.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let p x = Ident.Tvar x
let v x srt = Term.mk_var (p x) srt
let int = T_int.SInt

(* P(a, b) with parameters a, b and the guard a < b *)
let atom_raw a b =
  let params = Map.Poly.of_alist_exn [ (p a, int); (p b, int) ] in
  let cond = Formula.mk_atom (T_int.mk_lt (v a int) (v b int)) in
  ExAtom.mk_ppapp (params, cond) (Ident.Pvar "P") [ int; int ]
    [ v a int; v b int ]

(* [canon_key] and not [canon]: the renaming is applied where an atom is used as
   a key -- a truth-table row -- and not at every construction, because doing it
   at every construction measured at 13 of 120 benchmarks no longer answering
   inside their budget. *)
let atom a b = ExAtom.canon_key (atom_raw a b)

let () =
  (* a renaming of the parameters is the same atom *)
  check "renaming is identified" (ExAtom.equal (atom "$1" "$2") (atom "$7" "$9"));
  check "a second renaming too"
    (ExAtom.equal (atom "$1" "$2") (atom "$100" "$101"));
  (* swapping them is NOT a renaming: it changes which one the guard bounds *)
  check "a swap is not identified"
    (not (ExAtom.equal (atom "$1" "$2") (atom "$2" "$1")));
  (* canonicalising twice changes nothing *)
  check "idempotent" (ExAtom.equal (atom "$1" "$2") (ExAtom.canon_key (atom "$1" "$2")));
  (* an atom whose guard differs is not identified *)
  let other =
    let params = Map.Poly.of_alist_exn [ (p "$1", int); (p "$2", int) ] in
    let cond = Formula.mk_atom (T_int.mk_gt (v "$1" int) (v "$2" int)) in
    ExAtom.canon_key
    @@ ExAtom.mk_ppapp (params, cond) (Ident.Pvar "P") [ int; int ]
         [ v "$1" int; v "$2" int ]
  in
  check "a different guard is not identified"
    (not (ExAtom.equal (atom "$1" "$2") other));
  (* a non-parametric atom is untouched *)
  let ground = ExAtom.mk_papp (Ident.Pvar "P") [ int ] [ T_int.mk_int (Z.of_int 3) ] in
  check "a ground atom is unchanged" (ExAtom.equal ground (ExAtom.canon_key ground));
  check "a raw construction is NOT canonicalised"
    (not (ExAtom.equal (atom_raw "$1" "$2") (atom_raw "$7" "$9")));
  let a = Ident.Svar "exatom_poly_a" in
  let poly1 = Sort.SPoly (Set.Poly.singleton a, Sort.SVar a) in
  let poly2 = Sort.SPoly (Set.add Set.Poly.empty a, Sort.SVar a) in
  let px1 = v "poly_x" poly1 and px2 = v "poly_x" poly2 in
  let papp1 = ExAtom.mk_papp (Ident.Pvar "PolyP") [ poly1 ] [ px1 ] in
  let papp2 = ExAtom.mk_papp (Ident.Pvar "PolyP") [ poly2 ] [ px2 ] in
  check "equal polymorphic predicate applications are identified"
    (ExAtom.equal papp1 papp2);
  check "a different polymorphic application sort is not identified"
    (not
       (ExAtom.equal papp1
          (ExAtom.mk_papp (Ident.Pvar "PolyP") [ int ] [ v "poly_x" int ])));
  let guard = Formula.mk_atom (T_bool.mk_eq px1 px1) in
  let pp1 = ExAtom.mk_ppapp (Map.Poly.singleton (p "poly_x") poly1, guard)
      (Ident.Pvar "PolyP") [ poly1 ] [ px1 ] in
  let pp2 = ExAtom.mk_ppapp (Map.Poly.singleton (p "poly_x") poly2, guard)
      (Ident.Pvar "PolyP") [ poly2 ] [ px2 ] in
  check "shared-guard polymorphic parametric applications are identified"
    (ExAtom.equal pp1 pp2);
  let guard2 = Formula.mk_atom (T_bool.mk_eq px2 px2) in
  check "distinct closure-bearing guards conservatively decline without raising"
    (not
       (ExAtom.equal (ExAtom.mk_fcon (Map.Poly.empty, guard))
          (ExAtom.mk_fcon (Map.Poly.empty, guard2))));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
