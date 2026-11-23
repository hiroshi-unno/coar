(* Does the clause graph hold at most one spelling of an example once
 * [ClauseGraph.set_dedup_normalized] is on, and still keep different examples apart?
 *
 * A producer can store an example whose guard or arguments are not in the form
 * [ExClause.normalize] gives them -- a resolvent guarded by [0 = 0] is the observed case.  The
 * labeler's unit propagation hands every example it was given back in normal form, and the
 * example sets, keyed on the value, then held the same fact twice.  What must hold with the
 * switch on:
 *   - a raw example and then its normal form (the propagation's order) leave one example, the
 *     raw spelling, which is the one the derivation record is keyed on;
 *   - the normal form first and then a raw spelling leave one example;
 *   - an undecided clause and its normal form cited with the "hide the source" flag leave the
 *     original visible, not hidden behind a twin that was never stored;
 *   - switching it on over a graph that already holds an example indexes that example;
 *   - examples with different normal forms stay two;
 * and with the switch off the raw example and its normal form are two members, which is the
 * behaviour the switch exists to change (so the test would notice if normalisation stopped
 * changing the example it is built on).
 *
 * No benchmark can pin this without a solver run, so the examples are built here.
 *
 * Build and run with
 *   dune build test/example_spelling.exe && ./_build/default/test/example_spelling.exe *)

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

let p1 = Ident.Tvar "$1"
let tv n = Term.mk_var n T_int.SInt
let pvar = Ident.Pvar "P"
let sorts = [ T_int.SInt ]
let params = Map.Poly.of_alist_exn [ (p1, T_int.SInt) ]

(* a parametric atom with the guard and the argument exactly as given, not normalised *)
let raw_atom ~guard ~arg = ExAtom.mk_ppapp (params, guard) pvar sorts [ arg ]
let zero_eq_zero = Formula.eq (T_int.zero ()) (T_int.zero ())
let minus5 = T_int.mk_add (T_int.from_int (-5)) (tv p1)

(* compared as strings: an example clause holds [Set.Poly] values whose comparator is a
   closure, so [Stdlib.( = )] on one raises *)
let s = ExClause.str_of
let members g = Set.to_list (ClauseGraph.examples_of g)
let count g = List.length (members g)

let fresh ~dedup =
  let g = ClauseGraph.create () in
  ClauseGraph.set_dedup_normalized g dedup;
  g

let () =
  let raw = ExClause.mk_unit_neg (raw_atom ~guard:zero_eq_zero ~arg:minus5) in
  let nf = ExClause.normalize raw in
  printf "raw         %s\nnormal form %s\n" (s raw) (s nf);
  check "precondition: normalisation changes the raw example"
    String.(s raw <> s nf);

  (let g = fresh ~dedup:false in
   ClauseGraph.add_ex_from g raw Set.Poly.empty;
   ClauseGraph.add_ex_from g nf
     (Set.Poly.singleton (ClauseGraph.Example raw, true));
   check "switch off: the raw example and its normal form are two members"
     (count g = 2));

  (let g = fresh ~dedup:true in
   ClauseGraph.add_ex_from g raw Set.Poly.empty;
   ClauseGraph.add_ex_from g nf
     (Set.Poly.singleton (ClauseGraph.Example raw, true));
   check "raw then normal form: one member" (count g = 1);
   check "raw then normal form: the raw spelling is the one kept"
     (match members g with [ e ] -> String.(s e = s raw) | _ -> false));

  (let g = fresh ~dedup:true in
   ClauseGraph.add_ex_from g nf Set.Poly.empty;
   ClauseGraph.add_ex_from g raw Set.Poly.empty;
   check "normal form then raw: one member" (count g = 1));

  (* an undecided clause: two literals, so the propagation's "hide the source" applies *)
  (let other = raw_atom ~guard:zero_eq_zero ~arg:(T_int.from_int 7) in
   let und =
     ExClause.canon
       {
         ExClause.positive = Set.Poly.singleton other;
         negative =
           Set.Poly.singleton (raw_atom ~guard:zero_eq_zero ~arg:minus5);
       }
   in
   let und_nf = ExClause.normalize und in
   check "precondition: normalisation changes the undecided clause"
     String.(s und <> s und_nf);
   let g = fresh ~dedup:true in
   ClauseGraph.add_ex_from g und Set.Poly.empty;
   ClauseGraph.add_ex_from g und_nf
     (Set.Poly.singleton (ClauseGraph.Example und, true));
   let _, _, u = ClauseGraph.pos_neg_und_examples_of g in
   check
     "undecided clause and its normal form: the original stays visible, alone"
     (match Set.to_list u with [ e ] -> String.(s e = s und) | _ -> false));

  (let g = fresh ~dedup:false in
   ClauseGraph.add_ex_from g raw Set.Poly.empty;
   ClauseGraph.set_dedup_normalized g true;
   ClauseGraph.add_ex_from g nf Set.Poly.empty;
   check "switched on over a graph holding the raw example: one member"
     (count g = 1));

  (let g = fresh ~dedup:true in
   let other =
     ExClause.mk_unit_neg
       (raw_atom ~guard:zero_eq_zero
          ~arg:(T_int.mk_add (T_int.from_int (-4)) (tv p1)))
   in
   ClauseGraph.add_ex_from g raw Set.Poly.empty;
   ClauseGraph.add_ex_from g other Set.Poly.empty;
   ClauseGraph.add_ex_from g nf Set.Poly.empty;
   check "different normal forms stay two members" (count g = 2));

  (let pos = ExClause.mk_unit_pos (raw_atom ~guard:zero_eq_zero ~arg:minus5) in
   let g = fresh ~dedup:true in
   ClauseGraph.add_ex_from g raw Set.Poly.empty;
   ClauseGraph.add_ex_from g pos Set.Poly.empty;
   check "a positive and a negative on the same atom stay two members"
     (count g = 2));

  printf "%d passed, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
