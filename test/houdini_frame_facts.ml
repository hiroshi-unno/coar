(* The frame restriction of the Houdini pre-pass's quantified facts
 * ([houdini.candidates.quantified_facts_frame_only]).  What is held:
 *
 *   frame positions: a position every loop clause of the unknown passes on
 *                as one same variable is reported, and only such a position:
 *                one where the head has a term, or a different variable, is
 *                not; an unknown with no loop clause has none; a second loop
 *                clause that moves a position removes it;
 *   restriction:  with [frame], a free variable of the fact of an opaque sort
 *                (here an uninterpreted one) that a frame parameter has is
 *                filled from the frame parameters only, while an integer
 *                variable is filled as before (a fact over integers only is
 *                instantiated as before); the facts instantiated are those without it (a limit
 *                taken by one fact is not refilled from another), and a frame
 *                instance the limit had cut is offered;
 *                with [frame = []] they are exactly those of before; a free
 *                variable whose sort no frame parameter has is filled as
 *                before.
 *
 *   premises:     an atom whose instance at every application of the unknown,
 *                in every clause applying it, is a premise of that clause is
 *                reported redundant, a quantified one included; one some
 *                clause lacks as a premise, or whose instance at a moved
 *                argument differs, is not; an unknown no clause applies has
 *                none; a Boolean law the reader spells [(<false>) != r[j]]
 *                matches the atom [(<true>) = r[j]] ([bool_eq_canon] writes
 *                both one way, and keeps [(<false>) = r[j]] apart).
 *
 * No solver is asked.  Build and run from the repository root with
 *   dune build test/houdini_frame_facts.exe && ./_build/default/test/houdini_frame_facts.exe *)

open Core
open Ast
open Ast.LogicOld
module HC = Houdini.Candidates

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let clauses_of text =
  let file = Filename_unix.temp_file "houdini_frame_facts" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  Set.to_list (PCSP.Problem.clauses_of (PCSP.Problem.to_cnf res))

let problem loops =
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int Int Int) Bool)
(declare-fun Q (Int) Bool)
(assert (forall ((a Int) (b Int)) (=> (>= a 0) (P a b a))))
%s
(assert (forall ((a Int) (b Int) (c Int)) (=> (P a b c) (>= a 0))))
(assert (forall ((a Int)) (=> (= a 1) (Q a))))
(assert (forall ((a Int)) (=> (Q a) (>= a 1))))
(check-sat)
|}
    loops

let one_loop =
  {|(assert (forall ((a Int) (b Int) (c Int)) (=> (P a b c) (P a b (+ c 1)))))|}

let two_loops =
  one_loop
  ^ {|(assert (forall ((a Int) (b Int) (c Int) (d Int)) (=> (and (P a b c) (= d c)) (P a d c))))|}

let swapped =
  {|(assert (forall ((a Int) (b Int) (c Int)) (=> (P a b c) (P b a c))))|}

let p = Ident.Tvar "P"
let q = Ident.Tvar "Q"

(* Append before final summary in test/houdini_frame_facts.ml.
   Read-only proposal: not built or executed. No solver needed. *)
let check_census_scope_collision () =
  let int_s = T_int.SInt and bool_s = T_bool.SBool in
  let row_s = T_array.SArray (T_int.SInt,T_bool.SBool) in
  let relation_s = T_array.SArray (T_int.SInt,row_s) in
  let relation = Ident.Tvar "relation" in
  let formal_value = Ident.Tvar "formal_value" in
  let actual_value = Ident.Tvar "#hb1" in
  let bound = Ident.Tvar "bound" in
  let term x s = Term.mk_var x s in
  let holds a b = Formula.of_bool_term
    (T_array.mk_select int_s bool_s
       (T_array.mk_select int_s row_s (term relation relation_s) a) b) in
  let diagonal = Formula.mk_forall [bound,int_s]
      (holds (term bound int_s) (term bound int_s)) in
  let column value = Formula.mk_forall [bound,int_s]
      (holds (term bound int_s) (term value int_s)) in
  let p = Ident.Tvar "scope_P" in
  let clause = Clause.of_old_clause
    (Map.Poly.of_alist_exn [relation,Logic.ExtTerm.of_old_sort relation_s;
                            actual_value,Logic.ExtTerm.of_old_sort int_s],
     Set.Poly.singleton (Atom.mk_pvar_app (Ident.tvar_to_pvar p)
        [relation_s;int_s] [term relation relation_s;term actual_value int_s]),
     Set.Poly.empty, Formula.mk_neg diagonal) in
  check "census scope: an exact diagonal premise is redundant"
    (HC.premise_redundant [clause] p
       [relation,relation_s;formal_value,int_s] diagonal);
  check "census scope: distinct column law is not a diagonal premise"
    (not (HC.premise_redundant [clause] p
       [relation,relation_s;formal_value,int_s] (column formal_value)));
  (* Independent two-element relation oracle: equality is diagonal-total,
     but neither fixed column contains both values. *)
  let domain = [0;1] in
  let equality x y = Int.equal x y in
  check "census scope: finite relation distinguishes diagonal and column"
    (List.for_all domain ~f:(fun x -> equality x x)
     && List.for_all domain ~f:(fun k ->
          not (List.for_all domain ~f:(fun x -> equality x k))))

let () =
  check_census_scope_collision ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--census-scope-only") then (
    printf "%d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  let fp text pv = HC.frame_positions (clauses_of (problem text)) pv in
  check "frame: the positions one loop keeps, not the one it moves"
    (List.equal Int.equal (fp one_loop p) [ 0; 1 ]);
  check "frame: a second loop that moves a position removes it"
    (List.equal Int.equal (fp two_loops p) [ 0 ]);
  check "frame: two positions exchanged are not kept, the third is"
    (List.equal Int.equal (fp swapped p) [ 2 ]);
  check "frame: an unknown with no loop has none"
    (List.is_empty (fp one_loop q))

let v name = (Ident.Tvar name, T_int.SInt)
let var (x, s) = Term.mk_var x s

let () =
  let us = T_dt.SUS ("U", []) in
  let u name = (Ident.Tvar name, us) in
  let j = v "j" and k = u "k" and w = u "w" and m = v "m" in
  (* a fact over two opaque values and an integer bound *)
  let fact =
    Formula.forall [ j ]
      (Formula.or_of
         [ Formula.lt (var j) (var m); Formula.neq (var k) (var w) ])
  in
  let x1 = u "x1" and x2 = u "x2" and x3 = v "x3" and x4 = v "x4" in
  let params = [ x1; x2; x3; x4 ] in
  let strs l = List.map l ~f:Formula.str_of |> List.sort ~compare:String.compare in
  let all = HC.quantified_facts ~limit:24 ~sources:[ [ fact ] ] params in
  let none = HC.quantified_facts ~frame:[] ~limit:24 ~sources:[ [ fact ] ] params in
  let fr =
    HC.quantified_facts ~frame:[ x2; x3 ] ~limit:24 ~sources:[ [ fact ] ] params
  in
  check "restriction: no frame gives the instances of before"
    (List.equal String.equal (strs all) (strs none));
  check "restriction: with a frame, only the frame parameter fills the opaque variables"
    ((not (List.is_empty fr))
    && List.for_all fr ~f:(fun phi -> not (Set.mem (Formula.tvs_of phi) (fst x1))));
  check "restriction: an integer variable is filled as before, moving values included"
    (List.exists fr ~f:(fun phi -> Set.mem (Formula.tvs_of phi) (fst x4)));
  check "restriction: without a frame, the other parameters fill them too"
    (List.exists all ~f:(fun phi -> Set.mem (Formula.tvs_of phi) (fst x1)));
  let big =
    Formula.forall [ j ]
      (Formula.or_of
         [
           Formula.lt (var j) (var m);
           Formula.neq (var k) (var w);
           Formula.geq (var j) (T_int.mk_add (var m) (T_int.mk_int (Z.of_int 7)));
         ])
  in
  let src = [ [ fact; big ] ] in
  let small = HC.quantified_facts ~limit:2 ~sources:src params in
  let small_fr =
    HC.quantified_facts ~frame:[ x2 ] ~limit:2 ~sources:src params
  in
  let mentions_big phi =
    String.is_substring (Formula.str_of phi) ~substring:"7"
  in
  check "restriction: a small limit taken by one fact is not refilled from another"
    (List.length small = 2
    && (not (List.exists small ~f:mentions_big))
    && (not (List.is_empty small_fr))
    && not (List.exists small_fr ~f:mentions_big));
  let b = u "b" in
  let one =
    Formula.forall [ b ]
      (Formula.or_of
         [ Formula.eq (var b) (var k); Formula.lt (var m) (T_int.zero ()) ])
  in
  let first = HC.quantified_facts ~limit:1 ~sources:[ [ one ] ] params in
  let first_fr =
    HC.quantified_facts ~frame:[ x2 ] ~limit:1 ~sources:[ [ one ] ] params
  in
  check "restriction: the frame instance is offered even where the limit cut it"
    (List.for_all first ~f:(fun phi -> not (Set.mem (Formula.tvs_of phi) (fst x2)))
    && List.exists first_fr ~f:(fun phi -> Set.mem (Formula.tvs_of phi) (fst x2)));
  let rng =
    Formula.forall [ j ]
      (Formula.or_of
         [ Formula.lt (var j) (var m);
           Formula.geq (var j) (T_int.mk_add (var m) (T_int.one ())) ])
  in
  check "restriction: a fact over integers only is instantiated as before"
    (List.equal String.equal
       (strs (HC.quantified_facts ~frame:[ x3 ] ~limit:24 ~sources:[ [ rng ] ] params))
       (strs (HC.quantified_facts ~limit:24 ~sources:[ [ rng ] ] params)))

let premise_problem ~in_goal =
  sprintf
    {|(set-logic HORN)
(declare-fun P ((Array Int Int) Int Int) Bool)
(declare-fun R (Int) Bool)
(assert (forall ((a (Array Int Int)) (k Int) (x Int)) (=> (and (>= k 0) (forall ((j Int)) (>= (select a j) 0)) (= x 0)) (P a k x))))
(assert (forall ((a (Array Int Int)) (k Int) (x Int)) (=> (and (>= k 0) (forall ((j Int)) (>= (select a j) 0)) (P a k x)) (P a k (+ x 1)))))
(assert (forall ((a (Array Int Int)) (k Int) (x Int)) (=> (and %s (P a k x)) (>= x 0))))
(assert (forall ((y Int)) (=> (= y 1) (R y))))
(check-sat)
|}
    (if in_goal then "(>= k 0) (forall ((j Int)) (>= (select a j) 0))" else "true")

let () =
  let arr = T_array.SArray (T_int.SInt, T_int.SInt) in
  let x1 = (Ident.Tvar "x1", arr) and x2 = v "x2" and x3 = v "x3" in
  let params = [ x1; x2; x3 ] in
  let j = v "j" in
  let k_nonneg = Formula.geq (var x2) (T_int.zero ()) in
  let x_nonneg = Formula.geq (var x3) (T_int.zero ()) in
  let all_nonneg =
    Formula.forall [ j ]
      (Formula.geq
         (T_array.mk_select T_int.SInt T_int.SInt (var x1) (var j))
         (T_int.zero ()))
  in
  let red in_goal pv =
    HC.premise_redundant (clauses_of (premise_problem ~in_goal)) pv params
  in
  check "premises: a premise of every clause at a kept argument"
    (red true p k_nonneg);
  check "premises: a quantified premise of every clause"
    (red true p all_nonneg);
  check "premises: not where one clause lacks it"
    ((not (red false p k_nonneg)) && not (red false p all_nonneg));
  check "premises: not at a moved argument" (not (red true p x_nonneg));
  check "premises: an unknown no clause applies has none"
    (not (red true (Ident.Tvar "S") k_nonneg))

let bool_problem =
  {|(set-logic HORN)
(declare-fun P ((Array Int Bool) Int) Bool)
(assert (forall ((r (Array Int Bool)) (x Int)) (=> (and (forall ((j Int)) (select r j)) (= x 0)) (P r x))))
(assert (forall ((r (Array Int Bool)) (x Int)) (=> (and (forall ((j Int)) (select r j)) (P r x)) (P r (+ x 1)))))
(assert (forall ((r (Array Int Bool)) (x Int)) (=> (and (forall ((j Int)) (select r j)) (P r x)) (>= x 0))))
(check-sat)
|}

let () =
  let barr = T_array.SArray (T_int.SInt, T_bool.SBool) in
  let r = (Ident.Tvar "x1", barr) and x = v "x2" and j = v "j" in
  let rd = T_array.mk_select T_int.SInt T_bool.SBool (var r) (var j) in
  let holds_eq = Formula.mk_atom (T_bool.mk_eq (T_bool.mk_true ()) rd) in
  let holds_neq = Formula.mk_atom (T_bool.mk_neq rd (T_bool.mk_false ())) in
  let fails_eq = Formula.mk_atom (T_bool.mk_eq (T_bool.mk_false ()) rd) in
  let s phi = Formula.str_of (HC.bool_eq_canon phi) in
  check "spelling: [true = b] and [b != false] are one formula"
    (String.equal (s holds_eq) (s holds_neq));
  check "spelling: [false = b] stays apart from them"
    (not (String.equal (s holds_eq) (s fails_eq)));
  let red =
    HC.premise_redundant (clauses_of bool_problem) p [ r; x ]
  in
  check "premises: a Boolean law spelled [(<true>) = r[j]] is a premise"
    (red (Formula.forall [ j ] holds_eq));
  check "premises: its negation is not" (not (red (Formula.forall [ j ] fails_eq)))

let () =
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
