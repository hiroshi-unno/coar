(* Which sequence reads count as fixed by the theory.

   A read [seq.nth s i] with [i] outside [0, seq.len s) denotes a value the
   theory leaves open, so a formula containing one may be true in one model and
   false in another, and a solver's "invalid" about it is not "false".  Treating
   EVERY read as open is sound and costs answers: the caller then asks about the
   universal closure, which over a sequence binder is not asked at all.  The
   refinement exempts a read whose formula itself puts the index in range -- a
   top-level disjunct implied by [i < 0] and one implied by [i >= seq.len s] --
   because wherever the read is out of range one of those disjuncts holds and so
   does the formula.

   What must hold, in both directions: a read guarded on both sides by its own
   formula is not reported with the switch on; anything short of that -- no
   guard, a guard about another index or another sequence, a guard on one side
   only, a guard in the wrong direction, a read under a binder that rebinds the
   index, another open symbol beside the read -- is reported; and with the
   switch off every read is reported.  No benchmark can state this, since an
   input records a problem and not how one function classifies its formulas. *)

open Core
open Ast
open Ast.LogicOld

let checks = ref 0
let failures = ref 0

let report name ok detail =
  Int.incr checks;
  if ok then printf "ok    %-52s %s\n" name detail
  else (
    Int.incr failures;
    printf "FAIL  %-52s %s\n" name detail)

let int_var x = Term.mk_var (Ident.Tvar x) T_int.SInt
let seq_sort = T_seq.SSeq T_int.SInt
let seq_var x = Term.mk_var (Ident.Tvar x) seq_sort
let s = seq_var "s"
let t = seq_var "t"
let i = int_var "i"
let j = int_var "j"
let nth sq k = T_seq.mk_nth T_int.SInt sq k
let len sq = T_seq.mk_len T_int.SInt sq
let zero = T_int.zero ()
let lit n = T_int.from_int n
let read_pos sq k = Formula.gt (nth sq k) zero

(* [i < 0 \/ i >= len s \/ nth s i > 0] *)
let guarded =
  Formula.or_of [ Formula.lt i zero; Formula.geq i (len s); read_pos s i ]

let expect name phi expected =
  let got = ClauseOld.interpretation_dependent phi in
  report name (Bool.equal got expected)
    (sprintf "reported=%b expected=%b  %s" got expected (Formula.str_of phi))

(* Classifying a guarded selector must preserve the distinction between the
   guard's payload and unrelated source variables, including bound variables.
   Build these formulas directly so names do not depend on parser freshness. *)
let guarded_selector_placeholder_scope_checks () =
  let dt =
    let dt =
      Datatype.make "GuardReadList"
        [ Datatype.mk_dt "GuardReadList" [] ]
        Datatype.FDt
    in
    Datatype.add_cons
      (Datatype.add_cons dt (Datatype.mk_cons "guard_nil"))
      (Datatype.mk_cons "guard_cons"
         ~sels:
           [
             Datatype.mk_sel "guard_hd" T_int.SInt;
             Datatype.mk_insel "guard_tl" "GuardReadList" [];
           ])
  in
  let sort = T_dt.SDT dt in
  let a = Term.mk_var (Ident.Tvar "guard_source") sort in
  let is_cons t = Formula.mk_atom (T_dt.mk_is_cons dt "guard_cons" t) in
  let hd t = T_dt.mk_sel dt "guard_hd" t in
  let tl t = T_dt.mk_sel dt "guard_tl" t in
  let formula p =
    Formula.and_of
      [ is_cons a; is_cons p; Formula.eq (hd (tl a)) (T_int.zero ()) ]
  in
  let collision = Term.mk_var (Ident.Tvar "#guarded_read2") sort in
  let distinct = Term.mk_var (Ident.Tvar "guard_unrelated") sort in
  let phi = formula collision in
  expect "selector placeholder cannot alias a source variable" phi true;
  expect "renaming unrelated source guard preserves openness" (formula distinct)
    true;
  report "embedded selector formula preserves placeholder scope"
    (ClauseOld.has_theory_open_term (T_bool.of_formula phi))
    "nested guard cannot justify the selector of another value";
  let bound =
    Formula.and_of
      [
        is_cons a;
        Formula.forall
          [ (Ident.Tvar "#guarded_read2", sort) ]
          (Formula.or_of
             [
               Formula.mk_neg (is_cons collision);
               Formula.eq (hd (tl a)) (T_int.zero ());
             ]);
      ]
  in
  expect "selector placeholder cannot be captured by a quantifier" bound true;
  expect "own tester still closes its direct selector"
    (Formula.and_of [ is_cons a; Formula.eq (hd a) (T_int.zero ()) ])
    false

let () =
  (* switch off: the classification is by symbol *)
  expect "off: guarded read reported" guarded true;
  expect "off: unguarded read reported" (read_pos s i) true;
  expect "off: no open symbol not reported" (Formula.lt i zero) false;
  ClauseOld.with_seq_read_range_guard true (fun () ->
      expect "scoped on: guarded read not reported" guarded false;
      ClauseOld.with_seq_read_range_guard false (fun () ->
          expect "nested scoped off: guarded read reported" guarded true);
      expect "outer scoped on restored" guarded false;
      let inherited =
        Domain.spawn (fun () -> ClauseOld.interpretation_dependent guarded)
      in
      report "scoped value inherited by child domain" (not (Domain.join inherited))
        "child domain did not inherit the sequence-read policy");
  expect "scoped policy restores off" guarded true;
  ClauseOld.enable_seq_read_range_guard ();
  (* switch on, guarded on both sides: fixed *)
  expect "on: guarded read not reported" guarded false;
  expect "on: guard written as negations not reported"
    (Formula.or_of
       [
         Formula.mk_neg (Formula.leq zero i);
         Formula.mk_neg (Formula.lt i (len s));
         Formula.eq (nth s i) (lit 3);
       ])
    false;
  expect "on: weaker guards (i <= 0, len s <= i) not reported"
    (Formula.or_of [ Formula.leq i zero; Formula.leq (len s) i; read_pos s i ])
    false;
  expect "on: compound index i + 1 guarded not reported"
    (let k = T_int.mk_add i (lit 1) in
     Formula.or_of [ Formula.lt k zero; Formula.geq k (len s); read_pos s k ])
    false;
  expect "on: read inside a conjunction still guarded"
    (Formula.or_of
       [
         Formula.lt i zero;
         Formula.geq i (len s);
         Formula.and_of [ read_pos s i; Formula.lt j zero ];
       ])
    false;
  expect "on: literal index inside a literal sequence not reported"
    (Formula.gt
       (nth
          (T_seq.mk_concat T_int.SInt
             (T_seq.mk_unit T_int.SInt (lit 5))
             (T_seq.mk_unit T_int.SInt (lit 6)))
          (lit 1))
       zero)
    false;
  (* switch on, not put in range: still reported *)
  expect "on: unguarded read reported" (read_pos s i) true;
  expect "on: guard on another index reported"
    (Formula.or_of [ Formula.lt j zero; Formula.geq j (len s); read_pos s i ])
    true;
  expect "on: guard on another sequence reported"
    (Formula.or_of [ Formula.lt i zero; Formula.geq i (len t); read_pos s i ])
    true;
  expect "on: lower guard only reported"
    (Formula.or_of [ Formula.lt i zero; read_pos s i ])
    true;
  expect "on: upper guard only reported"
    (Formula.or_of [ Formula.geq i (len s); read_pos s i ])
    true;
  expect "on: lower guard in the wrong direction reported"
    (Formula.or_of [ Formula.gt i zero; Formula.geq i (len s); read_pos s i ])
    true;
  expect "on: lower guard of the opposite sign reported (i >= -5)"
    (Formula.or_of
       [ Formula.geq i (lit (-5)); Formula.geq i (len s); read_pos s i ])
    true;
  expect "on: upper guard off by one reported (i > len s)"
    (Formula.or_of [ Formula.lt i zero; Formula.gt i (len s); read_pos s i ])
    true;
  expect "on: guards conjoined, not disjuncts, reported"
    (Formula.mk_or
       (Formula.and_of [ Formula.lt i zero; Formula.geq i (len s) ])
       (read_pos s i))
    true;
  expect "on: read under a binder rebinding the index reported"
    (Formula.or_of
       [
         Formula.lt i zero;
         Formula.geq i (len s);
         Formula.exists [ (Ident.Tvar "i", T_int.SInt) ] (read_pos s i);
       ])
    true;
  expect "on: literal index outside a literal sequence reported"
    (Formula.gt (nth (T_seq.mk_unit T_int.SInt (lit 5)) (lit 1)) zero)
    true;
  expect "on: guarded read beside a division reported"
    (Formula.or_of
       [
         Formula.lt i zero;
         Formula.geq i (len s);
         read_pos s i;
         Formula.eq (T_int.mk_div Value.Euclidean j i) zero;
       ])
    true;
  expect "on: no open symbol not reported" (Formula.lt i zero) false;
  let inner n = nth (T_seq.mk_unit T_int.SInt (lit n)) zero in
  let nested_guard p =
    Formula.or_of
      [ Formula.lt p zero; Formula.geq p (len s); read_pos s (inner 2) ]
  in
  expect "nested sequence placeholder cannot alias an input index"
    (nested_guard (int_var "#seq_read_in_range"))
    true;
  expect "new nested sequence placeholder prefix avoids input indices"
    (nested_guard (int_var "#seq_read_in_range1"))
    true;
  expect "renamed nested sequence guard stays open"
    (nested_guard (int_var "unrelated_index"))
    true;
  expect "distinct nested sequence reads cannot cancel as placeholders"
    (Formula.or_of
       [
         Formula.leq (len s) zero; read_pos s (T_int.mk_sub (inner 2) (inner 0));
       ])
    true;
  expect "in-range outer read preserves an open payload read"
    (read_pos
       (T_seq.mk_unit T_int.SInt (nth (T_seq.mk_empty T_int.SInt) zero))
       zero)
    true;
  expect "in-range outer read with closed payload stays closed"
    (read_pos (T_seq.mk_unit T_int.SInt (inner 5)) zero)
    false;
  guarded_selector_placeholder_scope_checks ();
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
