(* Which formulas the four solver call sites refuse to hand to Z3, and why.

   A query whose quantifier binds certain sorts does not come back -- not
   slowly, and not bounded by the budget the caller passes, which reaches the
   solver as a tactic's and does not hold there.  Four call sites must decide
   that from the formula's shape before asking, and each had grown its own
   answer; they now share one.

   This test exists because the shared answer is the third attempt at this guard
   and the first two were written against the FREE environment, which subtracts
   exactly what a quantifier binds -- so both compiled, ran, and fired on
   nothing, and one was called a fix.  A guard nobody has seen fire is a guard
   nobody should believe, so what is asserted here is that it fires: the corpus
   cannot state this, because the inputs that reach the guard with a sequence
   binder are the ones nothing answers. *)

open Core
open Ast
open Ast.LogicOld

let checks = ref 0
let failures = ref 0

let report name ok detail =
  Int.incr checks;
  if ok then printf "ok    %-46s %s\n" name detail
  else (
    Int.incr failures;
    printf "FAIL  %-46s %s\n" name detail)

let must_fire name phi =
  let bad = Z3Smt.Z3interface.unsupported_binders phi in
  report name
    (Fn.non Set.is_empty bad && Z3Smt.Z3interface.may_not_return phi)
    (if Set.is_empty bad then "did not fire"
     else
       sprintf "refused %d binder(s): %s" (Set.length bad)
         (String.concat ~sep:", "
            (List.map (Set.to_list bad) ~f:(fun (x, s) ->
                 Ident.name_of_tvar x ^ ":" ^ Term.str_of_sort s))))

let must_not_fire name phi =
  let bad = Z3Smt.Z3interface.unsupported_binders phi in
  report name
    (Set.is_empty bad && not (Z3Smt.Z3interface.may_not_return phi))
    (if Set.is_empty bad then "asked, as it should be"
     else
       sprintf "refused %d binder(s) it should have asked about"
         (Set.length bad))

(* The second arm refuses a SORT wherever it occurs, so it fires with no binder
   at all and [unsupported_binders] -- which collects binders -- is empty.  A
   case for it cannot use [must_fire], and saying so here is the point: the two
   arms answer different questions and a test that conflated them would pass
   while the guard fired on nothing.  This holds for a BOUND occurrence too --
   the collector is about the binder arm's sorts, not about every sort a
   quantifier may bind. *)
let must_refuse_by_occurrence name phi =
  let bad = Z3Smt.Z3interface.unsupported_binders phi in
  report name
    (Set.is_empty bad && Z3Smt.Z3interface.may_not_return phi)
    (if Z3Smt.Z3interface.may_not_return phi then
       "refused with no binder, as the occurrence arm should"
     else "did not fire")

let () =
  let x = Ident.Tvar "x" and i = Ident.Tvar "i" in
  let seq = T_seq.SSeq T_int.SInt in
  let arrow = Sort.mk_arrow T_int.SInt T_int.SInt in
  let tt = Formula.mk_true () in
  let atom_i = Formula.geq (Term.mk_var i T_int.SInt) (T_int.zero ()) in

  (* the measured case: a quantifier over a sequence *)
  must_fire "exists over a sequence"
    (Formula.mk_exists [ (x, seq) ] atom_i);
  must_fire "forall over a sequence"
    (Formula.mk_forall [ (x, seq) ] atom_i);
  (* nested, so that the traversal is exercised rather than the top node *)
  must_fire "a sequence binder under a connective"
    (Formula.mk_and atom_i (Formula.mk_exists [ (x, seq) ] atom_i));
  (* the arrow case, which had no reproducer before this file *)
  must_fire "exists over an arrow sort"
    (Formula.mk_exists [ (x, arrow) ] atom_i);

  (* and the other direction, which is the one that costs answers if it is
     wrong: an ordinary quantified formula must still be asked about *)
  must_not_fire "exists over an int" (Formula.mk_exists [ (x, T_int.SInt) ] atom_i);
  must_not_fire "no quantifier at all" atom_i;
  must_not_fire "a true formula" tt;
  (* a FREE variable of a refused sort is not what a quantifier binds, and
     refusing on it would decline queries that return perfectly well *)
  must_not_fire "a free sequence variable"
    (Formula.eq (Term.mk_var x seq) (Term.mk_var x seq));

  (* Two function symbols in this tree BIND -- an embedded formula, whose
     quantifiers are inside the symbol, and an array lambda, whose bound variable
     is -- so a binder can sit inside a TERM.  This was a known limit until the
     collecting traversal was widened to walk into terms: the same formula was
     refused standing alone and accepted once embedded, which is the shape the
     guard exists to stop.  Asserted rather than noted, so that narrowing the
     traversal again fails here. *)
  must_fire "a sequence binder inside an embedded formula"
    (let inner = Formula.mk_exists [ (x, seq) ] tt in
     Formula.eq (T_bool.of_formula inner) (T_bool.of_formula tt));

  (* Regular expressions, measured 2026-09-20.  The query that exposed this has
     no quantifier: its regex variables are FREE, and the solver does not come
     back -- not under its own `timeout` parameter, which is what every call here
     sets, and not under either cancellation entry point.  So the guard has to
     see an occurrence rather than a binder, and these two cases are what stop
     that arm being written as an entry in the binder list, where it would fire
     on nothing. *)
  let r1 = Ident.Tvar "r1" and r2 = Ident.Tvar "r2" in
  let re_ t = Term.mk_var t T_regex.SRegEx in
  (* That arm is on only for a Z3 library older than 5 (Z3 5.1.0 returns from
     these queries), so it is forced on for the cases below, which check the
     arm itself, and forced off after them for the check that it then asks. *)
  let gate = Z3Smt.Z3interface.regex_query_refusal in
  let linked = Atomic.get gate in
  printf "Z3 %s: the regex refusal is %s for this library\n" Z3.Version.to_string
    (if linked then "on" else "off");
  report "the regex refusal is on exactly below Z3 5"
    (Bool.equal linked (Z3.Version.major < 5))
    (sprintf "major %d, refusal %b" Z3.Version.major linked);
  Atomic.set gate true;
  must_refuse_by_occurrence "a FREE regex variable"
    (Formula.eq (re_ r1) (re_ r2));
  (* Bound, and STILL not a binder case: [unsupported_binders] collects the
     binder arm's sorts and a regex is not one of them, so this goes through the
     occurrence arm exactly as the free case does.  Asserting it with [must_fire]
     is what a reader would reach for, and it fails -- which is the distinction
     worth pinning. *)
  must_refuse_by_occurrence "a quantifier over a regex"
    (Formula.mk_exists [ (r1, T_regex.SRegEx) ] (Formula.eq (re_ r1) (re_ r2)));
  Atomic.set gate false;
  must_not_fire "a FREE regex variable, the refusal off"
    (Formula.eq (re_ r1) (re_ r2));
  Atomic.set gate linked;
  (* the control that keeps the refusal narrow: a string is not a regex, and
     nothing has been measured against it *)
  must_not_fire "a FREE string variable is still asked about"
    (Formula.eq
       (Term.mk_var (Ident.Tvar "s") T_string.SString)
       (Term.mk_var (Ident.Tvar "t") T_string.SString));

  printf "\n%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
