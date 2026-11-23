(* Does the zero-unknown verdict's forward application of hypotheses
 * ([PCSatCommon.LemmaApplication], behind
 * [zero_unknown.lemmas]) keep its contract?
 *
 * The contract: [prove ~usable ~valid phi] is [true] only when [phi] is
 * valid, given a [valid] that is [true] only on valid formulas.  It
 * instantiates the piece's quantified hypotheses (a lemma, the negated goal)
 * at matched terms, drops each disjunct of an instance the facts refute, and
 * keeps a single remaining disjunct as a fact.
 *
 * Checked, with Z3 deciding the small questions (10 s each):
 *   - lemma: [R[s1] /\ maps(f1, s1, ab) /\ (forall s f. R[s] /\ maps(f, s,
 *     ab) => T[s]) => T[s1]] is proved (the sequence binder matched through
 *     [R], the index map paired with [s1] through the facts' reads); its twin
 *     with goal [T[s2]] is not;
 *   - join: the index map of [ab ++ bc] over [s1 ++ s2] is the join of [f1]
 *     and [f2]; the clause is proved, and its twin without the second
 *     premise is not;
 *   - shift: [exists f. forall i. 0 <= i < 1 => (t ++ [e])[f[i]] = [e][i]]
 *     is proved (the shift [lambda k. k + len t]); its twin with [e'] in place
 *     of [e] on the right is not;
 *   - chained: a lemma whose conclusion is what the goal's binder is matched
 *     against (the second hypothesis is instantiated only through the fact the
 *     first one adds) is proved;
 *   - [usable] refusing every fact: the lemma clause is no longer proved
 *     (every question is asked without the facts);
 *   - projection definitions: [sel m = (a, b)] rewrites [proj_0 (sel m)] to
 *     [a] in the other conjuncts, and the conjunction is equivalent to the
 *     original (asked of Z3);
 *   - mutation: with an oracle that says [true] to everything, the invalid
 *     twins are "proved" -- so the checks above can fail.
 *
 * Build and run with
 *   dune build test/lemma_application.exe && ./_build/default/test/lemma_application.exe *)

open Core
open Ast
open Ast.LogicOld
module LA = PCSatCommon.LemmaApplication

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let isrt = T_int.SInt
let asrt = T_array.mk_array_sort isrt isrt
let si = T_seq.SSeq isrt
let rsrt = T_array.mk_array_sort si T_bool.SBool
let int n = T_int.mk_int (Z.of_int n)
let ivar n = Term.mk_var (Ident.Tvar n) isrt
let avar n = Term.mk_var (Ident.Tvar n) asrt
let svar n = Term.mk_var (Ident.Tvar n) si
let rvar n = Term.mk_var (Ident.Tvar n) rsrt
let rd a i = T_array.mk_select isrt isrt a i

let holds r s =
  Formula.eq (T_array.mk_select si T_bool.SBool r s) (T_bool.mk_true ())

let fenv = Map.Poly.empty

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None fenv phi
  with
  | `Valid -> true
  | _ -> false

let liar _ = true
let between lo x hi = Formula.and_of [ Formula.leq lo x; Formula.lt x hi ]
let cat a b = T_seq.mk_concat isrt a b
let len s = T_seq.mk_len isrt s
let nth s i = T_seq.mk_nth isrt s i

(* [f] maps the positions of [v] into [s], item for item *)
let maps fm s v =
  let ix = ivar "ix" in
  Formula.mk_forall
    [ (Ident.Tvar "ix", isrt) ]
    (Formula.mk_imply
       (between (int 0) ix (len v))
       (Formula.and_of
          [
            between (int 0) (rd fm ix) (len s);
            Formula.eq (nth s (rd fm ix)) (nth v ix);
          ]))

let prove ?(usable = fun _ -> true) ?(valid = valid) phi =
  LA.prove ~usable ~valid phi

let r = rvar "r"
let t = rvar "t"
let ab = svar "ab"
let bc = svar "bc"
let s1 = svar "s1"
let s2 = svar "s2"
let f1 = avar "f1"
let f2 = avar "f2"

let lemma =
  let s = svar "s" and f = avar "f" in
  Formula.mk_forall
    [ (Ident.Tvar "s", si); (Ident.Tvar "f", asrt) ]
    (Formula.mk_imply (Formula.and_of [ holds r s; maps f s ab ]) (holds t s))

let lemma_clause goal =
  Formula.mk_imply (Formula.and_of [ holds r s1; maps f1 s1 ab; lemma ]) goal

let join_clause ~second =
  let ix = ivar "ix" and f = avar "f" in
  Formula.mk_imply
    (Formula.and_of
       (maps f1 s1 ab :: (if second then [ maps f2 s2 bc ] else [])))
    (Formula.mk_exists
       [ (Ident.Tvar "f", asrt) ]
       (Formula.mk_forall
          [ (Ident.Tvar "ix", isrt) ]
          (Formula.mk_imply
             (between (int 0) ix (len (cat ab bc)))
             (Formula.eq (nth (cat s1 s2) (rd f ix)) (nth (cat ab bc) ix)))))

let shift_clause ~twin =
  let tt = svar "tt" and e = ivar "e" and e' = ivar "e2" in
  let f = avar "f" and ix = ivar "ix" in
  Formula.mk_exists
    [ (Ident.Tvar "f", asrt) ]
    (Formula.mk_forall
       [ (Ident.Tvar "ix", isrt) ]
       (Formula.mk_or
          (Formula.mk_neg (between (int 0) ix (int 1)))
          (Formula.eq
             (nth (cat tt (T_seq.mk_unit isrt e)) (rd f ix))
             (nth (T_seq.mk_unit isrt (if twin then e' else e)) ix))))

(* a lemma [R[s] => T[s ++ ab]] and a second hypothesis [T[s] => U[s]]
   matched only against the first one's conclusion *)
let chained_clause =
  let u = rvar "u" and s = svar "s" and s' = svar "s'" in
  Formula.mk_imply
    (Formula.and_of
       [
         holds r s1;
         Formula.mk_forall
           [ (Ident.Tvar "s", si) ]
           (Formula.mk_imply (holds r s) (holds t (cat s ab)));
         Formula.mk_forall
           [ (Ident.Tvar "s'", si) ]
           (Formula.mk_imply (holds t s') (holds u s'));
       ])
    (holds u (cat s1 ab))

let () =
  check "lemma: proved" (prove (lemma_clause (holds t s1)));
  check "lemma: twin T[s2] not proved" (not (prove (lemma_clause (holds t s2))));
  check "lemma: unusable facts, not proved"
    (not (prove ~usable:(fun _ -> false) (lemma_clause (holds t s1))));
  check "join: proved" (prove (join_clause ~second:true));
  check "join: twin without the second premise not proved"
    (not (prove (join_clause ~second:false)));
  check "shift: proved" (prove (shift_clause ~twin:false));
  check "shift: twin not proved" (not (prove (shift_clause ~twin:true)));
  check "chained: proved through the added fact" (prove chained_clause);
  (* the projection rewrite *)
  let ps = [ isrt; isrt ] in
  let ms = [ T_tuple.STuple ps; isrt ] in
  let m = Term.mk_var (Ident.Tvar "m") (T_tuple.STuple ms) in
  let a = ivar "a" and b = ivar "b" in
  let sel = T_tuple.mk_tuple_sel ms m 0 in
  let def = Formula.eq sel (T_tuple.mk_tuple_cons ps [ a; b ]) in
  let other = Formula.gt (T_tuple.mk_tuple_sel ps sel 0) (int 3) in
  let rewritten = LA.subst_projection_definitions [ def; other ] in
  check "projection: the other conjunct no longer mentions m"
    (match rewritten with
    | [ _; o ] -> not (Set.mem (Formula.tvs_of o) (Ident.Tvar "m"))
    | _ -> false);
  check "projection: equivalent to the original"
    (valid
       (Formula.mk_iff
          (Formula.and_of [ def; other ])
          (Formula.and_of rewritten)));
  (* mutation: a lying oracle proves the invalid twins *)
  let lies =
    List.count ~f:Fn.id
      [
        prove ~valid:liar (lemma_clause (holds t s2));
        prove ~valid:liar (join_clause ~second:false);
        prove ~valid:liar (shift_clause ~twin:true);
      ]
  in
  check
    (sprintf "mutation: a lying oracle proves %d of 3 invalid twins" lies)
    (lies = 3);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
