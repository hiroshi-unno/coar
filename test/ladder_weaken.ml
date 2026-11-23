(* Does the zero-unknown verdict's weakening of a refused question keep its
 * contract?
 *
 * [WeakenedQuery.prove_refused] (the coordinator's
 * [zero_unknown.external.weaken_refused_ms]) is handed a validity question
 * [may_not_return] refuses, drops the refused top-level conjuncts of its
 * negation and reads only an [unsat] of the rest, as a proof.  With [x] an
 * integer and [law] a universal over sequences (the refused shape), checked:
 *   - the pieces below are refused (each binds a sequence under a quantifier);
 *   - a piece valid without the law, [law => x = 3 => x >= 0], is proved;
 *   - a piece that is not valid, [law => x = 3 => x >= 4], is never proved,
 *     whatever the budget, and neither is one that is not valid only in some
 *     models of an uninterpreted constant [k], [law => x = k => x >= 0];
 *   - a piece valid only through the law, [(forall s. len s + x >= 0) => x >=
 *     0], is not proved (the weakening has nothing to say about it);
 *   - a piece whose negation has nothing but the refused conjunct is not
 *     proved;
 *   - with the switch off ([budget = None]) nothing is proved, the valid piece
 *     included, so the ladder answers as before;
 *   - every proved piece is valid: its negation is unsatisfiable, asked of a
 *     forked copy of Z3 with nothing dropped where that copy decides.
 *
 *   dune build test/ladder_weaken.exe && ./_build/default/test/ladder_weaken.exe *)

open Core
open Ast
open Ast.LogicOld
open PCSatCommon

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "FAILED: %s\n" name)

let int n = T_int.mk_int (Z.of_int n)
let seq = T_seq.SSeq T_int.SInt
let x = Ident.mk_fresh_tvar ()
let k = Ident.mk_fresh_tvar ()
let vx = Term.mk_var x T_int.SInt
let vk = Term.mk_var k T_int.SInt

(* [forall s. len (s ++ [x]) = len s + 1] *)
let law =
  let s = Ident.mk_fresh_tvar () in
  let vs = Term.mk_var s seq in
  Formula.mk_forall [ (s, seq) ]
    (Formula.eq
       (T_seq.mk_len T_int.SInt
          (T_seq.mk_concat T_int.SInt vs (T_seq.mk_unit T_int.SInt vx)))
       (T_int.mk_add (T_seq.mk_len T_int.SInt vs) (int 1)))

(* [forall s. len s + x >= 0] *)
let law_dep =
  let s = Ident.mk_fresh_tvar () in
  Formula.mk_forall [ (s, seq) ]
    (Formula.geq
       (T_int.mk_add (T_seq.mk_len T_int.SInt (Term.mk_var s seq)) vx)
       (int 0))

(* [h1 => h2 => g] as the disjunction a clause piece is *)
let piece hyps goal =
  Formula.or_of (List.map hyps ~f:Formula.mk_neg @ [ goal ])

let prove ?(budget = Some 5000) phi =
  WeakenedQuery.prove_refused ~id:None ~budget phi

(* ground truth for a proved piece, independent of the weakening: the whole
   negation unsatisfiable in a forked copy *)
let valid_in_copy phi =
  WeakenedQuery.unsat_in_copy ~id:None ~ms:10000 Map.Poly.empty
    (Formula.nnf_of (Formula.negate phi))

let () =
  let valid = piece [ law; Formula.eq vx (int 3) ] (Formula.geq vx (int 0)) in
  let invalid = piece [ law; Formula.eq vx (int 3) ] (Formula.geq vx (int 4)) in
  let open_invalid =
    piece [ law; Formula.eq vx vk ] (Formula.geq vx (int 0))
  in
  let through_law = piece [ law_dep ] (Formula.geq vx (int 0)) in
  let only_law = Formula.mk_neg law in
  check "the pieces are refused"
    (List.for_all [ valid; invalid; open_invalid; through_law ]
       ~f:Z3Smt.Z3interface.may_not_return);
  check "a piece valid without the law is proved" (prove valid);
  List.iter [ Some 1; Some 100; Some 5000; Some 60000 ] ~f:(fun budget ->
      check "an invalid piece is never proved" (not (prove ~budget invalid));
      check "a piece false for some value of an open constant is never proved"
        (not (prove ~budget open_invalid)));
  check "a piece valid only through the law is not proved"
    (not (prove through_law));
  check "a negation that is only the refused conjunct is not proved"
    (not (prove only_law));
  check "off: the valid piece is not proved" (not (prove ~budget:None valid));
  check "off: nothing is proved"
    (List.for_all [ valid; invalid; open_invalid; through_law ] ~f:(fun p ->
         not (prove ~budget:None p)));
  (* every proof is of a valid piece *)
  List.iter [ valid; invalid; open_invalid; through_law; only_law ]
    ~f:(fun p ->
      if prove p then
        check "a proved piece is valid (its whole negation unsat in a copy)"
          (valid_in_copy p));
  printf "ladder_weaken: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
