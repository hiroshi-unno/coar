(* Does [z3.collections] change only when the collector runs
 * before a sequence-axiom fallback question, never the answer?
 *
 * The same twelve fallback questions (six laws valid on native sequences, six
 * formulas false on them) are asked with the setting at 1 (the default: a full
 * major collection before each question's fresh context) and at 4, and each
 * setting twice.  The outcomes must be equal question by question across all
 * four rounds, every law proved and nothing false proved; at 1 at least one
 * major collection must complete per question, and at 4 the questions must
 * cost at least six collections fewer than at 1 (collections the runtime
 * makes on its own count on both sides).
 *
 *   dune build test/seq_axiom_gc.exe && ./_build/default/test/seq_axiom_gc.exe *)
open Core
open Ast
open Ast.LogicOld
module Z3i = Z3Smt.Z3interface

let es = T_int.SInt
let sq = T_seq.SSeq es
let v name = Term.mk_var (Ident.Tvar name) es
let sv name = Term.mk_var (Ident.Tvar name) sq
let i n = T_int.mk_int (Z.of_int n)
let cat = T_seq.mk_concat es
let unit_ = T_seq.mk_unit es
let nth = T_seq.mk_nth es
let len = T_seq.mk_len es
let a = sv "a"
let b = sv "b"
let x = v "x"
let k = v "k"
let range lo t hi = Formula.and_of [ Formula.leq lo t; Formula.lt t hi ]

let laws =
  [
    Formula.eq (len (cat a b)) (T_int.mk_add (len a) (len b));
    Formula.mk_imply (range (i 0) k (len a))
      (Formula.eq (nth (cat a b) k) (nth a k));
    Formula.eq (nth (unit_ x) (i 0)) x;
    Formula.eq (len (unit_ x)) (i 1);
    Formula.mk_imply
      (range (len a) k (T_int.mk_add (len a) (len b)))
      (Formula.eq (nth (cat a b) k) (nth b (T_int.mk_sub k (len a))));
    Formula.geq (len (cat a (unit_ x))) (i 1);
  ]

let falsehoods =
  [
    Formula.eq (len (cat a b)) (len a);
    Formula.eq (nth (cat a b) k) (nth a k);
    Formula.eq (len (unit_ x)) (i 2);
    Formula.eq (nth (unit_ x) (i 0)) (T_int.mk_add x (i 1));
    Formula.geq (len a) (i 1);
    Formula.eq (cat a b) (cat b a);
  ]

let questions =
  List.concat (List.map2_exn laws falsehoods ~f:(fun l f -> [ l; f ]))

let outcome phi =
  match
    Z3i.prove_valid_by_seq_axioms ~timeout:10000 ~id:None Map.Poly.empty phi
  with
  | Z3i.SeqAxProved -> "proved"
  | Z3i.SeqAxNotProved _ -> "not proved"
  | Z3i.SeqAxDeclined r -> "declined: " ^ r

let round every =
  Z3i.set_seq_axiom_full_major_every every;
  let before = (Gc.quick_stat ()).Gc.Stat.major_collections in
  let outs = List.map questions ~f:outcome in
  let after = (Gc.quick_stat ()).Gc.Stat.major_collections in
  (outs, after - before)

let () =
  let o1, c1 = round 1 in
  let o4, c4 = round 4 in
  let o1', c1' = round 1 in
  let o4', c4' = round 4 in
  let n = List.length questions in
  let same =
    List.for_all [ o4; o1'; o4' ] ~f:(List.equal String.equal o1)
  in
  let right =
    List.for_alli o1 ~f:(fun j o ->
        if j % 2 = 0 then String.equal o "proved"
        else not (String.equal o "proved"))
  in
  printf "outcomes equal across four rounds: %b\n" same;
  printf "laws proved and falsehoods not: %b\n" right;
  printf "major collections: every 1: %d, %d; every 4: %d, %d (%d questions)\n"
    c1 c1' c4 c4' n;
  let ok =
    same && right && c1 >= n && c1' >= n && c4 + 6 <= c1 && c4' + 6 <= c1'
  in
  printf "seq_axiom_gc: %s\n" (if ok then "ok" else "FAILED");
  if not ok then exit 1
