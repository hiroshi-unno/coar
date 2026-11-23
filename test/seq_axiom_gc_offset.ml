(* Is every n-th sequence-axiom fallback context ([z3.collections]'s [seq_axiom
 * = n]) preceded by a forced full major collection whatever the process-wide
 * count rule ([z3.collections]) is doing?
 *
 * Both rules at 8, one ordinary context made first so that the process-wide
 * context count runs one ahead of the fallback's own count.  Then 32 fallback
 * questions (alternately a law of native sequences and a falsehood) each make a
 * context of their own.  Under the fallback's thinning, contexts 0, 8, 16 and
 * 24 of the fallback must each be preceded by a forced collection, so the
 * process-wide count of forced collections ([new_context_full_majors]) must
 * grow by at least 4; a thinning that defers those contexts to the
 * process-wide rule forces none here (the process-wide count is then 1, 9, 17,
 * 25 at them, never a multiple of 8).  The outcomes must be the laws proved and
 * the falsehoods not.  Finally, under an override of [Int.max_value] (a forked
 * copy that lives for one question) 16 more questions force no collection.
 *
 *   dune build test/seq_axiom_gc_offset.exe && ./_build/default/test/seq_axiom_gc_offset.exe *)
open Core
open Ast
open Ast.LogicOld
module Z3i = Z3Smt.Z3interface

let es = T_int.SInt
let sq = T_seq.SSeq es
let sv name = Term.mk_var (Ident.Tvar name) sq
let a = sv "a"
let b = sv "b"
let len = T_seq.mk_len es
let cat = T_seq.mk_concat es

let law = Formula.eq (len (cat a b)) (T_int.mk_add (len a) (len b))
let falsehood = Formula.eq (len (cat a b)) (len a)

let outcome phi =
  match
    Z3i.prove_valid_by_seq_axioms ~timeout:10000 ~id:None Map.Poly.empty phi
  with
  | Z3i.SeqAxProved -> true
  | Z3i.SeqAxNotProved _ | Z3i.SeqAxDeclined _ -> false

let ask_round n =
  List.init n ~f:(fun j ->
      let proved = outcome (if j % 2 = 0 then law else falsehood) in
      Bool.equal proved (j % 2 = 0))

let () =
  Z3i.set_new_context_full_major_every 8;
  Z3i.set_seq_axiom_full_major_every 8;
  (* the ordinary context that puts the process-wide count one ahead *)
  ignore (Z3i.get_instance None [] (Hashtbl.Poly.create ()));
  let f0 = Atomic.get Z3i.new_context_full_majors in
  let c0 = Atomic.get Z3i.new_contexts in
  let right = ask_round 32 in
  let f1 = Atomic.get Z3i.new_context_full_majors in
  let c1 = Atomic.get Z3i.new_contexts in
  let right' =
    Z3i.with_new_context_full_major_every Int.max_value (fun () ->
        ask_round 16)
  in
  let f2 = Atomic.get Z3i.new_context_full_majors in
  let all_right = List.for_all (right @ right') ~f:Fn.id in
  printf "contexts made by 32 questions: %d\n" (c1 - c0);
  printf "forced collections over 32 questions: %d (at least 4 expected)\n"
    (f1 - f0);
  printf "forced collections under the no-collection override: %d\n" (f2 - f1);
  printf "laws proved and falsehoods not: %b\n" all_right;
  let ok = c1 - c0 >= 32 && f1 - f0 >= 4 && f2 = f1 && all_right in
  printf "seq_axiom_gc_offset: %s\n" (if ok then "ok" else "FAILED");
  if not ok then exit 1
