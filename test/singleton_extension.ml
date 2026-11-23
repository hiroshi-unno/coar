(* With [zero_unknown.candidates.singleton_extension], is a positive
 * sequence existential over a sort with a single value offered exactly the
 * one-item extensions [s ++ unit c] of the clause's sequences of that sort,
 * and nothing for a sort with more than one value?
 *
 * [SeqInstantiation.singleton_value] gives the only value of a sort that has
 * one (the empty tuple, a tuple of such) and nothing for [Int], a tuple with
 * an [Int] field or a sequence; [singleton_extension_candidates_for] offers,
 * for the free sequence variables [s] and [t] of a piece over the empty
 * tuple, [s ++ unit ()] and [t ++ unit ()], smallest first, and nothing over
 * [Int].  The verdict's sequence instantiation, given the piece
 *   len s = len t /\ ... -> exists w. len w = len s + 1
 * (the history of a closure capturing nothing, one state per produced item,
 * after one more item), builds a form instantiated at [s ++ unit ()] with
 * the switch set and none with it off.  Nothing is asked of a solver.
 *
 * Build and run with
 *   dune build test/singleton_extension.exe && ./_build/default/test/singleton_extension.exe *)

open Core
open Ast
open Ast.LogicOld
module SI = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let u = T_tuple.STuple []
let su = T_seq.SSeq u
let si = T_seq.SSeq T_int.SInt
let c = T_tuple.mk_tuple_cons [] []
let var n s = Term.mk_var (Ident.Tvar n) s
let int n = T_int.mk_int (Z.of_int n)

let () =
  check "the empty tuple has one value" (Option.is_some (SI.singleton_value u));
  check "a tuple of empty tuples has one value"
    (Option.is_some (SI.singleton_value (T_tuple.STuple [ u; u ])));
  check "Int has more than one" (Option.is_none (SI.singleton_value T_int.SInt));
  check "a tuple with an Int field has more than one"
    (Option.is_none (SI.singleton_value (T_tuple.STuple [ u; T_int.SInt ])));
  check "a sequence has more than one" (Option.is_none (SI.singleton_value su));
  let s = var "s" su and t = var "t" su and w = Ident.Tvar "w" in
  let body =
    Formula.eq
      (T_seq.mk_len u (var "w" su))
      (T_int.mk_add (T_seq.mk_len u s) (int 1))
  in
  let piece =
    Formula.or_of
      [
        Formula.mk_neg (Formula.eq (T_seq.mk_len u s) (T_seq.mk_len u t));
        Formula.exists [ (w, su) ] body;
      ]
  in
  let cands = SI.singleton_extension_candidates_for ~whole:piece u in
  let ext x = T_seq.mk_concat u x (T_seq.mk_unit u c) in
  check "s ++ unit () offered" (List.mem cands (ext s) ~equal:Stdlib.( = ));
  check "t ++ unit () offered" (List.mem cands (ext t) ~equal:Stdlib.( = ));
  check "only extensions of free sequences of the sort"
    (List.for_all cands ~f:(fun x ->
         Stdlib.( = ) x (ext s) || Stdlib.( = ) x (ext t)));
  let ipiece =
    Formula.exists
      [ (Ident.Tvar "v", si) ]
      (Formula.eq
         (T_seq.mk_len T_int.SInt (var "v" si))
         (T_seq.mk_len T_int.SInt (var "r" si)))
  in
  check "nothing over Int"
    (List.is_empty
       (SI.singleton_extension_candidates_for ~whole:ipiece T_int.SInt));
  let instantiated_at_ext on =
    SI.singleton_extension_candidates := on;
    let f = SI.instantiate piece in
    SI.singleton_extension_candidates := false;
    not
      (Set.is_empty
         (Formula.filtered_terms_of f ~f:(fun x -> Stdlib.( = ) x (ext s))))
  in
  check "instantiated at s ++ unit () with the switch"
    (instantiated_at_ext true);
  check "not instantiated there without it" (not (instantiated_at_ext false));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
