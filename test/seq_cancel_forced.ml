(* Does eliminating a sequence binder its piece's own disequation forces, by
 * cancellation of a common prefix or suffix, fire exactly where it may, and
 * change nothing with the switch off?  A piece
 *   p ++ u != q  \/  exists s. p ++ s = q /\ len s >= 42
 * is equivalent to
 *   p ++ u != q  \/  (p ++ u = q /\ len u >= 42)
 * since where the first disjunct fails [s] is forced to be [u].  Checked
 * below, nothing asked of a solver (every form the verdict would ask is
 * recorded by a stub):
 *   - the rewrite gives exactly the instance at [u], for a prefix and for a
 *     suffix, sides either way round, and keeps the unforced binders of a
 *     multi-binder existential;
 *   - it leaves a piece alone whose disequation has another right-hand side,
 *     the other cancellation direction, or a [u] the existential itself binds;
 *   - switch on: no form instantiates [s] (the binder is gone before the
 *     candidates are enumerated); switch off: [s] is offered candidates, and
 *     the plain form is the piece's plain instantiation.
 *
 * Build and run with
 *   dune build test/seq_cancel_forced.exe && ./_build/default/test/seq_cancel_forced.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = Coordination.Coordinator.NoUnknownSeqInst

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let si = T_seq.SSeq T_int.SInt
let var n = Term.mk_var (Ident.Tvar n) si
let int n = T_int.mk_int (Z.of_int n)
let cat a b = T_seq.mk_concat T_int.SInt a b
let len = T_seq.mk_len T_int.SInt

let exists ns body =
  Formula.mk_exists (List.map ns ~f:(fun n -> (Ident.Tvar n, si))) body

let p = var "p"
and q = var "q"
and u = var "u"
and r = var "r"

let body_at x =
  Formula.mk_and (Formula.eq (cat p x) q) (Formula.geq (len x) (int 42))

let d_prefix = Formula.neq (cat p u) q
let piece = Formula.mk_or d_prefix (exists [ "s" ] (body_at (var "s")))
let expected = Formula.mk_or d_prefix (body_at u)
let cancel = Inst.cancel_forced_sequence_binders

(* every form [prove_valid] asks, and the sequence binders offered
   candidates while building them *)
let forms_asked ~switch c =
  Inst.cancel_forced_sequence_binders_before_instantiation := switch;
  let offered = ref [] in
  Inst.census :=
    Some
      (fun step choices _ ->
        if String.equal step "seq" then
          offered :=
            List.map choices ~f:(fun (x, k) -> (Ident.name_of_tvar x, k))
            @ !offered);
  let asked = ref [] in
  let r =
    Inst.prove_valid ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun f ->
        asked := f :: !asked;
        `Undecided)
      [ c ]
  in
  Inst.cancel_forced_sequence_binders_before_instantiation := false;
  Inst.census := None;
  (r, List.rev !asked, !offered)

let plain_of c =
  let piece = Ast.Evaluator.simplify (Formula.nnf_of c) in
  Inst.right_nest_concats (Inst.instantiate piece)

let () =
  check "prefix: the existential becomes its instance at u"
    (Stdlib.( = ) (cancel piece) expected);
  let swapped =
    Formula.mk_or
      (Formula.neq q (cat p u))
      (exists [ "s" ]
         (Formula.mk_and
            (Formula.eq q (cat p (var "s")))
            (Formula.geq (len (var "s")) (int 42))))
  in
  check "prefix, sides swapped: no binder is left"
    (Formula.is_quantifier_free (cancel swapped));
  let suffix =
    Formula.mk_or
      (Formula.neq (cat u p) q)
      (exists [ "s" ]
         (Formula.mk_and
            (Formula.eq (cat (var "s") p) q)
            (Formula.geq (len (var "s")) (int 42))))
  in
  check "suffix: the existential becomes its instance at u"
    (Stdlib.( = ) (cancel suffix)
       (Formula.mk_or
          (Formula.neq (cat u p) q)
          (Formula.mk_and
             (Formula.eq (cat u p) q)
             (Formula.geq (len u) (int 42)))));
  let multi =
    Formula.or_of
      [
        Formula.neq (cat p u) q;
        Formula.neq (cat q r) p;
        exists [ "s1"; "s2"; "s3" ]
          (Formula.and_of
             [
               Formula.eq (cat p (var "s1")) q;
               Formula.eq (cat q (var "s2")) p;
               Formula.geq (len (var "s3")) (len (var "s1"));
             ]);
      ]
  in
  let multi' = cancel multi in
  check "multi-binder: s1 := u and s2 := r, s3 stays bound"
    (Stdlib.( = ) multi'
       (Formula.or_of
          [
            Formula.neq (cat p u) q;
            Formula.neq (cat q r) p;
            exists [ "s3" ]
              (Formula.and_of
                 [
                   Formula.eq (cat p u) q;
                   Formula.eq (cat q r) p;
                   Formula.geq (len (var "s3")) (len u);
                 ]);
          ]));
  let other_rhs =
    Formula.mk_or (Formula.neq (cat p u) r) (exists [ "s" ] (body_at (var "s")))
  in
  check "no matching disjunct (another right-hand side): unchanged"
    (Stdlib.( = ) (cancel other_rhs) other_rhs);
  let wrong_dir =
    Formula.mk_or (Formula.neq (cat u p) q) (exists [ "s" ] (body_at (var "s")))
  in
  check "suffix disequation against a prefix conjunct: unchanged"
    (Stdlib.( = ) (cancel wrong_dir) wrong_dir);
  let shadow =
    Formula.mk_or
      (Formula.neq (cat p u) q)
      (exists [ "s"; "u" ]
         (Formula.mk_and
            (Formula.eq (cat p (var "s")) q)
            (Formula.geq (len (var "s")) (len u))))
  in
  check "u bound by the existential itself: unchanged"
    (Stdlib.( = ) (cancel shadow) shadow);
  let r_on, on, offered_on = forms_asked ~switch:true piece in
  let r_off, off, offered_off = forms_asked ~switch:false piece in
  check "answers are Undecided (nothing proved)"
    (Stdlib.( = ) r_on `Undecided && Stdlib.( = ) r_off `Undecided);
  check "on: s is never offered candidates"
    (not (List.exists offered_on ~f:(fun (x, _) -> String.equal x "s")));
  check "off: s is offered more than one candidate"
    (List.exists offered_off ~f:(fun (x, k) -> String.equal x "s" && k > 1));
  check "on: every form is quantifier-free"
    (List.for_all on ~f:(fun f -> Formula.is_quantifier_free f));
  check "off: the plain form is the piece's plain instantiation"
    (match List.last off with
    | Some f -> Stdlib.( = ) f (plain_of piece)
    | None -> false);
  let _, on2, _ = forms_asked ~switch:true other_rhs in
  let _, off2, _ = forms_asked ~switch:false other_rhs in
  check "no matching disjunct: the forms are the same on and off"
    (List.equal Stdlib.( = ) on2 off2);
  printf "seq_cancel_forced: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
