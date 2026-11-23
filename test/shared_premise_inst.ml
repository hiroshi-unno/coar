(* The zero-unknown verdict's sequence instantiation with
 * SeqInstantiation.share_premise_instances: a clause of several pieces is
 * first asked as the pieces of one instantiation of the whole clause.  The
 * clause, two pieces sharing a premise disjunct:
 *   (exists s. nth s 0 != nth w 0) \/ (x >= 0 /\ y >= 0)
 * whose pieces are [E \/ x >= 0] and [E \/ y >= 0], each piece's candidate
 * pool being that of the whole clause (only [w] and the empty sequence).
 * Checked below, nothing asked of a solver (a stub answers every form):
 *   - the instances built are the same with and without the switch;
 *   - with a stub answering valid, fewer quantifiers are instantiated with
 *     the switch than without, and the forms asked are the first forms the
 *     pieces are asked in without it, quantifier-free;
 *   - with a stub answering undecided, the forms asked without the switch
 *     are all asked after the shared ones, in the same order, so the switch
 *     cannot lose an answer they give;
 *   - a clause of one piece asks nothing new.
 *
 * Build and run with
 *   dune build test/shared_premise_inst.exe && ./_build/default/test/shared_premise_inst.exe *)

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

let se = T_int.SInt
let si = T_seq.SSeq se
let ivar n = Term.mk_var (Ident.Tvar n) T_int.SInt
let w = Term.mk_var (Ident.Tvar "w") si
let s = Ident.Tvar "s"
let nth t i = T_seq.mk_nth se t (T_int.mk_int (Z.of_int i))

let premise =
  Formula.exists [ (s, si) ]
    (Formula.neq (nth (Term.mk_var s si) 0) (nth w 0))

let geq0 t = Formula.geq t (T_int.zero ())
let clause = Formula.or_of [ premise; Formula.and_of [ geq0 (ivar "x"); geq0 (ivar "y") ] ]
let one_piece = Formula.or_of [ premise; geq0 (ivar "x") ]

(* the forms asked, the instances built and the quantifiers instantiated *)
let run ~share ~answer c =
  Inst.share_premise_instances := share;
  let asked = ref [] and insts = ref [] and calls = ref 0 in
  Inst.census :=
    Some
      (fun _ _ is ->
        incr calls;
        insts := List.map is ~f:Formula.str_of @ !insts);
  let verdict =
    Inst.prove_valid ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun f ->
        asked := f :: !asked;
        answer)
      [ c ]
  in
  Inst.census := None;
  Inst.share_premise_instances := false;
  ( verdict,
    List.rev !asked,
    Set.of_list (module String) !insts,
    !calls )

let rec binds = function
  | Formula.Bind _ -> true
  | Formula.UnaryOp (_, p, _) -> binds p
  | Formula.BinaryOp (_, p, q, _) -> binds p || binds q
  | _ -> false

let () =
  check "the clause has two pieces"
    (List.length (Inst.pieces (Evaluator.simplify (Formula.nnf_of clause))) = 2);
  let v_off, asked_off, inst_off, calls_off = run ~share:false ~answer:`Valid clause in
  let v_on, asked_on, inst_on, calls_on = run ~share:true ~answer:`Valid clause in
  check "valid either way"
    (Stdlib.( = ) v_off `Valid && Stdlib.( = ) v_on `Valid);
  check "some instance is built" (not (Set.is_empty inst_off));
  check "the same instances with and without the switch"
    (Set.equal inst_off inst_on);
  printf "     instantiation calls: off %d, on %d\n" calls_off calls_on;
  check "fewer instantiation calls with the switch" (calls_on < calls_off);
  check "two shared forms asked, quantifier-free"
    (List.length asked_on = 2 && List.for_all asked_on ~f:(Fn.non binds));
  check "they are the first forms of the pieces asked without it"
    (List.equal Stdlib.( = ) asked_on asked_off);
  let _, u_off, _, _ = run ~share:false ~answer:`Undecided clause in
  let _, u_on, _, _ = run ~share:true ~answer:`Undecided clause in
  check "undecided: the forms asked without it follow the shared one"
    (List.length u_on > List.length u_off
    && List.equal Stdlib.( = )
         (List.drop u_on (List.length u_on - List.length u_off))
         u_off);
  check "undecided: exactly one shared form before them (the first piece's)"
    (List.length u_on = List.length u_off + 1);
  let _, o_off, _, _ = run ~share:false ~answer:`Undecided one_piece in
  let _, o_on, _, _ = run ~share:true ~answer:`Undecided one_piece in
  check "one piece: nothing new asked" (List.equal Stdlib.( = ) o_off o_on);
  printf "shared_premise_inst: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
