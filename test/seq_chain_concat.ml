(* Is a positive sequence existential offered the concatenation of two
 * sequences the piece relates by two chained applications of the relation it
 * applies the binder to, exactly where the chain is there, and nothing
 * otherwise?  The piece
 *   not q(a, x0, b) \/ not q(b, x1, c) \/ exists w. len w >= 0 /\ q(a, w, c)
 * ([q] an array read as a chain of [select]s, as a universally declared
 * relation is) is valid at [w = x0 ++ x1] once a transitivity law is added,
 * and that term occurs nowhere in it.  Checked below, nothing asked of a
 * solver (every form the verdict would ask is recorded by a stub):
 *   - the candidate function gives [x0 ++ x1] on the chain, ranked ahead of a
 *     chain whose endpoints are not the goal's;
 *   - it gives nothing on a pair whose middle arguments differ, nor for a
 *     binder whose application's endpoints are bound (a law's own binders);
 *   - switch on: some instance of [w] is the one at [x0 ++ x1]; switch off:
 *     none is, and on a piece without a chain the forms are the same on and
 *     off.
 *
 * Build and run with
 *   dune build test/seq_chain_concat.exe && ./_build/default/test/seq_chain_concat.exe *)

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
let st = T_int.SInt
let svar n = Term.mk_var (Ident.Tvar n) si
let ivar n = Term.mk_var (Ident.Tvar n) st
let cat a b = T_seq.mk_concat se a b

let q =
  Term.mk_var (Ident.Tvar "q")
    (T_array.mk_array_sort st
       (T_array.mk_array_sort si (T_array.mk_array_sort st T_bool.SBool)))

let app a s b = T_array.mk_select_app q [ a; s; b ]
let holds a s b = Formula.eq (app a s b) (T_bool.mk_true ())
let fails a s b = Formula.eq (app a s b) (T_bool.mk_false ())
let a = ivar "a" and b = ivar "b" and c = ivar "c" and d = ivar "d"
let x0 = svar "x0" and x1 = svar "x1" and y0 = svar "y0" and y1 = svar "y1"
let w = Ident.Tvar "w"

let goal_body =
  Formula.mk_and
    (Formula.geq (T_seq.mk_len se (Term.mk_var w si)) (T_int.zero ()))
    (holds a (Term.mk_var w si) c)

let goal = Formula.mk_exists [ (w, si) ] goal_body

(* a chain from [a] to [c], and one from [c] to [d] ahead of it *)
let piece =
  Formula.or_of
    [ fails c y0 d; fails d y1 a; fails a x0 b; fails b x1 c; goal ]

let broken = Formula.or_of [ fails a x0 b; fails d x1 c; goal ]
(* whether an instance applies [q] at the goal's endpoints to [x0 ++ x1] *)
let at_chain f =
  not
    (Set.is_empty
       (Formula.filtered_terms_of f ~f:(Stdlib.( = ) (app a (cat x0 x1) c))))

(* every instance built for [w] and every form [prove_valid] asks *)
let run ~switch c =
  Inst.chain_concat_candidates := switch;
  let instances = ref [] in
  Inst.census :=
    Some
      (fun step choices is ->
        if
          String.equal step "seq"
          && List.exists choices ~f:(fun (x, _) -> Ident.tvar_equal x w)
        then instances := is @ !instances);
  let asked = ref [] in
  let _ =
    Inst.prove_valid ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun f ->
        asked := f :: !asked;
        `Undecided)
      [ c ]
  in
  Inst.chain_concat_candidates := false;
  Inst.census := None;
  (!instances, List.rev !asked)

let () =
  let bound = Set.Poly.singleton w in
  let cands = Inst.chain_concat_candidates_for ~whole:piece ~bound w se goal_body in
  check "chain: x0 ++ x1 is offered first"
    (match cands with t :: _ -> Stdlib.( = ) t (cat x0 x1) | [] -> false);
  check "chain with other endpoints: y0 ++ y1 is offered after it"
    (List.mem cands (cat y0 y1) ~equal:Stdlib.( = )
    && not (Stdlib.( = ) (List.hd_exn cands) (cat y0 y1)));
  check "operands nested to the right"
    (let three =
       Formula.or_of [ fails a (cat x0 y0) b; fails b x1 c; goal ]
     in
     match
       Inst.chain_concat_candidates_for ~whole:three ~bound w se goal_body
     with
     | t :: _ -> Stdlib.( = ) t (cat x0 (cat y0 x1))
     | [] -> false);
  check "middle arguments differ: nothing offered"
    (List.is_empty
       (Inst.chain_concat_candidates_for ~whole:broken ~bound w se goal_body));
  let l0 = Ident.Tvar "l0" and l2 = Ident.Tvar "l2" in
  let law_body =
    holds (Term.mk_var l0 st) (Term.mk_var w si) (Term.mk_var l2 st)
  in
  check "endpoints bound (a law's binders): nothing offered"
    (List.is_empty
       (Inst.chain_concat_candidates_for ~whole:piece
          ~bound:(Set.Poly.of_list [ w; l0; l2 ])
          w se law_body));
  let on, _ = run ~switch:true piece in
  let off, _ = run ~switch:false piece in
  check "on: w is instantiated at x0 ++ x1"
    (List.exists on ~f:at_chain);
  check "off: no instance at x0 ++ x1"
    ((not (List.is_empty off)) && not (List.exists off ~f:at_chain));
  let _, on2 = run ~switch:true broken in
  let _, off2 = run ~switch:false broken in
  check "no chain: the forms are the same on and off"
    (List.equal Stdlib.( = ) on2 off2);
  printf "seq_chain_concat: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
