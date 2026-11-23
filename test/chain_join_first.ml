(* Does asking the chain-join forms first keep its contract?
   (SeqInstantiation.matched_forms with chain_join_forms_first, switch
   zero_unknown.chains.join.forms_first.)
 *
 * The switch only reorders a piece's matched forms: the chain-join forms
 * move from after the other matched forms to before them.  Held here, on a
 * chain of states over two halves (the transitivity shape, which has a
 * chain-join form) and on a piece without a join:
 *   - off: the forms are the matched forms followed by the chain-join forms
 *     ([chain_join_forms_of]), as before the switch existed;
 *   - on: the same forms, the chain-join ones first and the others after in
 *     their old order -- each form compared as a formula, built from the same
 *     fresh-name state so that only the order can differ;
 *   - on: a piece with no chain-join form gets exactly the switch-off list;
 *   - the first form proved by a validity oracle exists under one setting
 *     exactly when it exists under the other (a permutation proves the same
 *     pieces), and on the transitivity piece the first form asked is the
 *     chain-join form, which is valid.
 * Build and run with
 *   dune build test/chain_join_first.exe && ./_build/default/test/chain_join_first.exe *)
open Core
open Ast
open Ast.LogicOld
module Inst = Coordination.Coordinator.NoUnknownSeqInst

let fenv = Map.Poly.empty
let ok = ref 0
let bad = ref 0

let check what cond =
  if cond then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" what)

let valid phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv
      [ Formula.mk_neg phi ]
  with
  | `Unsat -> Some true
  | `Sat _ -> Some false
  | _ -> None

let int = T_int.SInt
let si = T_seq.SSeq int
let v n s = Term.mk_var (Ident.Tvar n) s
let i n = T_int.mk_int (Z.of_int n)
let nth s k = T_seq.mk_nth int s k
let len s = T_seq.mk_len int s
let neq a b = Formula.neq a b
let eq a b = Formula.eq a b
let fab = v "fab" si
let fbc = v "fbc" si
let la = v "la" int
let lb = v "lb" int
let a = v "a" int
let b = v "b" int
let c = v "c" int
let fs = Ident.Tvar "fs"
let vfs = Term.mk_var fs si

let goal =
  Formula.exists [ (fs, si) ]
    (Formula.and_of
       [
         eq (nth vfs (i 0)) a;
         eq (nth vfs (T_int.mk_add la lb)) c;
         eq (len vfs) (T_int.mk_add (T_int.mk_add la lb) (i 1));
       ])

let rest =
  [
    neq (nth fab (i 0)) a;
    neq (nth fbc lb) c;
    neq (len fab) (T_int.mk_add la (i 1));
    neq (len fbc) (T_int.mk_add lb (i 1));
    Formula.lt la (i 0);
    Formula.lt lb (i 0);
  ]

(* two chains meeting in the common middle term [b]: a transitivity piece *)
let joined =
  Inst.prepare_piece
    (Formula.or_of
       ([ neq (nth fab la) b; neq (nth fbc (i 0)) b ] @ rest @ [ goal ]))

(* the same goal with nothing chained: no chain-join form *)
let unjoined = Inst.prepare_piece (Formula.or_of (rest @ [ goal ]))

(* the process-global fresh-name counters, saved and restored so that every
   form is built from the same state and two lists can be compared by their
   formulas *)
let counters =
  Ident.
    [
      tvar_count;
      dontcare_count;
      dummy_tvar_count;
      svar_count;
      evar_count;
      rvar_count;
      pvar_count;
      parameter_cout;
      head_arg_count;
    ]

let force_each forms =
  let saved = List.map counters ~f:Atomic.get in
  List.map forms ~f:(fun form ->
      List.iter2_exn counters saved ~f:Atomic.set;
      Lazy.force form)

let forms ~first piece =
  Inst.matched_instance_chain_join_candidates := true;
  Inst.chain_join_forms_first := first;
  let fs = Inst.matched_forms ~earlier:[] piece in
  force_each fs

let joins piece =
  Inst.matched_instance_chain_join_candidates := true;
  force_each (Inst.chain_join_forms_of piece)
  |> List.map ~f:Option.some

let same = List.equal (Option.equal Stdlib.( = ))

let first_proved forms =
  List.find_map forms ~f:(function
    | Some f when Stdlib.( = ) (valid f) (Some true) -> Some f
    | _ -> None)

let () =
  Inst.matched_instance_collections_only := false;
  let off = forms ~first:false joined in
  let on = forms ~first:true joined in
  let js = joins joined in
  let n = List.length js in
  check "the transitivity piece has a chain-join form" (n > 0);
  let plain = List.take off (List.length off - n) in
  check "off: the chain-join forms come last"
    (same (List.drop off (List.length off - n)) js);
  check "on: the chain-join forms come first" (same (List.take on n) js);
  check "on: the other forms follow in their old order"
    (same (List.drop on n) plain);
  check "on: as many forms as off" (List.length on = List.length off);
  (match on with
  | Some f :: _ ->
      check "on: the first form asked is valid"
        (Stdlib.( = ) (valid f) (Some true))
  | _ -> check "on: the first form is built" false);
  check "a form proves the piece under one setting iff under the other"
    (Bool.equal
       (Option.is_some (first_proved on))
       (Option.is_some (first_proved off)));
  let off' = forms ~first:false unjoined in
  let on' = forms ~first:true unjoined in
  check "no join: no chain-join form" (List.is_empty (joins unjoined));
  check "no join: the switch changes nothing" (same on' off');
  Inst.chain_join_forms_first := false;
  Inst.matched_instance_chain_join_candidates := false;
  printf "chain_join_first: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
