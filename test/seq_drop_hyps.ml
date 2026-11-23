(* Does the array-hypothesis-dropping form of the zero-unknown verdict's
 * sequence instantiation appear exactly when its switch is on, after every
 * other form (the witness form included), and drop exactly the disjuncts it
 * should?  A piece
 *   (exists a i. a[i] > 0 /\ forall j. a[j] <> i)     -- a negated premise
 *                                                     -- over an array, at
 *                                                     -- an alternation
 *   \/ (exists b. b[0] = x /\ b[1] <> y)               -- an array existential
 *                                                     -- with no universal
 *   \/ (exists n. n > x /\ forall m. m <= n)           -- no array bound
 *   \/ x < y                                          -- the goal
 * has one disjunct of the dropped shape (the first); every other is kept.
 * Checked below, nothing asked of a solver (every form the verdict would ask
 * is recorded by a stub):
 *   - [drop_array_hypotheses_form] removes the first disjunct and keeps the
 *     other three, the goal included;
 *   - switch on: the forms asked are the switch-off forms followed by exactly
 *     the dropped form, also after the witness form when that is on;
 *   - switch off: no form lacks the first disjunct's array binder;
 *   - a piece with nothing to drop gets no further form.
 *
 * Build and run with
 *   dune build test/seq_drop_hyps.exe && ./_build/default/test/seq_drop_hyps.exe *)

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

let ii = T_int.SInt
let ai = T_array.SArray (ii, ii)
let ivar n = Term.mk_var (Ident.Tvar n) ii
let avar n = Term.mk_var (Ident.Tvar n) ai
let int n = T_int.mk_int (Z.of_int n)
let sel a i = T_array.mk_select ii ii a i

let hyp =
  Formula.mk_exists
    [ (Ident.Tvar "a", ai); (Ident.Tvar "i", ii) ]
    (Formula.mk_and
       (Formula.gt (sel (avar "a") (ivar "i")) (int 0))
       (Formula.mk_forall
          [ (Ident.Tvar "j", ii) ]
          (Formula.neq (sel (avar "a") (ivar "j")) (ivar "i"))))

let arr_ex =
  Formula.mk_exists
    [ (Ident.Tvar "b", ai) ]
    (Formula.mk_and
       (Formula.eq (sel (avar "b") (int 0)) (ivar "x"))
       (Formula.neq (sel (avar "b") (int 1)) (ivar "y")))

let int_alt =
  Formula.mk_exists
    [ (Ident.Tvar "n", ii) ]
    (Formula.mk_and
       (Formula.gt (ivar "n") (ivar "x"))
       (Formula.mk_forall [ (Ident.Tvar "m", ii) ] (Formula.leq (ivar "m") (ivar "n"))))

let goal = Formula.lt (ivar "x") (ivar "y")
let piece = Formula.or_of [ hyp; arr_ex; int_alt; goal ]
let nothing_to_drop = Formula.or_of [ arr_ex; int_alt; goal ]

let rec binders = function
  | Formula.Bind (_, senv, body, _) -> senv @ binders body
  | Formula.BinaryOp (_, p, q, _) -> binders p @ binders q
  | Formula.UnaryOp (_, p, _) -> binders p
  | _ -> []

let binds name f =
  List.exists (binders f) ~f:(fun (x, _) ->
      String.equal (Ident.name_of_tvar x) name)

(* every form [prove_valid] asks *)
let forms_asked ~witness ~drop c =
  Inst.witness_forms := witness;
  Inst.drop_array_hypotheses := drop;
  let asked = ref [] in
  let r =
    Inst.prove_valid ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun f ->
        asked := f :: !asked;
        `Undecided)
      [ c ]
  in
  Inst.witness_forms := false;
  Inst.drop_array_hypotheses := false;
  (r, List.rev !asked)

let () =
  (match Inst.drop_array_hypotheses_form piece with
  | None -> check "the form exists" false
  | Some d ->
      printf "dropped form: %s\n" (Formula.str_of d);
      check "the array hypothesis at an alternation is dropped"
        (not (binds "a" d));
      check "the array existential with no universal is kept" (binds "b" d);
      check "the integer alternation is kept" (binds "n" d && binds "m" d);
      check "the goal is kept"
        (Set.mem (Formula.fvs_of d) (Ident.Tvar "x")
        && List.length (Formula.disjuncts_list_of d) >= 3));
  check "nothing to drop: no form"
    (Option.is_none (Inst.drop_array_hypotheses_form nothing_to_drop));
  List.iter [ false; true ] ~f:(fun witness ->
      let tag = if witness then " (witness on)" else "" in
      let r_on, on = forms_asked ~witness ~drop:true piece in
      let r_off, off = forms_asked ~witness ~drop:false piece in
      check ("answers are Undecided" ^ tag)
        (Stdlib.( = ) r_on `Undecided && Stdlib.( = ) r_off `Undecided);
      check ("on: one more form than off" ^ tag)
        (List.length on = List.length off + 1);
      check ("on: the forms before the last are the off forms" ^ tag)
        (List.equal Stdlib.( = ) (List.drop_last_exn on) off);
      check ("on: the last form is the dropped form" ^ tag)
        (match (List.last on, Inst.drop_array_hypotheses_form piece) with
        | Some f, Some d -> Stdlib.( = ) f d
        | _ -> false);
      check ("off: every form still has the array hypothesis's binder" ^ tag)
        (List.for_all off ~f:(fun f ->
             binds "a" f || not (binds "b" f))));
  let _, on = forms_asked ~witness:false ~drop:true nothing_to_drop in
  let _, off = forms_asked ~witness:false ~drop:false nothing_to_drop in
  check "nothing to drop: switch on asks the switch-off forms"
    (List.equal Stdlib.( = ) on off);
  printf "seq_drop_hyps: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
