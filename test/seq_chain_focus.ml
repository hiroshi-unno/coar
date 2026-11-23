(* The chain-focused and associativity-matched forms of the zero-unknown
 * verdict's sequence instantiation (SeqInstantiation.chain_focus_forms,
 * SeqInstantiation.chain_assoc_match_forms).  Two pieces, each valid once one
 * witness and one instance of the transitivity law
 *   law: q(l0, u, l1) /\ q(l1, v, l2) => q(l0, u ++ v, l2)
 * are chosen ([q] an array read as a chain of [select]s, as a universally
 * declared relation is; the law a premise, so a positive existential over its
 * negation in the piece's normal form):
 *   chain:  not q(a, x0, b) \/ not q(b, x1, c) \/ not law
 *           \/ exists w. len w >= 0 /\ q(a, w, c)                 (w := x0 ++ x1)
 *   assoc:  not q(a, u0, b) \/ not q(b, y ++ unit d, c) \/ not law
 *           \/ (exists v i g. r(g) = false /\ q(a, v ++ unit g, i)) \/ r(d)
 *                                                (v := u0 ++ y, g := d, i := c)
 * Checked below, nothing asked of a solver (every form the verdict would ask
 * is recorded by a stub that answers undecided):
 *   - switch off: nothing new is asked, and the forms are those of the run
 *     with both switches off;
 *   - switch on: the forms asked with it off come first, in the same order,
 *     and after them come two new forms (integers left bound, then
 *     instantiated), in which no sequence is bound any more, the witness
 *     application and the law's instance at the chained pair occur, and the
 *     law is not instantiated at any other tuple;
 *   - on a piece whose chain is broken, no new form is asked.
 *
 * Build and run with
 *   dune build test/seq_chain_focus.exe && ./_build/default/test/seq_chain_focus.exe *)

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
let unit e = T_seq.mk_unit se e

let q =
  Term.mk_var (Ident.Tvar "q")
    (T_array.mk_array_sort st
       (T_array.mk_array_sort si (T_array.mk_array_sort st T_bool.SBool)))

let r = Term.mk_var (Ident.Tvar "r") (T_array.mk_array_sort st T_bool.SBool)
let app a s b = T_array.mk_select_app q [ a; s; b ]
let holds a s b = Formula.eq (app a s b) (T_bool.mk_true ())
let fails a s b = Formula.eq (app a s b) (T_bool.mk_false ())
let r_is t v = Formula.eq (T_array.mk_select_app r [ t ]) (v ())
let a = ivar "a" and b = ivar "b" and c = ivar "c" and d = ivar "d"
let x0 = svar "x0" and x1 = svar "x1" and u0 = svar "u0" and y = svar "y"

(* the negated law, as the normal form of the piece writes a premise law *)
let not_law =
  let l0 = Ident.Tvar "l0" and l1 = Ident.Tvar "l1" and l2 = Ident.Tvar "l2" in
  let u = Ident.Tvar "lu" and v = Ident.Tvar "lv" in
  let iv x = Term.mk_var x st and sv x = Term.mk_var x si in
  Formula.mk_exists
    [ (l0, st); (u, si); (l1, st); (v, si); (l2, st) ]
    (Formula.and_of
       [
         fails (iv l0) (cat (sv u) (sv v)) (iv l2);
         holds (iv l0) (sv u) (iv l1);
         holds (iv l1) (sv v) (iv l2);
       ])

let w = Ident.Tvar "w"

let chain_goal =
  Formula.mk_exists [ (w, si) ]
    (Formula.mk_and
       (Formula.geq (T_seq.mk_len se (Term.mk_var w si)) (T_int.zero ()))
       (holds a (Term.mk_var w si) c))

let chain_piece =
  Formula.or_of [ fails a x0 b; fails b x1 c; not_law; chain_goal ]

let chain_broken =
  Formula.or_of [ fails a x0 b; fails d x1 c; not_law; chain_goal ]

let assoc_existential =
  let v = Ident.Tvar "v" and i = Ident.Tvar "i" and g = Ident.Tvar "g" in
  let gv = Term.mk_var g st in
  Formula.mk_exists
    [ (v, si); (i, st); (g, st) ]
    (Formula.mk_and
       (r_is gv T_bool.mk_false)
       (holds a (cat (Term.mk_var v si) (unit gv)) (Term.mk_var i st)))

let assoc_piece =
  Formula.or_of
    [
      fails a u0 b;
      fails b (cat y (unit d)) c;
      not_law;
      assoc_existential;
      r_is d T_bool.mk_true;
    ]

let assoc_broken =
  Formula.or_of
    [
      fails a u0 b;
      fails c (cat y (unit d)) c;
      not_law;
      assoc_existential;
      r_is d T_bool.mk_true;
    ]

(* every form [prove_valid] asks, the stub answering undecided *)
let asked ~focus ~assoc piece =
  Inst.chain_focus_forms := focus;
  Inst.chain_assoc_match_forms := assoc;
  let acc = ref [] in
  let _ =
    Inst.prove_valid ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun f ->
        acc := f :: !acc;
        `Undecided)
      [ piece ]
  in
  Inst.chain_focus_forms := false;
  Inst.chain_assoc_match_forms := false;
  List.rev !acc

let rec binds_seq = function
  | Formula.Bind (_, senv, body, _) ->
      List.exists senv ~f:(fun (_, s) -> Stdlib.( = ) s si) || binds_seq body
  | Formula.UnaryOp (_, p, _) -> binds_seq p
  | Formula.BinaryOp (_, p, q, _) -> binds_seq p || binds_seq q
  | _ -> false

let occurs t f =
  not (Set.is_empty (Formula.filtered_terms_of f ~f:(Stdlib.( = ) t)))

(* the applications of [q] from [a] whose middle argument is a
   concatenation, rebuilt as terms *)
let law_apps f =
  List.filter_map (Inst.select_chains f) ~f:(function
    | h, [ a'; (Term.FunApp (T_seq.SqConcat _, _, _) as s); e ]
      when Stdlib.( = ) h q && Stdlib.( = ) a' a ->
        Some (app a' s e)
    | _ -> None)

let () =
  let run name piece broken ~focus ~assoc ~witness ~law =
    let base = asked ~focus:false ~assoc:false piece in
    let on = asked ~focus ~assoc piece in
    let other = asked ~focus:(not focus) ~assoc:(not assoc) piece in
    check (name ^ ": the forms asked off come first, in order")
      (List.length on > List.length base
      && List.equal Stdlib.( = ) (List.take on (List.length base)) base);
    let fresh = List.drop on (List.length base) in
    check (name ^ ": two new forms") (List.length fresh = 2);
    check (name ^ ": no sequence bound in the new forms")
      (List.for_all fresh ~f:(Fn.non binds_seq));
    check (name ^ ": the witness and the law instance occur in the first")
      (match fresh with
      | f :: _ -> occurs witness f && occurs law f
      | [] -> false);
    check (name ^ ": the law is instantiated at no other tuple")
      (match fresh with
      | f :: _ ->
          List.for_all (law_apps f) ~f:(Stdlib.( = ) law)
      | [] -> false);
    check (name ^ ": off, none of the base forms is the new one")
      (not (List.exists base ~f:(fun f -> List.mem fresh f ~equal:Stdlib.( = ))));
    check (name ^ ": the other switch alone adds nothing here")
      (List.equal Stdlib.( = ) other base);
    check (name ^ ": broken chain, nothing new")
      (List.equal Stdlib.( = )
         (asked ~focus ~assoc broken)
         (asked ~focus:false ~assoc:false broken))
  in
  run "chain-focus" chain_piece chain_broken ~focus:true ~assoc:false
    ~witness:(app a (cat x0 x1) c) ~law:(app a (cat x0 x1) c);
  run "assoc-match" assoc_piece assoc_broken ~focus:false ~assoc:true
    ~witness:(app a (cat u0 (cat y (unit d))) c)
    ~law:(app a (cat u0 (cat y (unit d))) c);
  printf "seq_chain_focus: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
