(* Does the relation pin of the zero-unknown verdict (coordinator field
 * zero_unknown.pins.relations) refute a clause whose countermodel has to
 * choose a universally quantified relation, and only such a clause?
 *
 * The clause is shaped like an iterator's composition obligation.  Over
 * uninterpreted sorts of states, items and outputs, with [produces] a
 * relation state -> item sequence -> state -> Bool and [post] a relation
 * item -> output -> Bool, both free (universal):
 *   produces(a, s0, b) /\ produces(b, s1, c)
 *   /\ (forall p. produces(p, [], p))
 *   /\ (forall p u q v w. produces(p, u, q) /\ produces(q, v, w)
 *                          => produces(p, u ++ v, w))
 *   /\ (forall k. 0 <= k < len o0 => post(s0[k0], o0[k]))
 *   /\ (forall k. 0 <= k < len o1 => post(s1[k0], o1[k]))
 *   /\ len o0 = len s0 /\ len o1 = len s1 /\ o = o0 ++ o1
 *   => exists t. len t = len o /\ produces(a, t, c)
 *                /\ (forall k. 0 <= k < len o => post(t[k0], o[k]))
 * With [k0] the index [0] (the mutated form) the clause is false: take
 * s0 = [i1], s1 = [i2], o0 = [p1], o1 = [p2], post = {(i1, p1), (i2, p2)}
 * and produces the relation the hypotheses generate; the only [t] is
 * [i1, i2], and post(i1, p2) fails.  With [k0 = k] (the valid twin) the
 * clause holds, with t = s0 ++ s1.
 * Checked below:
 *   - the mutated clause is refuted, and the model names both relations;
 *   - every shape guess is quantifier-free;
 *   - the valid twin is not refuted (soundness: a model of a strengthened
 *     negation would be a countermodel of a valid clause);
 *   - with expired, a search that never expires still refutes the mutated
 *     obligation and one already expired asks nothing;
 *   - a clause with no relation, a clause already shown valid and a disabled
 *     route ask nothing;
 *   - every pinned question has no relation variable left;
 *   - with the per-piece precheck (infeasible) the mutated clause is still
 *     refuted with no more guesses and the twin still not, a precheck that
 *     proves nothing changes no guess, and one that proves every piece
 *     infeasible asks none.
 *
 * Build and run with
 *   dune build test/relation_pin.exe && ./_build/default/test/relation_pin.exe *)

open Core
open Ast
open Ast.LogicOld
module RP = PCSatCommon.RelationPin

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let st = T_dt.SUS ("St", [])
let it = T_dt.SUS ("It", [])
let ou = T_dt.SUS ("Ou", [])
let isrt = T_int.SInt
let sit = T_seq.SSeq it
let sou = T_seq.SSeq ou
let arr a b = T_array.SArray (a, b)
let produces_sort = arr st (arr sit (arr st T_bool.SBool))
let post_sort = arr it (arr ou T_bool.SBool)
let v name s = Term.mk_var (Ident.Tvar name) s
let int n = T_int.mk_int (Z.of_int n)
let produces = v "produces" produces_sort
let post = v "post" post_sort
let app r args = Formula.of_bool_term (T_array.mk_select_app r args)
let a = v "a" st
let b = v "b" st
let c = v "c" st
let s0 = v "s0" sit
let s1 = v "s1" sit
let o0 = v "o0" sou
let o1 = v "o1" sou
let o = v "o" sou
let len_i s = T_seq.mk_len it s
let len_o s = T_seq.mk_len ou s
let nth_i s k = T_seq.mk_nth it s k
let nth_o s k = T_seq.mk_nth ou s k

let pointwise ~k0 s os =
  let k = Ident.Tvar "k" in
  let kv = Term.mk_var k isrt in
  Formula.forall
    [ (k, isrt) ]
    (Formula.mk_imply
       (Formula.and_of [ Formula.geq kv (int 0); Formula.lt kv (len_o os) ])
       (app post [ nth_i s (k0 kv); nth_o os kv ]))

let clause ~k0 =
  let p = v "p" st and q = v "q" st and w = v "w" st in
  let u = v "u" sit and vv = v "vv" sit in
  let t = v "t" sit in
  let premises =
    [
      app produces [ a; s0; b ];
      app produces [ b; s1; c ];
      Formula.forall
        [ (Ident.Tvar "p", st) ]
        (app produces [ p; T_seq.mk_empty it; p ]);
      Formula.forall
        [
          (Ident.Tvar "p", st);
          (Ident.Tvar "u", sit);
          (Ident.Tvar "q", st);
          (Ident.Tvar "vv", sit);
          (Ident.Tvar "w", st);
        ]
        (Formula.mk_imply
           (Formula.and_of
              [ app produces [ p; u; q ]; app produces [ q; vv; w ] ])
           (app produces [ p; T_seq.mk_concat it u vv; w ]));
      pointwise ~k0 s0 o0;
      pointwise ~k0 s1 o1;
      Formula.eq (len_o o0) (len_i s0);
      Formula.eq (len_o o1) (len_i s1);
      Formula.eq o (T_seq.mk_concat ou o0 o1);
    ]
  in
  let conclusion =
    Formula.exists
      [ (Ident.Tvar "t", sit) ]
      (Formula.and_of
         [
           Formula.eq (len_i t) (len_o o);
           app produces [ a; t; c ];
           pointwise ~k0 t o;
         ])
  in
  Formula.mk_imply (Formula.and_of premises) conclusion

let mutated = clause ~k0:(fun _ -> int 0)
let twin = clause ~k0:Fn.id
let fenv = Map.Poly.empty
let timeout = Some 5000
let guesses = ref []
let asks = ref []

let guess phi =
  guesses := phi :: !guesses;
  match Z3Smt.Z3interface.check_sat ~timeout ~id:None fenv [ phi ] with
  | `Sat m -> Some m
  | _ -> None

let ask phi =
  asks := phi :: !asks;
  match
    Z3Smt.Z3interface.check_sat ~timeout ~fresh_solver:true ~id:None fenv
      [ phi ]
  with
  | `Sat m -> `Sat m
  | `Unsat -> `Unsat
  | _ -> `Undecided

let log =
  match Sys.getenv "RELATION_PIN_LOG" with
  | Some _ -> fun s -> print_endline (Lazy.force s)
  | None -> fun _ -> ()

let refute ?(enabled = true) ?(already_valid = fun _ -> false) ?expired
    ?infeasible cs =
  guesses := [];
  asks := [];
  RP.refute ~log ?expired ?infeasible ~enabled ~already_valid ~guess ~ask cs

let names model x =
  List.exists model ~f:(fun ((y, _), t) ->
      Ident.tvar_equal (Ident.Tvar x) y && Option.is_some t)

let no_relation_left phi =
  let fvs = Formula.tvs_of phi in
  not (Set.mem fvs (Ident.Tvar "produces") || Set.mem fvs (Ident.Tvar "post"))

let () =
  print_endline "=== the mutated obligation";
  let r = refute [ mutated ] in
  check "refuted" (Option.is_some r);
  check "the model names produces and post"
    (Option.exists r ~f:(fun m -> names m "produces" && names m "post"));
  check "every shape guess is quantifier-free"
    (List.for_all !guesses ~f:Formula.is_quantifier_free);
  check "every pinned question has no relation left"
    ((not (List.is_empty !asks)) && List.for_all !asks ~f:no_relation_left);
  printf "     (%d guesses, %d pinned questions)\n" (List.length !guesses)
    (List.length !asks);

  print_endline "=== the valid twin";
  let r = refute [ twin ] in
  check "not refuted" (Option.is_none r);
  check "  (pinned questions were asked)" (not (List.is_empty !asks));

  print_endline "=== what asks nothing";
  let plain =
    Formula.mk_imply
      (Formula.geq (len_i s0) (int 0))
      (Formula.geq (len_i s0) (int 0))
  in
  let r = refute [ plain ] in
  check "a clause with no relation"
    (Option.is_none r && List.is_empty !guesses && List.is_empty !asks);
  let r = refute ~already_valid:(fun _ -> true) [ mutated ] in
  check "a clause already shown valid"
    (Option.is_none r && List.is_empty !guesses && List.is_empty !asks);
  let r = refute ~enabled:false [ mutated ] in
  check "disabled"
    (Option.is_none r && List.is_empty !guesses && List.is_empty !asks);

  print_endline "=== a deadline (expired)";
  let r = refute ~expired:(fun () -> false) [ mutated ] in
  check "never expiring: still refuted" (Option.is_some r);
  let r = refute ~expired:(fun () -> true) [ mutated ] in
  check "already expired: nothing asked"
    (Option.is_none r && List.is_empty !guesses && List.is_empty !asks);

  print_endline "=== the per-piece precheck (infeasible)";
  let r0 = refute [ mutated ] in
  let g0 = List.length !guesses in
  let prechecks = ref [] in
  let infeasible phi =
    prechecks := phi :: !prechecks;
    match Z3Smt.Z3interface.check_sat ~timeout ~id:None fenv [ phi ] with
    | `Unsat -> true
    | _ -> false
  in
  let r = refute ~infeasible [ mutated ] in
  check "with the precheck: still refuted" (Option.is_some r && Option.is_some r0);
  check "  no more guesses than without" (List.length !guesses <= g0);
  check "  the precheck was asked, quantifier-free"
    ((not (List.is_empty !prechecks))
    && List.for_all !prechecks ~f:Formula.is_quantifier_free);
  printf "     (%d guesses against %d, %d prechecks)\n" (List.length !guesses) g0
    (List.length !prechecks);
  let r = refute ~infeasible [ twin ] in
  check "with the precheck: the twin is not refuted" (Option.is_none r);
  let r = refute ~infeasible:(fun _ -> false) [ mutated ] in
  check "a precheck that proves nothing: the same guesses, refuted"
    (Option.is_some r && List.length !guesses = g0);
  let r = refute ~infeasible:(fun _ -> true) [ mutated ] in
  check "a precheck proving every piece infeasible: no guess, no refutation"
    (Option.is_none r && List.is_empty !guesses);

  printf "passed %d of %d\n" !ok (!ok + !bad);
  if !bad > 0 then exit 1
