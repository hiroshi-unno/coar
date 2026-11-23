(* Do the early pins' applicability tests (coordinator field
 * zero_unknown.early_stage.pins (Early_pins require_applicable)) skip exactly the clauses and
 * pieces the pin could not have acted on, and leave every other one as it was?
 *
 * The tests, per pin:
 *   - point pin ([ScalarPin.refute ~skip_opaque ?infeasible]): a piece with a
 *     free variable at an opaque sort ([ScalarPin.opaque_sort]: an
 *     uninterpreted sort or a sort variable, a tuple with such a component, a
 *     datatype each of whose constructors takes one) is skipped before any
 *     question, since no guess can give it a closed point; a piece whose
 *     cheapest relaxation has no model is skipped after that one question;
 *   - sequence-length pin ([SeqPin.refute ?already_valid ?classify]): a clause
 *     already proved valid, and one whose relaxation the guess question shows
 *     to have no model, are left out of every question;
 *   - relation pin ([RelationPin.refute ~skip_relation_free_clauses
 *     ?cheap_infeasible]): a clause with no Boolean-valued array among its free
 *     variables is skipped before it is split, and a piece whose cheapest
 *     relaxation has no model before its relaxations are built.
 * And the point pin's [closed_pieces]: a piece with no free variable is skipped
 * without it and tried at the empty point with it (no guess asked), where a
 * closed clause false in every model is refuted and a valid one is not.
 * Checked below, with Z3 answering the guesses and the pinned questions:
 *   - opaque_sort on the base sorts, tuples, a sequence and an array of an
 *     uninterpreted sort (the datatype case is not exercised);
 *   - a piece with an opaque free variable: without the test its guesses are
 *     asked and give no closed point (nothing found), with it none is asked
 *     and nothing is found -- on a hand-made clause and on the relation pin's
 *     iterator obligation;
 *   - a piece over integers is refuted at the same point with the same guesses
 *     with the test as without, and the precheck adds one question;
 *   - a piece whose relaxation has no model: without the test guesses are
 *     asked and nothing is found, with it no guess is asked;
 *   - the sequence pin: a refutable clause beside a valid one is refuted with
 *     and without the test, and with it no question mentions the valid
 *     clause's sequence; a clause with an infeasible relaxation costs three
 *     fixed-length questions without the test (all unsatisfiable) and none
 *     with it; without either argument the questions are the old ones (same
 *     count, same answers); with a guess and no classification (the late
 *     pin's form under zero_unknown.pins.seq_lengths (Length_pin late_skips_proved))
 *     the proved clause is left out of the guesses too, with the same
 *     refutation and fewer guesses; with fixed_per_clause (coordinator field
 *     zero_unknown.pins.seq_lengths (Length_pin fixed_lengths_per_clause)) and an asker that
 *     leaves every question about both clauses undecided, the fixed lengths
 *     refute the refutable clause by a question about it alone (a
 *     countermodel), where the conjunction's three questions find nothing;
 *     one live clause gets the conjunction's questions; a valid pair is
 *     never refuted;
 *   - the cheap question asked before the exact forms ([SeqPin.cheap_first]):
 *     a clause refuted at length 0 is asked one question with a model, which
 *     the full pin also finds; a clause whose length-0 negation simplifies to
 *     false, one with no free sequence, and no clause at all are not
 *     applicable; past the size bound nothing is asked; beside a collapsed
 *     and a sequence-free clause only the live one is in the question; a
 *     clause valid only at length 0 gets no refutation (the full pin still
 *     refutes it at length 1); a valid clause whose length-0 negation the
 *     simplifier keeps is asked one question with no model; a cheap
 *     refutation is never one the full pin misses;
 *   - the relation pin: the iterator obligation is still refuted with the test
 *     and with the same pinned questions, its valid twin still not; a
 *     relation-free clause and a piece with an infeasible relaxation ask
 *     nothing with the test.
 *
 * Build and run with
 *   dune build test/pin_applicable.exe && ./_build/default/test/pin_applicable.exe *)

open Core
open Ast
open Ast.LogicOld
module SP = PCSatCommon.ScalarPin
module QP = PCSatCommon.SeqPin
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

let isrt = T_int.SInt
let ssrt = T_seq.SSeq T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let v name s = Term.mk_var (Ident.Tvar name) s
let fenv = Map.Poly.empty
let timeout = Some 5000

(* the relation pin's iterator obligation (as in test/relation_pin.ml): its
   states, items and outputs are uninterpreted sorts *)
let st = T_dt.SUS ("St", [])
let it = T_dt.SUS ("It", [])
let ou = T_dt.SUS ("Ou", [])
let sit = T_seq.SSeq it
let sou = T_seq.SSeq ou
let arr a b = T_array.SArray (a, b)
let produces = v "produces" (arr st (arr sit (arr st T_bool.SBool)))
let post = v "post" (arr it (arr ou T_bool.SBool))
let app r args = Formula.of_bool_term (T_array.mk_select_app r args)
let len_i s = T_seq.mk_len it s
let len_o s = T_seq.mk_len ou s

let pointwise ~k0 s os =
  let k = Ident.Tvar "k" in
  let kv = Term.mk_var k isrt in
  Formula.forall
    [ (k, isrt) ]
    (Formula.mk_imply
       (Formula.and_of [ Formula.geq kv (int 0); Formula.lt kv (len_o os) ])
       (app post [ T_seq.mk_nth it s (k0 kv); T_seq.mk_nth ou os kv ]))

let obligation ~k0 =
  let a = v "a" st and b = v "b" st and c = v "c" st in
  let s0 = v "s0" sit and s1 = v "s1" sit in
  let o0 = v "o0" sou and o1 = v "o1" sou and o = v "o" sou in
  let p = v "p" st and q = v "q" st and w = v "w" st in
  let u = v "u" sit and vv = v "vv" sit and t = v "t" sit in
  Formula.mk_imply
    (Formula.and_of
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
       ])
    (Formula.exists
       [ (Ident.Tvar "t", sit) ]
       (Formula.and_of
          [
            Formula.eq (len_i t) (len_o o);
            app produces [ a; t; c ];
            pointwise ~k0 t o;
          ]))

let mutated = obligation ~k0:(fun _ -> int 0)
let twin = obligation ~k0:Fn.id

(* question recorders *)
let guesses = ref []
let asks = ref []
let prechecks = ref 0

let sat_model phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout ~fresh_solver:true ~id:None fenv
      [ phi ]
  with
  | `Sat m -> Some m
  | _ -> None

let guess phi =
  guesses := phi :: !guesses;
  sat_model phi

let ask_sat phi =
  asks := phi :: !asks;
  sat_model phi

(* [ask_sat] in the three-way form [RelationPin.refute] takes; an [unsat] is
   reported as undecided, which only lets the pin ask an alternative form
   it would otherwise skip *)
let ask_verdict phi =
  match ask_sat phi with Some m -> `Sat m | None -> `Undecided

let unsat phi =
  incr prechecks;
  match
    Z3Smt.Z3interface.check_sat ~timeout ~fresh_solver:true ~id:None fenv
      [ phi ]
  with
  | `Unsat -> true
  | _ -> false

let reset () =
  guesses := [];
  asks := [];
  prechecks := 0

(* the point pin's proofs: only quantifier-free ones are asked of Z3 *)
let ask_valid phi =
  asks := phi :: !asks;
  if not (Formula.is_quantifier_free phi) then `Unknown "quantified"
  else
    match Z3Smt.Z3interface.check_valid ~timeout ~id:None fenv phi with
    | `Valid -> `Valid
    | `Invalid m -> `Invalid m
    | `Unknown r -> `Unknown r
    | `Timeout -> `Timeout
    | _ -> `Unknown "unexpected"

let scalar ?(skip_opaque = false) ?(closed_pieces = false) ?infeasible cs =
  reset ();
  SP.refute ~skip_opaque ~closed_pieces ?infeasible ~enabled:true
    ~already_valid:(fun _ -> false)
    ~guess ~ask:ask_valid cs

let () =
  print_endline "=== opaque_sort";
  let sv = Sort.SVar (Ident.Svar "a") in
  check "a sort variable is opaque" (SP.opaque_sort sv);
  check "an uninterpreted sort is opaque" (SP.opaque_sort st);
  check "int, real, bool are not"
    (not
       (List.exists [ T_int.SInt; T_real.SReal; T_bool.SBool ]
          ~f:SP.opaque_sort));
  check "a tuple with an uninterpreted component is"
    (SP.opaque_sort (T_tuple.STuple [ T_int.SInt; st ]));
  check "a tuple of integers is not"
    (not (SP.opaque_sort (T_tuple.STuple [ T_int.SInt; T_int.SInt ])));
  check "a sequence of an uninterpreted sort is not (the empty sequence)"
    (not (SP.opaque_sort sit));
  check "an array over an uninterpreted sort is not (a constant array)"
    (not (SP.opaque_sort (arr st T_bool.SBool)));

  print_endline "=== point pin: a piece with an opaque free variable";
  (* (forall s. len s >= 0) => a != 10 \/ x != y, with x, y : St *)
  let a = v "a" isrt in
  let s = v "s" ssrt in
  let hyp =
    Formula.forall
      [ (Ident.Tvar "s", ssrt) ]
      (Formula.geq (T_seq.mk_len T_int.SInt s) (int 0))
  in
  let opaque_clause =
    Formula.mk_imply hyp
      (Formula.or_of
         [ Formula.neq a (int 10); Formula.neq (v "x" st) (v "y" st) ])
  in
  let r = scalar [ opaque_clause ] in
  let off_guesses = List.length !guesses in
  check "without the test: nothing found" (Option.is_none r);
  check "  (guesses were asked)" (off_guesses > 0);
  check "  (no proof was asked: no closed point)" (List.is_empty !asks);
  let r = scalar ~skip_opaque:true ~infeasible:unsat [ opaque_clause ] in
  check "with the test: nothing found" (Option.is_none r);
  check "  and no question at all"
    (List.is_empty !guesses && List.is_empty !asks && !prechecks = 0);
  printf "     (%d guesses without the test)\n" off_guesses;
  let r = scalar [ mutated ] in
  let off_guesses = List.length !guesses in
  check "the iterator obligation, without the test: no point" (Option.is_none r);
  let r = scalar ~skip_opaque:true ~infeasible:unsat [ mutated ] in
  check "the iterator obligation, with the test: no point, no question"
    (Option.is_none r && List.is_empty !guesses && !prechecks = 0);
  printf "     (%d guesses without the test)\n" off_guesses;

  print_endline "=== point pin: a piece over integers is left as it was";
  let int_clause = Formula.mk_imply hyp (Formula.neq a (int 10)) in
  let r_off = scalar [ int_clause ] in
  let g_off = List.length !guesses and p_off = List.length !asks in
  let r_on = scalar ~skip_opaque:true ~infeasible:unsat [ int_clause ] in
  let g_on = List.length !guesses and p_on = List.length !asks in
  let point r =
    Option.map r ~f:(List.map ~f:(fun ((x, _), t) -> (Ident.name_of_tvar x, Option.map t ~f:Term.str_of)))
  in
  check "refuted without the test" (Option.is_some r_off);
  check "refuted with it, at the same point"
    (Option.is_some r_on && Stdlib.( = ) (point r_off) (point r_on));
  check "same guesses and proofs, and one precheck"
    (g_off = g_on && p_off = p_on && !prechecks = 1);

  print_endline "=== point pin: a piece whose relaxation has no model";
  let infeasible_clause =
    Formula.mk_imply hyp
      (Formula.or_of [ Formula.leq a (int 3); Formula.geq a (int 2) ])
  in
  let r = scalar [ infeasible_clause ] in
  let off_guesses = List.length !guesses in
  check "without the test: nothing found" (Option.is_none r);
  let r = scalar ~skip_opaque:true ~infeasible:unsat [ infeasible_clause ] in
  check "with the test: nothing found, no guess, one precheck"
    (Option.is_none r && List.is_empty !guesses && !prechecks = 1);
  printf "     (%d guesses without the test)\n" off_guesses;

  print_endline "=== point pin: a closed piece";
  (* exists s. len s != 0 /\ (forall k. 0 <= k < len s => s[k] > 0) /\ s[0] <= 0:
     closed and false in every model (the guard at k = 0 contradicts the
     conclusion), the shape of a Rust assumption over every sequence whose
     element guard sits in the premise of a forall; and its valid sibling
     exists s. len s = 0 *)
  let kv = v "k" isrt in
  let guard_all =
    Formula.forall
      [ (Ident.Tvar "k", isrt) ]
      (Formula.mk_imply
         (Formula.and_of
            [ Formula.geq kv (int 0); Formula.lt kv (T_seq.mk_len T_int.SInt s) ])
         (Formula.gt (T_seq.mk_nth T_int.SInt s kv) (int 0)))
  in
  let closed_false =
    Formula.exists
      [ (Ident.Tvar "s", ssrt) ]
      (Formula.and_of
         [
           Formula.neq (T_seq.mk_len T_int.SInt s) (int 0);
           guard_all;
           Formula.leq (T_seq.mk_nth T_int.SInt s (int 0)) (int 0);
         ])
  in
  let closed_true =
    Formula.exists
      [ (Ident.Tvar "s", ssrt) ]
      (Formula.eq (T_seq.mk_len T_int.SInt s) (int 0))
  in
  let r = scalar [ closed_false ] in
  check "without closed_pieces: skipped, no question"
    (Option.is_none r && List.is_empty !guesses && List.is_empty !asks);
  let r = scalar ~closed_pieces:true [ closed_false ] in
  check "with closed_pieces: refuted at the empty point, no guess"
    (Option.value_map r ~default:false ~f:List.is_empty
    && List.is_empty !guesses);
  let r = scalar ~closed_pieces:true [ closed_true ] in
  check "with closed_pieces: the valid closed clause is not refuted"
    (Option.is_none r && List.is_empty !guesses);

  print_endline "=== sequence pin";
  let t = v "t" ssrt and u = v "u" ssrt in
  let len x = T_seq.mk_len T_int.SInt x in
  let valid_clause = Formula.geq (len t) (int 0) in
  let refutable = Formula.neq (len s) (int 1) in
  let infeasible_seq =
    Formula.or_of [ Formula.lt (len u) (int 3); Formula.geq (len u) (int 3) ]
  in
  let classify phi =
    guesses := phi :: !guesses;
    match
      Z3Smt.Z3interface.check_sat ~timeout ~fresh_solver:true ~id:None fenv
        [ phi ]
    with
    | `Sat m -> `Model m
    | `Unsat -> `Unsat
    | _ -> `Undecided
  in
  let seq ?already_valid ?classify ?guess cs =
    reset ();
    QP.refute ?already_valid ?classify ?guess ~enabled:true ~ask:ask_sat cs
  in
  let mentions x phi = Set.mem (Formula.tvs_of phi) (Ident.Tvar x) in
  (* the fixed lengths alone, so that the conjunction is what is asked *)
  let r = seq [ valid_clause; refutable ] in
  let n_off = List.length !asks in
  check "a refutable clause beside a valid one, without the test: refuted"
    (Option.is_some r);
  check "  (some question mentions the valid clause's sequence)"
    (List.exists !asks ~f:(mentions "t"));
  let r = seq ~already_valid:(fun i -> i = 0) [ valid_clause; refutable ] in
  check "with the test: refuted" (Option.is_some r);
  check "  and no question mentions the valid clause's sequence"
    (List.for_all !asks ~f:(Fn.non (mentions "t")));
  printf "     (%d fixed-length questions without the test, %d with)\n" n_off
    (List.length !asks);
  let r =
    seq ~already_valid:(fun i -> i = 0) ~classify [ valid_clause; refutable ]
  in
  check "with the test and the guess: refuted" (Option.is_some r);
  check "  and no question mentions the valid clause's sequence"
    (List.for_all !asks ~f:(Fn.non (mentions "t"))
    && List.for_all !guesses ~f:(Fn.non (mentions "t")));
  (* the late pin's combination: a guess (no classification) with the proved
     clauses left out *)
  let r_off = seq ~guess [ valid_clause; refutable ] in
  let g_off = List.length !guesses in
  let r =
    seq ~already_valid:(fun i -> i = 0) ~guess [ valid_clause; refutable ]
  in
  check "the guess with the proved clause left out: refuted, as without"
    (Option.is_some r && Option.is_some r_off);
  check "  and no guess or question mentions the proved clause's sequence"
    (List.for_all !asks ~f:(Fn.non (mentions "t"))
    && List.for_all !guesses ~f:(Fn.non (mentions "t")));
  check "  and fewer guesses than without" (List.length !guesses < g_off);
  (* fixed lengths per clause: an asker that leaves undecided every question
     mentioning both clauses' sequences, as the solver can leave the
     conjunction's question while deciding each clause's *)
  let both phi = mentions "t" phi && mentions "s" phi in
  let ask_split phi =
    asks := phi :: !asks;
    if both phi then None else sat_model phi
  in
  let fixed ?(per = false) cs =
    reset ();
    QP.refute ~fixed_per_clause:per ~enabled:true ~ask:ask_split cs
  in
  let r = fixed [ valid_clause; refutable ] in
  check "fixed lengths, the conjunction undecided: nothing found"
    (Option.is_none r && List.length !asks = 3);
  (* the act-set counter [fixed-per-clause]: raised once per question about
     one clause of several, and never without the field or with one live
     clause *)
  let per_clause_events () =
    Stdlib.Hashtbl.fold
      (fun k (a : Common.PhaseTime.acc) n ->
        if String.is_suffix k ~suffix:"fixed-per-clause" then n + a.count
        else n)
      Common.PhaseTime.table 0
  in
  Common.PhaseTime.on := true;
  let e0 = per_clause_events () in
  ignore (fixed [ valid_clause; refutable ]);
  let e1 = per_clause_events () in
  ignore (fixed ~per:true [ refutable ]);
  let e2 = per_clause_events () in
  let r = fixed ~per:true [ valid_clause; refutable ] in
  let e3 = per_clause_events () in
  let n_per = List.length !asks in
  Common.PhaseTime.on := false;
  check "counter: none without the field, none with one live clause"
    (e1 = e0 && e2 = e1);
  check "counter: one per question asked about one clause of several"
    (e3 - e2 = n_per && n_per > 0);
  check "per clause: refuted, no question about both clauses"
    (Option.is_some r && List.for_all !asks ~f:(Fn.non both));
  (match r with
  | Some m ->
      check "  and the model is a countermodel of the refutable clause"
        (Option.is_some
           (sat_model
              (Formula.and_of
                 (Formula.negate refutable
                 :: List.filter_map m ~f:(fun ((x, s), t) ->
                        Option.map t ~f:(fun t ->
                            Formula.eq (Term.mk_var x s) t))))))
  | None -> ());
  let r_off = fixed [ refutable ] in
  let n_off = List.length !asks in
  let r_on = fixed ~per:true [ refutable ] in
  check "per clause, one live clause: the conjunction's questions"
    (Bool.equal (Option.is_some r_off) (Option.is_some r_on)
    && List.length !asks = n_off);
  check "per clause: a valid clause is never refuted"
    (Option.is_none (fixed ~per:true [ valid_clause; valid_clause ]));
  let r = seq ~guess [ infeasible_seq ] in
  let n_off = List.length !asks in
  check "an infeasible relaxation, without the test: nothing, three fixed lengths"
    (Option.is_none r && n_off = 3);
  let r = seq ~classify [ infeasible_seq ] in
  check "with the test: nothing, no pinned question"
    (Option.is_none r && List.is_empty !asks);
  let r1 = seq ~guess [ valid_clause; refutable ] in
  let n1 = List.length !asks and g1 = List.length !guesses in
  let r2 = seq ~guess ~already_valid:(fun _ -> false) [ valid_clause; refutable ] in
  let n2 = List.length !asks and g2 = List.length !guesses in
  check "no clause excluded: the same questions and outcome"
    (Bool.equal (Option.is_some r1) (Option.is_some r2) && n1 = n2 && g1 = g2);
  let r = seq [ refutable ] in
  check "without a guess: the fixed lengths alone refute"
    (Option.is_some r && List.length !asks = 2);

  print_endline "=== sequence pin, the cheap question first (SeqPin.cheap_first)";
  let empty_refutable = Formula.geq (len s) (int 1) in
  let shape name = function
    | `Not_applicable -> name ^ ": not applicable"
    | `Too_large n -> sprintf "%s: too large (%d)" name n
    | `Ask q -> sprintf "%s: ask (%d)" name (Formula.ast_size q)
  in
  let r = QP.cheap_first [ empty_refutable ] in
  print_endline ("     " ^ shape "refutable at length 0" r);
  check "a clause refuted at length 0: asked, and the question has a model"
    (match r with `Ask q -> Option.is_some (ask_sat q) | _ -> false);
  check "  and the same refutation the full pin finds"
    (Option.is_some (seq [ empty_refutable ]));
  check "a clause whose length-0 negation simplifies to false: not applicable"
    (Stdlib.( = ) (QP.cheap_first [ valid_clause ]) `Not_applicable);
  check "a clause with no free sequence: not applicable"
    (Stdlib.( = ) (QP.cheap_first [ int_clause ]) `Not_applicable);
  check "no clause: not applicable"
    (Stdlib.( = ) (QP.cheap_first []) `Not_applicable);
  check "past the size bound: not asked"
    (match QP.cheap_first ~max_size:1 [ empty_refutable ] with
    | `Too_large n -> n > 1
    | _ -> false);
  (match QP.cheap_first [ valid_clause; int_clause; empty_refutable ] with
  | `Ask q ->
      check "beside a collapsed and a sequence-free clause: asked about the \
             live one only"
        ((not (mentions "t" q)) && mentions "s" q && Option.is_some (ask_sat q))
  | _ -> check "beside a collapsed and a sequence-free clause: asked" false);
  (* a clause valid at length 0 but not at length 1: either the simplifier
     sees it (not applicable) or the question has no model; the full pin
     still refutes it at length 1 *)
  let valid_at_zero =
    Formula.or_of
      [ Formula.eq (len s) (int 0); Formula.geq (len s) (int 2) ]
  in
  let r = QP.cheap_first [ valid_at_zero ] in
  print_endline ("     " ^ shape "valid at length 0, refutable at 1" r);
  check "valid at length 0, refutable at 1: no refutation from the cheap question"
    (match r with `Ask q -> Option.is_none (ask_sat q) | _ -> true);
  check "  while the full pin still refutes it"
    (Option.is_some (seq [ valid_at_zero ]));
  (* a valid clause whose length-0 negation the simplifier does not decide
     (x * x < 0): the question is asked, has no model, and so the stage costs
     that one question and answers nothing, as the full pin answers nothing *)
  let x = v "x" isrt in
  let nonlinear_valid =
    Formula.or_of
      [ Formula.geq (len s) (int 1); Formula.geq (T_int.mk_mul x x) (int 0) ]
  in
  let r = QP.cheap_first [ nonlinear_valid ] in
  print_endline ("     " ^ shape "valid, not simplified at length 0" r);
  check "a valid clause the simplifier keeps: asked, and no model"
    (match r with `Ask q -> Option.is_none (ask_sat q) | _ -> false);
  check "  and the full pin finds nothing either"
    (Option.is_none (seq [ nonlinear_valid ]));
  check "the cheap question's verdicts never differ from the full pin's"
    (List.for_all [ [ empty_refutable ]; [ valid_clause ]; [ valid_at_zero ]; [ nonlinear_valid ];
                    [ valid_clause; empty_refutable ] ]
       ~f:(fun cs ->
         match QP.cheap_first cs with
         | `Ask q ->
             Option.is_none (ask_sat q) || Option.is_some (seq cs)
         | _ -> true));

  print_endline "=== relation pin";
  let rel ?(skip = false) ?cheap cs =
    reset ();
    RP.refute ~skip_relation_free_clauses:skip ?cheap_infeasible:cheap
      ~enabled:true
      ~already_valid:(fun _ -> false)
      ~guess ~ask:ask_verdict cs
  in
  let r = rel [ mutated ] in
  let n_off = List.length !asks and g_off = List.length !guesses in
  check "the iterator obligation, without the test: refuted" (Option.is_some r);
  let r = rel ~skip:true ~cheap:unsat [ mutated ] in
  check "with the test: refuted, the same guesses and pinned questions"
    (Option.is_some r && List.length !asks = n_off
    && List.length !guesses = g_off);
  let r = rel ~skip:true ~cheap:unsat [ twin ] in
  check "the valid twin, with the test: not refuted" (Option.is_none r);
  let r = rel ~skip:true ~cheap:unsat [ int_clause ] in
  check "a relation-free clause, with the test: no question"
    (Option.is_none r && List.is_empty !asks && List.is_empty !guesses
    && !prechecks = 0);
  let rv = v "r" (arr isrt T_bool.SBool) in
  let rel_infeasible =
    Formula.or_of
      [ Formula.leq a (int 3); Formula.geq a (int 2); app rv [ a ] ]
  in
  let r = rel [ rel_infeasible ] in
  let n_off = List.length !asks in
  check "an infeasible relaxation with a relation, without the test: nothing"
    (Option.is_none r);
  let r = rel ~skip:true ~cheap:unsat [ rel_infeasible ] in
  check "with the test: nothing, no pinned question, one precheck"
    (Option.is_none r && List.is_empty !asks && !prechecks = 1);
  printf "     (%d pinned questions without the test)\n" n_off;

  printf "pin_applicable: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
