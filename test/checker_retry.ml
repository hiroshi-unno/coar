(* Does the sat-side solution checker's retry of an undecided constraint pass only valid
 * constraints?
 *
 * [WitnessChecker.check_sat_solution ~retry:true] asks a constraint the default Z3 query leaves
 * undecided once more, of Z3 under a variable-eliminating tactic and of cvc5 with enumerative
 * instantiation, and reads only an [unsat] of the negation.  What is held:
 *
 *   - the hard constraint below is valid and is left undecided by the checker's default query at
 *     its 5 s budget (reported as a note, not a failure, if a Z3 update starts deciding it: the
 *     constraint then no longer exercises the retry);
 *   - the retry passes it, and an easier valid constraint is decided by the in-process Z3 route
 *     alone and by the Z3 process route alone;
 *   - the retry does not pass an invalid variant of it, by either route;
 *   - with its wall-clock budget spent, the whole check passes and fails nothing and reports
 *     every constraint unchecked for that reason;
 *   - the instance stage ([valid_by_instances]) passes a constraint one instance proves, passes
 *     nothing once its wall-clock budget is spent, does not attempt a constraint past its size
 *     bound, and does not pass an invalid variant;
 *   - with the matched-instance forms ([valid_by_instances ?matched]), the stage passes a
 *     constraint one premise-lemma instance at the goal's terms proves, which the deep forms
 *     alone do not, and a two-piece constraint under a shared premise; it passes neither an
 *     invalid variant nor [A /\ B] or [B /\ A] where [B]'s aligned form (with [A] as its
 *     hypothesis) is valid but [A] is not; and a piece its first round leaves unproved is
 *     proved in a later round by the long ask, and by none when no round proves it;
 *   - over one problem holding the three, the report with the retry off and on agrees on what is
 *     failed, the retry passes at least what is passed without it and leaves nothing unchecked,
 *     and without the switch the report is the one the retry-off call gives.
 *
 * The hard constraint: every element of [s] exceeds [n], and [t = s ++ [n + 1]], so every
 * element of [t] exceeds [n].  Z3 (4.15.2) times out on its negation; cvc5 --enum-inst answers
 * [unsat].
 *
 * Build and run from the repository root (cvc5 and z3 are looked up as ./cvc5 and ./z3, then on
 * PATH) with
 *   dune build test/checker_retry.exe && ./_build/default/test/checker_retry.exe *)

open Core
open Ast
open Ast.LogicOld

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
let int n = T_int.mk_int (Z.of_int n)
let v name srt = (Ident.Tvar name, srt)
let var (x, srt) = Term.mk_var x srt
let s = v "s" si
let t = v "t" si
let n = v "n" T_int.SInt
let k = v "k" T_int.SInt

let every_above q =
  Formula.mk_forall [ k ]
  @@ Formula.or_of
       [
         Formula.lt (var k) (int 0);
         Formula.geq (var k) (T_seq.mk_len T_int.SInt (var q));
         Formula.gt (T_seq.mk_nth T_int.SInt (var q) (var k)) (var n);
       ]

let appended last =
  Formula.mk_imply
    (Formula.mk_and (every_above s)
       (Formula.eq (var t)
          (T_seq.mk_concat T_int.SInt (var s) (T_seq.mk_unit T_int.SInt last))))
    (every_above t)

let hard = appended (T_int.mk_add (var n) (int 1))
let hard_bad = appended (var n)

(* (forall m. m != i + j \/ m*m*m >= c) => (i + j)^3 >= c: decided at once by elimination *)
let i = v "i" T_int.SInt
let j = v "j" T_int.SInt
let c = v "c" T_int.SInt
let m = v "m" T_int.SInt
let cube x = T_int.mk_mul x (T_int.mk_mul x x)
let sum = T_int.mk_add (var i) (var j)

let easy =
  Formula.mk_imply
    (Formula.mk_forall [ m ]
       (Formula.mk_or
          (Formula.neq (var m) sum)
          (Formula.geq (cube (var m)) (var c))))
    (Formula.geq (cube sum) (var c))

let simple_bad = Formula.gt (var n) (int 0)

(* (every element of s exceeds n) => (s non-empty => its first does): proved
   by the instance k = 0 of the premise *)
let first_above =
  Formula.mk_imply (every_above s)
    (Formula.or_of
       [
         Formula.leq (T_seq.mk_len T_int.SInt (var s)) (int 0);
         Formula.gt (T_seq.mk_nth T_int.SInt (var s) (int 0)) (var n);
       ])

let first_above_bad =
  Formula.mk_imply (every_above s)
    (Formula.gt (T_seq.mk_nth T_int.SInt (var s) (int 0)) (var n))

let () =
  let fenv = get_fenv () in
  (match
     Z3Smt.Z3interface.check_sat ~timeout:PCSat.WitnessChecker.timeout ~id:None
       fenv
       [ PCSat.WitnessChecker.split_seq_reads @@ Formula.negate hard ]
   with
  | `Unsat ->
      printf "note the default query now decides the hard constraint\n"
  | _ -> check "the default query leaves the hard constraint undecided" true);
  check "retry passes the hard valid constraint"
    (PCSat.WitnessChecker.valid_by_stronger_routes ~id:None hard);
  check "retry does not pass the invalid variant"
    (not (PCSat.WitnessChecker.valid_by_stronger_routes ~id:None hard_bad));
  check "the Z3 route alone decides the easy constraint"
    (match
       Z3Smt.Z3interface.check_sat_by_elimination ~timeout:5000 ~id:None fenv
         [ Formula.negate easy ]
     with
    | `Unsat -> true
    | _ -> false);
  let text_of phi =
    Z3Smt.Z3interface.elimination_query_text ~id:None fenv [ Formula.negate phi ]
  in
  check "the Z3 process route alone decides the easy constraint"
    (PCSat.WitnessChecker.unsat_by_z3_process (text_of easy));
  check "the Z3 process route does not decide the invalid variant"
    (not (PCSat.WitnessChecker.unsat_by_z3_process (text_of hard_bad)));
  check "the cvc5 route alone decides the hard constraint"
    (PCSat.WitnessChecker.unsat_by_cvc5 (text_of hard));
  check "the cvc5 route does not decide the invalid variant"
    (not (PCSat.WitnessChecker.unsat_by_cvc5 (text_of hard_bad)));
  let senv =
    Map.Poly.of_alist_exn [ s; t; n; i; j; c ]
  in
  let pcsp =
    PCSP.Problem.of_old_formulas
      (Set.Poly.of_list
         [ (senv, hard); (senv, easy); (Map.Poly.of_alist_exn [ n ], simple_bad) ])
  in
  (* Each report is taken in a Z3 context of its own (a solver instance is
     pooled per id): whether the default query decides the hard constraint
     within its budget can depend on what the context was asked before -- with
     one shared context the retry-off report, taken after the retry-on one,
     passed it in one run where the report without the switch did not. *)
  let report id retry =
    PCSat.WitnessChecker.check_sat_solution ?retry ~id:(Some id) pcsp
      Map.Poly.empty
  in
  let unchecked (r : PCSat.WitnessChecker.report) =
    List.sum (module Int) r.unchecked ~f:snd
  in
  let off = report 1 (Some false) in
  let on = report 2 (Some true) in
  let default = report 3 None in
  printf "off: %s\non:  %s\ndefault: %s\n"
    (PCSat.WitnessChecker.str_of_report "sat" off)
    (PCSat.WitnessChecker.str_of_report "sat" on)
    (PCSat.WitnessChecker.str_of_report "sat" default);
  check "the invalid constraint is failed with the retry off and on"
    (List.length off.failed = 1 && List.length on.failed = 1);
  check "the retry passes at least what is passed without it"
    (on.passed >= off.passed);
  check "the retry leaves nothing unchecked" (unchecked on = 0);
  (* Whether the default query decides the hard constraint within its budget
     varies between contexts (under Z3 5.1.0 the retry-off report passed it in
     one context where the report without the switch left it undecided), so
     the two reports are compared up to that: the same failures, the same
     number of constraints, and anything left unchecked left so only because
     the default query did not decide it -- never a retry route's verdict. *)
  check "without the switch the report is the retry-off one"
    (List.length default.failed = List.length off.failed
    && default.passed + unchecked default = off.passed + unchecked off
    && List.for_all default.unchecked ~f:(fun (reason, _) ->
           String.equal reason "Z3 undecided"));
  (* the instance stage stops asking once its own wall-clock budget is spent:
     with none left it asks nothing, so it passes nothing it could otherwise
     have proved, and it never passes an invalid constraint either way *)
  let spent =
    PCSat.WitnessChecker.check_sat_solution ~retry:true ~budget_s:0.
      ~id:(Some 4) pcsp Map.Poly.empty
  in
  check "with its budget spent the check passes and fails nothing"
    (spent.passed = 0
    && List.is_empty spent.failed
    && List.equal Stdlib.( = ) spent.unchecked [ ("checker budget spent", 3) ]);
  check "the instance stage passes a constraint one instance proves"
    (PCSat.WitnessChecker.valid_by_instances ~id:None first_above);
  check "the instance stage passes nothing once its budget is spent"
    (not
       (PCSat.WitnessChecker.valid_by_instances ~budget_s:0. ~id:None
          first_above));
  (* the same constraint with a premise of 30,000 more atoms, which takes
     it past the size the stage attempts *)
  let padded =
    Formula.mk_imply
      (Formula.and_of
         (every_above s
         :: List.init 30_000 ~f:(fun i -> Formula.geq (var n) (int (-i)))))
      (Formula.or_of
         [
           Formula.leq (T_seq.mk_len T_int.SInt (var s)) (int 0);
           Formula.gt (T_seq.mk_nth T_int.SInt (var s) (int 0)) (var n);
         ])
  in
  check "the instance stage does not attempt a constraint past its size"
    (Formula.ast_size padded > PCSat.WitnessChecker.instance_large_nodes
    && not (PCSat.WitnessChecker.valid_by_instances ~id:None padded));
  check "the instance stage does not pass an invalid variant"
    (not (PCSat.WitnessChecker.valid_by_instances ~id:None first_above_bad));
  (* A solution whose tree is exponential in its size in memory: [b] is
     conjoined with itself [depth] times, sharing both halves physically, the
     shape predicate elimination leaves when it substitutes one definition into
     the next.  Its tree has about [2^depth] nodes, so any walk of it does not
     return. *)
  let x = v "x" T_int.SInt in
  let base =
    Logic.ExtTerm.of_old_formula
      (Formula.mk_or (Formula.geq (var x) (int 0)) (Formula.lt (var x) (int 0)))
  in
  let chain depth =
    Fn.apply_n_times ~n:depth (fun b -> Logic.BoolTerm.and_of [ b; b ]) base
  in
  let sol_of depth =
    Map.Poly.singleton (Ident.Tvar "P")
      (Logic.Term.mk_lambda
         [ (fst x, Logic.ExtTerm.of_old_sort T_int.SInt) ]
         (chain depth))
  in
  check "the bounded size equals the size under the bound"
    (let t = chain 4 in
     Logic.Term.ast_size_up_to 1_000 t = Logic.Term.ast_size t);
  check "the bounded size of a shared chain stops one past the bound"
    (Logic.Term.ast_size_up_to 1_000 (chain 60) = 1_001);
  let pv = Ident.Tvar "P" in
  let psenv =
    Map.Poly.singleton pv
      (Logic.Sort.mk_arrow
         (Logic.ExtTerm.of_old_sort T_int.SInt)
         (Logic.ExtTerm.of_old_sort T_bool.SBool))
  in
  let papp =
    Logic.Term.mk_apps (Logic.Term.mk_var pv)
      [ Logic.Term.mk_var (fst n) ]
  in
  let nsenv = Map.Poly.singleton (fst n) (Logic.ExtTerm.of_old_sort T_int.SInt) in
  let ppcsp =
    PCSP.Problem.of_formulas
      ~params:(PCSP.Params.make psenv)
      (Set.Poly.of_list
         [ (nsenv, papp); (nsenv, Logic.ExtTerm.of_old_formula simple_bad) ])
  in
  let small =
    PCSat.WitnessChecker.check_sat_solution ~id:(Some 5) ppcsp (sol_of 3)
  in
  check "a solution within the size bound is substituted and checked"
    (small.passed = 1 && List.length small.failed = 1
    && List.is_empty small.unchecked);
  (* past the bound the constraint mentioning the solution is left unchecked
     with its reason, never passed or failed, and the constraint that does
     not mention it is still checked *)
  let big =
    PCSat.WitnessChecker.check_sat_solution ~id:(Some 6) ppcsp (sol_of 60)
  in
  check "a constraint too large once substituted is unchecked, not decided"
    (big.passed = 0 && List.length big.failed = 1
    && List.equal Stdlib.( = ) big.unchecked
         [ ("constraint too large once the solution is substituted", 1) ]);
  (* the tidying before the check keeps a definition past its bound as it is,
     physically, and tidies one within it *)
  let quantified =
    Logic.Term.mk_lambda
      [ (fst x, Logic.ExtTerm.of_old_sort T_int.SInt) ]
      (Logic.ExtTerm.of_old_formula
         (Formula.mk_exists [ m ] (Formula.eq (var m) (var x))))
  in
  let big_def = Map.Poly.find_exn (sol_of 60) pv in
  let t60 =
    match
      PCSat.Solver.tidy_solution
        (PCSP.Problem.Sat
           (Map.Poly.of_alist_exn
              [ (pv, big_def); (Ident.Tvar "Q", quantified) ]))
    with
    | PCSP.Problem.Sat s -> s
    | _ -> assert false
  in
  check "the tidying keeps a definition past its bound as it is"
    (phys_equal (Map.Poly.find_exn t60 pv) big_def);
  check "the tidying still eliminates the quantifier of a small definition"
    (not (phys_equal (Map.Poly.find_exn t60 (Ident.Tvar "Q")) quantified));
  check "with its wall clock spent the tidying keeps every definition"
    (match
       PCSat.Solver.tidy_solution ~budget_s:0.
         (PCSP.Problem.Sat (Map.Poly.singleton (Ident.Tvar "Q") quantified))
     with
    | PCSP.Problem.Sat s -> phys_equal (Map.Poly.find_exn s (Ident.Tvar "Q")) quantified
    | _ -> false);
  (* The matched-instance forms ([valid_by_instances ?matched]).  [hist] is a
     one-piece constraint whose proof is one instance of a premise lemma at
     the terms the goal writes -- [forall h x y k. 0 <= k <= len x =>
     q (h ++ x[0..k]) => q (h ++ (x ++ y)[0..k + len y])] with [q] an
     uninterpreted relation -- beside a read [h0[0] = e] that only admits the
     constraint to the stage; the deep forms do not prove it and the matched
     form does.  [A /\ B] below is two pieces where [B]'s aligned
     earlier-pieces form is valid but [A] is not: the stage must not pass
     it, since that form proves [B] only where [A] holds. *)
  let sq = v "q" (T_array.mk_array_sort si T_bool.SBool) in
  let q_of t =
    Formula.eq (T_array.mk_select_app (var sq) [ t ]) (T_bool.mk_true ())
  in
  let cat a b = T_seq.mk_concat T_int.SInt a b in
  let len x = T_seq.mk_len T_int.SInt x in
  let prefix x k = T_seq.mk_extract T_int.SInt x (int 0) k in
  let lh = v "lh" si and lx = v "lx" si and ly = v "ly" si in
  let lk = v "lk" T_int.SInt in
  let lemma =
    Formula.mk_forall [ lh; lx; ly; lk ]
      (Formula.or_of
         [
           Formula.lt (var lk) (int 0);
           Formula.gt (var lk) (len (var lx));
           Formula.mk_neg (q_of (cat (var lh) (prefix (var lx) (var lk))));
           q_of
             (cat (var lh)
                (prefix (cat (var lx) (var ly))
                   (T_int.mk_add (var lk) (len (var ly)))));
         ])
  in
  let h0 = v "h0" si and a = v "a" si and b = v "b" si in
  let k0 = v "k0" T_int.SInt and e = v "e" T_int.SInt in
  let read = Formula.eq (T_seq.mk_nth T_int.SInt (var h0) (int 0)) (var e) in
  let history concl =
    Formula.mk_imply lemma
      (Formula.or_of
         [
           Formula.lt (var k0) (int 0);
           Formula.gt (var k0) (len (var a));
           Formula.mk_neg (q_of (cat (var h0) (prefix (var a) (var k0))));
           concl;
           read;
         ])
  in
  let hist =
    history
      (q_of
         (cat (var h0)
            (prefix (cat (var a) (var b)) (T_int.mk_add (var k0) (len (var b))))))
  in
  (* the goal's conclusion not what the lemma gives *)
  let hist_bad = history (q_of (cat (var h0) (prefix (cat (var b) (var a)) (var k0)))) in
  check "matched: the deep forms alone do not prove the lemma-instance constraint"
    (not (PCSat.WitnessChecker.valid_by_instances ~id:None hist));
  check "matched: the matched form proves it"
    (PCSat.WitnessChecker.valid_by_instances ~matched:(false, None) ~id:None hist);
  check "matched: with the aligned forms too, it is proved"
    (PCSat.WitnessChecker.valid_by_instances ~matched:(true, None) ~id:None hist);
  check "matched: an invalid variant is not passed"
    (not
       (PCSat.WitnessChecker.valid_by_instances ~matched:(true, None) ~id:None
          hist_bad));
  (* A over its own z, [p z => g z = 0 => fa z >= 1], not valid; B over c,
     [p c => 0 = g c => pp2 c => exists w. pp2 w /\ forall k. k != w \/ fa k
     >= 1], valid where A holds (w := c); each with the read beside it *)
  let ia = T_array.mk_array_sort T_int.SInt T_int.SInt in
  let ib = T_array.mk_array_sort T_int.SInt T_bool.SBool in
  let p = v "p" ib and pp2 = v "pp2" ib and g = v "g" ia and fa = v "fa" ia in
  let holds arr x =
    Formula.eq (T_array.mk_select_app (var arr) [ x ]) (T_bool.mk_true ())
  in
  let at arr x = T_array.mk_select_app (var arr) [ x ] in
  let z = v "z" T_int.SInt and c = v "c" T_int.SInt in
  let aw = v "aw" T_int.SInt and ak = v "ak" T_int.SInt in
  let piece_a =
    Formula.or_of
      [
        Formula.mk_neg (holds p (var z));
        Formula.neq (at g (var z)) (int 0);
        Formula.geq (at fa (var z)) (int 1);
        read;
      ]
  in
  let piece_b =
    Formula.or_of
      [
        Formula.mk_neg (holds p (var c));
        Formula.neq (int 0) (at g (var c));
        Formula.mk_neg (holds pp2 (var c));
        Formula.mk_exists [ aw ]
          (Formula.and_of
             [
               holds pp2 (var aw);
               Formula.mk_forall [ ak ]
                 (Formula.or_of
                    [
                      Formula.neq (var ak) (var aw);
                      Formula.geq (at fa (var ak)) (int 1);
                    ]);
             ]);
        read;
      ]
  in
  check "aligned: B's aligned form (A as its hypothesis) is valid"
    (List.exists
       (Coordination.Coordinator.NoUnknownSeqInst.earlier_pieces_form
          ~aligned:true ~hyp_budget:None ~earlier:[ piece_a ] piece_b)
       ~f:(fun f ->
         match
           Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None
             Map.Poly.empty
             [ Formula.nnf_of (Formula.negate (Lazy.force f)) ]
         with
         | `Unsat -> true
         | _ -> false));
  check "aligned: A /\\ B is not passed, A being unproved"
    (not
       (PCSat.WitnessChecker.valid_by_instances ~matched:(true, None) ~id:None
          (Formula.mk_and piece_a piece_b)));
  check "aligned: B /\\ A is not passed either, A being unproved"
    (not
       (PCSat.WitnessChecker.valid_by_instances ~matched:(true, None) ~id:None
          (Formula.mk_and piece_b piece_a)));
  (* a shared premise H = forall z. p z /\ g z = 0 => fa z >= 1 makes A's
     piece valid; B's piece, first in the order, is proved with A's *)
  let hz = v "hz" T_int.SInt in
  let not_h =
    Formula.mk_exists [ hz ]
      (Formula.and_of
         [
           holds p (var hz);
           Formula.eq (at g (var hz)) (int 0);
           Formula.lt (at fa (var hz)) (int 1);
         ])
  in
  let with_h = Formula.mk_or not_h (Formula.mk_and piece_b piece_a) in
  let r_on =
    PCSat.WitnessChecker.valid_by_instances ~matched:(true, None) ~id:None with_h
  in
  check "matched: a valid two-piece constraint under a shared premise is passed"
    r_on;
  check "matched: the deep forms alone do not pass it"
    (not (PCSat.WitnessChecker.valid_by_instances ~id:None with_h));
  (* the rounds: a piece the first round leaves unproved is deferred and
     asked again by [ask_long], not the end of the attempt *)
  let module Inst = Coordination.Coordinator.NoUnknownSeqInst in
  let z3_valid form =
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None
        (get_fenv ()) [ Formula.nnf_of (Formula.negate form) ]
    with
    | `Unsat -> `Valid
    | `Sat m -> `Invalid m
    | _ -> `Undecided
  in
  let never _ = `Undecided in
  let two = Formula.mk_and hist hist in
  check "rounds: a piece the first round leaves is proved in a later round"
    (match
       Inst.prove_valid_deep ~matched:(false, None) ~ask:never ~ask_long:z3_valid
         two
     with
    | `Valid -> true
    | `Unproved _ -> false);
  check "rounds: nothing proved when no round proves it"
    (match
       Inst.prove_valid_deep ~matched:(false, None) ~ask:never ~ask_long:never two
     with
    | `Valid -> false
    | `Unproved _ -> true);
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
