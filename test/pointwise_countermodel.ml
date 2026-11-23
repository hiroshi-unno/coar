(* The instance behind zero_unknown.pins.pointwise_array_countermodels
 * ([SeqInstantiation.pointwise_array_instance]), checked on a small copy of
 * the shape it was built for: a clause, read as valid when it holds for every
 * value of its free variables, whose premise defines a FREE array pointwise
 * over a range, written in the disjunctive form a clause takes:
 *   P(x)   = forall i. i < 0 \/ i >= n \/ x[i] = i
 *   bad    = not P(x) \/ n <= 0 \/ x[n - 1] != n - 1     (refuted: n = 1, x = id)
 *   good   = not P(x) \/ n <= 0 \/ x[n - 1] = n - 1      (valid)
 * and the same with the premise's equation spelled as the disequation the
 * negation normal form gives ([x[i] != i] under a negated universal).
 *
 * Checked:
 *   - an instance exists for both spellings, binds [x] to a lambda, and
 *     leaves [x] free nowhere;
 *   - the instance of [bad] has a countermodel (Z3), and that model with [x]
 *     at the lambda, substituted into [not bad], closes it and leaves it
 *     satisfiable (Z3), while [x] at a constant array does not;
 *   - the instance of [good] has no countermodel, so nothing is refuted;
 *   - Z3 finds no model of the clause closed over [x] together with the
 *     negated instance, for both clauses and both spellings (a validity
 *     question over an array universal that Z3 does not decide, so only the
 *     absence of a countermodel is checked);
 *   - no free array, or a free array with no pointwise equation: no instance;
 *   - [pointwise_witness_candidates] without [~neq] reads nothing off a
 *     disequation, as before the switch existed.
 *
 * Build and run with
 *   dune build test/pointwise_countermodel.exe && ./_build/default/test/pointwise_countermodel.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad_count = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad_count;
    printf "FAIL %s\n" name)

let isrt = T_int.SInt
let asrt = T_array.mk_array_sort isrt isrt
let int v = T_int.mk_int (Z.of_int v)
let var name s = (Ident.Tvar name, Term.mk_var (Ident.Tvar name) s)
let _tn, n = var "n" isrt
let tx, x = var "x" asrt
let ti, i = var "i" isrt
let rd a j = T_array.mk_select isrt isrt a j
let fenv = Map.Poly.empty
let timeout = Some 5000
let n1 = T_int.mk_sub n (int 1)

let sat phi =
  match Z3Smt.Z3interface.check_sat ~timeout ~id:None fenv [ phi ] with
  | `Sat m -> Some m
  | _ -> None

(* the premise P(x), as an equation under a universal *)
let premise_eq =
  Formula.mk_forall [ (ti, isrt) ]
    (Formula.or_of
       [ Formula.lt i (int 0); Formula.geq i n; Formula.eq (rd x i) i ])

(* the negated premise as the disjunctive form writes it:
   exists i. 0 <= i /\ i < n /\ x[i] != i *)
let neg_premise_neq =
  Formula.mk_exists [ (ti, isrt) ]
    (Formula.and_of
       [ Formula.geq i (int 0); Formula.lt i n; Formula.neq (rd x i) i ])

let clause_of ~neq goal =
  Formula.or_of
    [
      (if neq then neg_premise_neq else Formula.mk_neg premise_eq);
      Formula.leq n (int 0);
      goal;
    ]

let bad ~neq = clause_of ~neq (Formula.neq (rd x n1) n1)
let good ~neq = clause_of ~neq (Formula.eq (rd x n1) n1)

let lambda_bound = function
  | Some (_, [ ((y, _), t) ]) ->
      Ident.tvar_equal y tx
      && (match t with
         | Term.FunApp (T_array.ALambda _, _, _) -> true
         | _ -> false)
  | _ -> false

let x_free phi = Set.mem (Formula.tvs_of phi) tx

let () =
  List.iter [ false; true ] ~f:(fun neq ->
      let sp = if neq then "disequation" else "equation" in
      let ib = Inst.pointwise_array_instance (bad ~neq) in
      let ig = Inst.pointwise_array_instance (good ~neq) in
      check (sprintf "%s: an instance of bad binds x to a lambda" sp)
        (lambda_bound ib);
      check (sprintf "%s: an instance of good binds x to a lambda" sp)
        (lambda_bound ig);
      (match (ib, ig) with
      | Some (pb, defs), Some (pg, _) ->
          check (sprintf "%s: x is not free in the instances" sp)
            ((not (x_free pb)) && not (x_free pg));
          (match sat (Formula.mk_neg pb) with
          | Some model ->
              check (sprintf "%s: the instance of bad has a countermodel" sp) true;
              (* the model, with [x] at the lambda, substituted into [bad]
                 rather than conjoined as equations: an equation between an
                 array and a [lambda] is handed to Z3 extensionally (Z3 5.1.0
                 answers [sat] to some unequal such equalities), and
                 [forall k. x[k] = k] beside the clause's own universal is a
                 question Z3 does not return on within the budget; the
                 substituted clause asks the same thing without it *)
              let sub =
                Map.Poly.of_alist_reduce ~f:(fun first _ -> first)
                @@ List.filter_map
                     (model @ List.map defs ~f:(fun (xs, t) -> (xs, Some t)))
                     ~f:(fun ((y, _), t) -> Option.map t ~f:(fun t -> (y, t)))
              in
              let closed = Formula.subst sub (Formula.mk_neg (bad ~neq)) in
              check
                (sprintf "%s: that model with x at the lambda leaves bad closed" sp)
                (not (x_free closed) && not (Set.mem (Formula.tvs_of closed) _tn));
              check
                (sprintf "%s: that model with x at the lambda falsifies bad" sp)
                (Option.is_some (sat closed));
              (* the same model with x at a wrong array does not *)
              let wrong =
                Formula.subst
                  (Map.Poly.set sub ~key:tx
                     ~data:(T_array.mk_const_array isrt isrt (int 7)))
                  (Formula.mk_neg (bad ~neq))
              in
              check
                (sprintf "%s: with x at a constant 7 array it does not (unsat)" sp)
                (match
                   Z3Smt.Z3interface.check_sat ~timeout ~id:None fenv [ wrong ]
                 with
                | `Unsat -> true
                | _ -> false)
          | None ->
              check (sprintf "%s: the instance of bad has a countermodel" sp)
                false);
          check
            (sprintf "%s: the instance of good has no countermodel" sp)
            (Option.is_none (sat (Formula.mk_neg pg)));
          check
            (sprintf "%s: no model of bad closed over x without its instance" sp)
            (Option.is_none
               (sat
                  (Formula.and_of
                     [ Formula.mk_forall [ (tx, asrt) ] (bad ~neq); Formula.mk_neg pb ])));
          check
            (sprintf "%s: no model of good closed over x without its instance" sp)
            (Option.is_none
               (sat
                  (Formula.and_of
                     [ Formula.mk_forall [ (tx, asrt) ] (good ~neq); Formula.mk_neg pg ])))
      | _ -> check (sprintf "%s: instances built" sp) false));
  check "no free array: no instance"
    (Option.is_none
       (Inst.pointwise_array_instance
          (Formula.or_of [ Formula.leq n (int 0); Formula.geq n (int 1) ])));
  check "a free array with no pointwise equation: no instance"
    (Option.is_none
       (Inst.pointwise_array_instance
          (Formula.or_of
             [ Formula.leq n (int 0); Formula.geq (rd x n) (int 1) ])));
  check "candidates without ~neq read nothing off a disequation"
    (List.is_empty
       (Inst.pointwise_witness_candidates ~free:(Formula.tvs_of neg_premise_neq)
          tx asrt neg_premise_neq));
  check "candidates with ~neq read the disequation's definition"
    (not
       (List.is_empty
          (Inst.pointwise_witness_candidates ~neq:true
             ~free:(Formula.tvs_of neg_premise_neq) tx asrt neg_premise_neq)));
  printf "%d ok, %d failed\n" !ok !bad_count;
  if !bad_count > 0 then exit 1
