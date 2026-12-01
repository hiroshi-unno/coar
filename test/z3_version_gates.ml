(* Are the workarounds for Z3 defects that the solver interface switches on by
   the linked library's version switched on exactly where the defect is?

   Two workarounds are on only for a Z3 library older than 5:
     - an equality between array literals over a finite index sort is
       rewritten into the conjunction of its reads, because Z3 4.15.2 answers
       [sat] to such an equality when it is false (and [sat] to its negation);
     - a query mentioning a regular expression is not asked, because Z3 4.15.2
       did not return from some such queries whatever budget it was given.
   A gate that is off while the linked library still has its defect is a wrong
   answer (or a hung run) nobody is looking for; a gate that is on when the
   library no longer has it is dead weight.  This test says which.

   Cases:
     array-raw        each array-literal equality asked of the library alone,
                      in a fresh solver and in one that has been pushed, asked,
                      popped and pushed again (the pooled pattern); compared
                      against the expected answer (recorded);
     array-rewrite    the same through the solver interface with the rewrite
                      forced on: no answer may be wrong (required, whatever the
                      library);
     array-direct     the same with the rewrite forced off (recorded; required
                      to be all correct when the gate is off for this library);
     regex-raw        free-regex equalities 4.15.2 did not return from, asked
                      of the library with a 3 s budget, only when the refusal
                      is off for this library (on 4.x they would hang the
                      test): each must come back within three times the budget.

   Outcomes and exit codes:
     0  current behaviour: every gate is on exactly where its defect shows;
     3  "Z3 changed": the library is older than 5 and no longer answers any
        array case wrongly -- not a failure, a signal that the gate could be
        moved;
     1  a gate is off while its defect shows, the rewrite gives a wrong answer,
        or a regex query overruns. *)

open Core
open Ast.LogicOld

(* Each case's datatypes carry the case's index, because the reader registers
   datatypes process-wide and two cases declare different sorts of one name. *)
let array_cases =
  [
    ( "bool_idx",
      false,
      "(assert (= (store ((as const (Array Bool Bool)) true) true false) ((as \
       const (Array Bool Bool)) false)))" );
    ( "bool_idx_both",
      true,
      "(assert (= (store (store ((as const (Array Bool Bool)) true) true \
       false) false false) ((as const (Array Bool Bool)) false)))" );
    ( "e1_exists",
      true,
      "(declare-datatypes ((A_2 0)) (((a0_2)))) (assert (exists ((v Bool)) (= \
       (store ((as const (Array A_2 Bool)) true) a0_2 v) ((as const (Array A_2 \
       Bool)) false))))" );
    ( "e1_int_equal",
      true,
      "(declare-datatypes ((A_3 0)) (((a0_3)))) (assert (= (store ((as const \
       (Array A_3 Int)) 1) a0_3 0) ((as const (Array A_3 Int)) 0)))" );
    ( "e1_var_store_idx",
      true,
      "(declare-datatypes ((A_4 0)) (((a0_4)))) (declare-const i A_4) (assert \
       (= (store ((as const (Array A_4 Bool)) true) i false) ((as const (Array \
       A_4 Bool)) false)))" );
    ( "e2_exists",
      false,
      "(declare-datatypes ((A_5 0)) (((a0_5) (a1_5)))) (assert (exists ((v \
       Bool)) (= (store ((as const (Array A_5 Bool)) true) a0_5 v) ((as const \
       (Array A_5 Bool)) false))))" );
    ( "e2_forall",
      false,
      "(declare-datatypes ((A_6 0)) (((a0_6) (a1_6)))) (assert (forall ((i \
       A_6)) (= (store ((as const (Array A_6 Bool)) true) i false) ((as const \
       (Array A_6 Bool)) false))))" );
    ( "e2_free_array",
      false,
      "(declare-datatypes ((A_7 0)) (((a0_7) (a1_7)))) (declare-const Y (Array \
       A_7 Bool)) (assert (= Y (store ((as const (Array A_7 Bool)) true) a0_7 \
       false))) (assert (= Y ((as const (Array A_7 Bool)) false)))" );
    ( "e2_int_store",
      false,
      "(declare-datatypes ((A_8 0)) (((a0_8) (a1_8)))) (assert (= (store ((as \
       const (Array A_8 Int)) 1) a0_8 0) ((as const (Array A_8 Int)) 0)))" );
    ( "e2_int_var_default",
      false,
      "(declare-datatypes ((A_9 0)) (((a0_9) (a1_9)))) (declare-const d Int) \
       (assert (= (store ((as const (Array A_9 Int)) d) a0_9 0) ((as const \
       (Array A_9 Int)) 0))) (assert (not (= d 0)))" );
    ( "e2_int_var_default_sat",
      true,
      "(declare-datatypes ((A_10 0)) (((a0_10) (a1_10)))) (declare-const d \
       Int) (assert (= (store ((as const (Array A_10 Int)) d) a0_10 0) ((as \
       const (Array A_10 Int)) 0)))" );
    ( "e2_ite",
      false,
      "(declare-datatypes ((A_11 0)) (((a0_11) (a1_11)))) (declare-const x_11 \
       Int) (assert (= x_11 (ite (= (store ((as const (Array A_11 Bool)) true) \
       a0_11 false) ((as const (Array A_11 Bool)) false)) 1 0))) (assert (= \
       x_11 1))" );
    ( "e2_store1_false",
      false,
      "(declare-datatypes ((A_12 0)) (((a0_12) (a1_12)))) (assert (= (store \
       ((as const (Array A_12 Bool)) true) a0_12 false) ((as const (Array A_12 \
       Bool)) false)))" );
    ( "e2_store1_false_rev",
      false,
      "(declare-datatypes ((A_13 0)) (((a0_13) (a1_13)))) (assert (= ((as \
       const (Array A_13 Bool)) false) (store ((as const (Array A_13 Bool)) \
       true) a0_13 false)))" );
    ( "e2_store1_neq",
      true,
      "(declare-datatypes ((A_14 0)) (((a0_14) (a1_14)))) (assert (not (= \
       (store ((as const (Array A_14 Bool)) true) a0_14 false) ((as const \
       (Array A_14 Bool)) false))))" );
    ( "e2_store2_equal",
      true,
      "(declare-datatypes ((A_15 0)) (((a0_15) (a1_15)))) (assert (= (store \
       (store ((as const (Array A_15 Bool)) true) a0_15 false) a1_15 false) \
       ((as const (Array A_15 Bool)) false)))" );
    ( "e2_store2_neq",
      false,
      "(declare-datatypes ((A_16 0)) (((a0_16) (a1_16)))) (assert (not (= \
       (store (store ((as const (Array A_16 Bool)) true) a0_16 false) a1_16 \
       false) ((as const (Array A_16 Bool)) false))))" );
    ( "e2_two_var_idx",
      false,
      "(declare-datatypes ((A_17 0)) (((a0_17) (a1_17)))) (declare-const i \
       A_17) (declare-const j A_17) (assert (= (store (store ((as const (Array \
       A_17 Bool)) true) i false) j false) ((as const (Array A_17 Bool)) \
       false))) (assert (= i j))" );
    ( "e2_two_var_idx_sat",
      true,
      "(declare-datatypes ((A_18 0)) (((a0_18) (a1_18)))) (declare-const i \
       A_18) (declare-const j A_18) (assert (= (store (store ((as const (Array \
       A_18 Bool)) true) i false) j false) ((as const (Array A_18 Bool)) \
       false)))" );
    ( "e2_var_store_idx",
      false,
      "(declare-datatypes ((A_19 0)) (((a0_19) (a1_19)))) (declare-const i \
       A_19) (assert (= (store ((as const (Array A_19 Bool)) true) i false) \
       ((as const (Array A_19 Bool)) false)))" );
    ( "e3_store2_false",
      false,
      "(declare-datatypes ((A_20 0)) (((a0_20) (a1_20) (a2_20)))) (assert (= \
       (store (store ((as const (Array A_20 Bool)) true) a0_20 false) a1_20 \
       false) ((as const (Array A_20 Bool)) false)))" );
    ( "e3_store3_equal",
      true,
      "(declare-datatypes ((A_21 0)) (((a0_21) (a1_21) (a2_21)))) (assert (= \
       (store (store (store ((as const (Array A_21 Bool)) true) a0_21 false) \
       a1_21 false) a2_21 false) ((as const (Array A_21 Bool)) false)))" );
    ( "e3_store_differ",
      false,
      "(declare-datatypes ((A_22 0)) (((a0_22) (a1_22) (a2_22)))) (assert (= \
       (store (store ((as const (Array A_22 Bool)) false) a2_22 true) a0_22 \
       true) (store ((as const (Array A_22 Bool)) true) a0_22 true)))" );
    ( "e3_store_order",
      true,
      "(declare-datatypes ((A_23 0)) (((a0_23) (a1_23) (a2_23)))) (assert (= \
       (store (store ((as const (Array A_23 Bool)) false) a2_23 true) a0_23 \
       true) (store (store (store ((as const (Array A_23 Bool)) true) a1_23 \
       false) a2_23 true) a0_23 true)))" );
    ( "nested2",
      false,
      "(declare-datatypes ((F_24 0)) (((f0_24) (f1_24)))) (assert (= (store \
       ((as const (Array F_24 (Array F_24 Bool))) ((as const (Array F_24 \
       Bool)) true)) f1_24 ((as const (Array F_24 Bool)) false)) ((as const \
       (Array F_24 (Array F_24 Bool))) ((as const (Array F_24 Bool)) false))))"
    );
    ( "nested2_equal",
      true,
      "(declare-datatypes ((F_25 0)) (((f0_25) (f1_25)))) (assert (= (store \
       ((as const (Array F_25 (Array F_25 Bool))) ((as const (Array F_25 \
       Bool)) false)) f1_25 ((as const (Array F_25 Bool)) false)) ((as const \
       (Array F_25 (Array F_25 Bool))) ((as const (Array F_25 Bool)) false))))"
    );
    ( "nested2_inner_store",
      false,
      "(declare-datatypes ((F_26 0)) (((f0_26) (f1_26)))) (assert (= (store \
       ((as const (Array F_26 (Array F_26 Bool))) ((as const (Array F_26 \
       Bool)) false)) f1_26 (store ((as const (Array F_26 Bool)) false) f0_26 \
       true)) ((as const (Array F_26 (Array F_26 Bool))) ((as const (Array \
       F_26 Bool)) false))))" );
    ( "nested3_c277",
      false,
      "(declare-datatypes ((F_27 0)) (((f0_27) (f1_27)))) (declare-datatypes \
       ((G_27 0)) (((g0_27) (g1_27)))) (declare-datatypes ((X_27 0)) (((x0_27) \
       (x1_27)))) (assert (= ((as const (Array X_27 (Array F_27 (Array G_27 \
       Bool)))) (store ((as const (Array F_27 (Array G_27 Bool))) ((as const \
       (Array G_27 Bool)) true)) f1_27 ((as const (Array G_27 Bool)) false))) \
       ((as const (Array X_27 (Array F_27 (Array G_27 Bool)))) ((as const \
       (Array F_27 (Array G_27 Bool))) ((as const (Array G_27 Bool)) \
       false)))))" );
    ( "nested3_c277_neq",
      true,
      "(declare-datatypes ((F_28 0)) (((f0_28) (f1_28)))) (declare-datatypes \
       ((G_28 0)) (((g0_28) (g1_28)))) (declare-datatypes ((X_28 0)) (((x0_28) \
       (x1_28)))) (assert (not (= ((as const (Array X_28 (Array F_28 (Array \
       G_28 Bool)))) (store ((as const (Array F_28 (Array G_28 Bool))) ((as \
       const (Array G_28 Bool)) true)) f1_28 ((as const (Array G_28 Bool)) \
       false))) ((as const (Array X_28 (Array F_28 (Array G_28 Bool)))) ((as \
       const (Array F_28 (Array G_28 Bool))) ((as const (Array G_28 Bool)) \
       false))))))" );
    ( "opt_store2",
      false,
      "(declare-datatypes ((F_29 0)) (((f0_29) (f1_29)))) (declare-datatypes \
       ((O_29 0)) (((none_29) (some_29 (val_29 F_29))))) (assert (= (store \
       (store ((as const (Array O_29 Bool)) true) none_29 false) (some_29 \
       f0_29) false) ((as const (Array O_29 Bool)) false)))" );
    ( "opt_store3",
      true,
      "(declare-datatypes ((F_30 0)) (((f0_30) (f1_30)))) (declare-datatypes \
       ((O_30 0)) (((none_30) (some_30 (val_30 F_30))))) (assert (= (store \
       (store (store ((as const (Array O_30 Bool)) true) none_30 false) \
       (some_30 f0_30) false) (some_30 f1_30) false) ((as const (Array O_30 \
       Bool)) false)))" );
    ( "rec_mut_int_nested",
      false,
      "(declare-datatypes ((F_31 0)) (((f0_31) (f1_31)))) (declare-datatypes \
       ((M_31 0)) (((mk_31 (cur_31 F_31) (fin_31 F_31))))) (assert (= (store \
       ((as const (Array M_31 Bool)) true) (mk_31 f0_31 f1_31) false) (store \
       ((as const (Array M_31 Bool)) false) (mk_31 f1_31 f1_31) true)))" );
    ( "rec_store1",
      false,
      "(declare-datatypes ((F_32 0)) (((f0_32) (f1_32)))) (declare-datatypes \
       ((M_32 0)) (((mk_32 (cur_32 F_32) (fin_32 F_32))))) (assert (= (store \
       ((as const (Array M_32 Bool)) true) (mk_32 f0_32 f1_32) false) ((as \
       const (Array M_32 Bool)) false)))" );
    ( "rec_store3",
      false,
      "(declare-datatypes ((F_33 0)) (((f0_33) (f1_33)))) (declare-datatypes \
       ((M_33 0)) (((mk_33 (cur_33 F_33) (fin_33 F_33))))) (assert (= (store \
       (store (store ((as const (Array M_33 Bool)) true) (mk_33 f0_33 f1_33) \
       false) (mk_33 f0_33 f0_33) false) (mk_33 f1_33 f0_33) false) ((as const \
       (Array M_33 Bool)) false)))" );
    ( "rec_store4",
      true,
      "(declare-datatypes ((F_34 0)) (((f0_34) (f1_34)))) (declare-datatypes \
       ((M_34 0)) (((mk_34 (cur_34 F_34) (fin_34 F_34))))) (assert (= (store \
       (store (store (store ((as const (Array M_34 Bool)) true) (mk_34 f0_34 \
       f1_34) false) (mk_34 f0_34 f0_34) false) (mk_34 f1_34 f0_34) false) \
       (mk_34 f1_34 f1_34) false) ((as const (Array M_34 Bool)) false)))" );
  ]

let regex_cases =
  [
    ( "regex_hang",
      "(declare-const r1 RegLan) (declare-const r2 RegLan) (assert (and (= \
       re.all (re.union r1 (re.comp (str.to_re \"a\")))) (= re.all (re.union \
       r2 (re.comp (re.union r1 r2))))))" );
    ( "regex_hang_swap",
      "(declare-const r1 RegLan) (declare-const r2 RegLan) (assert (and (= \
       re.all (re.union r2 (re.comp (str.to_re \"ab\")))) (= re.all (re.union \
       r1 (re.comp (re.union r2 r1))))))" );
    ( "regex_hang_three",
      "(declare-const r1 RegLan) (declare-const r2 RegLan) (declare-const r3 \
       RegLan) (assert (and (= re.all (re.union r1 (re.comp (str.to_re \
       \"a\")))) (= re.all (re.union r2 (re.comp (re.union r1 r2)))) (= re.all \
       (re.union r3 (re.comp (re.inter r1 r3))))))" );
    ( "inter_empty",
      "(declare-const r1 RegLan) (declare-const r2 RegLan) (assert (and (= \
       re.none (re.inter r1 r2)) (not (= r1 re.none)) (not (= r2 re.none)) (= \
       re.all (re.union r1 r2))))" );
  ]

type answer = Sat | Unsat | Undecided

let str_of_answer = function
  | Sat -> "sat"
  | Unsat -> "unsat"
  | Undecided -> "undecided"

let timeout_ms = 10000

let raw ~pushed text =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let solver = Z3.Solver.mk_solver ctx None in
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") timeout_ms;
  Z3.Solver.set_parameters solver params;
  if pushed then (
    Z3.Solver.push solver;
    ignore (Z3.Solver.check solver []);
    Z3.Solver.pop solver 1;
    Z3.Solver.push solver);
  let asts = Z3.SMT.parse_smtlib2_string ctx text [] [] [] [] in
  Z3.Solver.add solver (Z3.AST.ASTVector.to_expr_list asts);
  match Z3.Solver.check solver [] with
  | Z3.Solver.SATISFIABLE -> Sat
  | Z3.Solver.UNSATISFIABLE -> Unsat
  | Z3.Solver.UNKNOWN -> Undecided

let read_formula text =
  let file = Filename_unix.temp_file "z3_version_gates" ".smt2" in
  Out_channel.write_all file
    ~data:("(set-logic ALL)\n" ^ text ^ "\n(check-sat)\n");
  let phi = SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Core_unix.unlink file;
  phi

let literal_index_class text =
  let phi = read_formula text in
  let pos, neg = Formula.atoms_of phi in
  List.find_map_exn
    (Set.to_list pos @ Set.to_list neg)
    ~f:(function
      | Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _) -> (
          match
            match Ast.ArrayLiteralEq.array_sorts_of_literal t1 with
            | Some sorts -> Some sorts
            | None -> Ast.ArrayLiteralEq.array_sorts_of_literal t2
          with
          | Some (si, _) ->
              Some (Ast.ArrayLiteralEq.finite_elements_of_index si)
          | None -> None)
      | _ -> None)

let enumeration_case name count =
  let constructors =
    List.init count ~f:(fun i -> sprintf "(e%d_%s)" i name)
    |> String.concat ~sep:" "
  in
  sprintf
    "(declare-datatypes ((E_%s 0)) ((%s))) (assert (= (store ((as const (Array \
     E_%s Bool)) true) e0_%s false) ((as const (Array E_%s Bool)) false)))"
    name constructors name name name

let enumeration_lambda_case name count =
  let constructors =
    List.init count ~f:(fun i -> sprintf "(e%d_%s)" i name)
    |> String.concat ~sep:" "
  in
  sprintf
    "(declare-datatypes ((E_%s 0)) ((%s))) (assert (= ((as const (Array E_%s \
     Bool)) true) (lambda ((x_%s E_%s)) true)))"
    name constructors name name name

let deep_finite_case =
  "(declare-datatypes ((D0_deep 0) (D1_deep 0) (D2_deep 0) (D3_deep 0) \
   (D4_deep 0) (D5_deep 0)) (((d0_deep (b_deep Bool))) ((d1_deep (x1_deep \
   D0_deep))) ((d2_deep (x2_deep D1_deep))) ((d3_deep (x3_deep D2_deep))) \
   ((d4_deep (x4_deep D3_deep))) ((d5_deep (x5_deep D4_deep))))) (assert (= \
   (store ((as const (Array D5_deep Bool)) true) (d5_deep (d4_deep (d3_deep \
   (d2_deep (d1_deep (d0_deep true)))))) false) ((as const (Array D5_deep \
   Bool)) false)))"

let recursive_index_case =
  "(declare-datatypes ((L_recursive 0)) (((nil_recursive) (cons_recursive \
   (head_recursive Bool) (tail_recursive L_recursive))))) (assert (= (store \
   ((as const (Array L_recursive Bool)) true) nil_recursive false) ((as const \
   (Array L_recursive Bool)) false)))"

let via_interface phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some timeout_ms) ~id:None
      (get_fenv ()) [ phi ]
  with
  | `Sat _ -> Sat
  | `Unsat -> Unsat
  | `Unknown _ | `Timeout -> Undecided
  | exception exn ->
      printf "  (the interface raised: %s)\n" (Exn.to_string exn);
      Undecided

let refused_by_interface phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some timeout_ms) ~id:None
      (get_fenv ()) [ phi ]
  with
  | _ -> false
  | exception Common.Refusal.Refused _ -> true

let correct expected = function
  | Sat -> expected
  | Unsat -> not expected
  | Undecided -> false

(* a wrong answer, as opposed to no answer *)
let wrong expected a =
  (not (correct expected a)) && match a with Undecided -> false | _ -> true

let () =
  printf "Z3 version: %s\n" Z3.Version.to_string;
  let module ZI = Z3Smt.Z3interface in
  let array_gate = Atomic.get ZI.finite_array_literal_eq_rewrite in
  let regex_gate = Atomic.get ZI.regex_query_refusal in
  printf "gates for this library: array-literal rewrite %s, regex refusal %s\n"
    (if array_gate then "on" else "off")
    (if regex_gate then "on" else "off");
  let failures = ref [] in
  let fail s = failures := s :: !failures in
  (match literal_index_class (enumeration_case "64" 64) with
  | Ast.ArrayLiteralEq.Elements es when List.length es = 64 -> ()
  | _ -> fail "a 64-element finite index was not enumerated");
  (match literal_index_class (enumeration_case "65" 65) with
  | Ast.ArrayLiteralEq.Too_large -> ()
  | _ -> fail "a 65-element finite index was not classified over budget");
  (match literal_index_class deep_finite_case with
  | Ast.ArrayLiteralEq.Elements es when List.length es = 2 -> ()
  | _ -> fail "a deep acyclic two-element index was not enumerated");
  (match literal_index_class recursive_index_case with
  | Ast.ArrayLiteralEq.Not_finite -> ()
  | _ -> fail "a recursive index was classified finite");
  let over_budget_phi = read_formula (enumeration_case "65_query" 65) in
  let over_budget_lambda_phi =
    read_formula (enumeration_lambda_case "65_lambda" 65)
  in
  Atomic.set ZI.finite_array_literal_eq_rewrite true;
  let over_budget_refused = refused_by_interface over_budget_phi in
  let over_budget_lambda_refused =
    refused_by_interface over_budget_lambda_phi
  in
  Atomic.set ZI.finite_array_literal_eq_rewrite array_gate;
  if not over_budget_refused then
    fail "an over-budget finite literal equality was not explicitly refused";
  if over_budget_lambda_refused then
    fail "an over-budget literal/lambda equality bypassed its exact rewrite";
  if not (Bool.equal array_gate (Z3.Version.major < 5)) then
    fail "the array-literal rewrite is not on exactly below Z3 5";
  if not (Bool.equal regex_gate (Z3.Version.major < 5)) then
    fail "the regex refusal is not on exactly below Z3 5";
  let n = List.length array_cases in
  let raw_wrong = ref 0 and rewrite_wrong = ref 0 and direct_wrong = ref 0 in
  let rewrite_right = ref 0 and direct_right = ref 0 in
  List.iter array_cases ~f:(fun (name, expected, text) ->
      let fresh = raw ~pushed:false text in
      let pushed = raw ~pushed:true text in
      let phi = read_formula text in
      Atomic.set ZI.finite_array_literal_eq_rewrite true;
      let rewritten = via_interface phi in
      Atomic.set ZI.finite_array_literal_eq_rewrite false;
      let direct = via_interface phi in
      Atomic.set ZI.finite_array_literal_eq_rewrite array_gate;
      let w_raw = wrong expected fresh || wrong expected pushed in
      if w_raw then Int.incr raw_wrong;
      if wrong expected rewritten then Int.incr rewrite_wrong;
      if correct expected rewritten then Int.incr rewrite_right;
      if wrong expected direct then Int.incr direct_wrong;
      if correct expected direct then Int.incr direct_right;
      printf "%-24s expected %-5s raw %s/%s  rewrite %s  direct %s%s\n" name
        (if expected then "sat" else "unsat")
        (str_of_answer fresh) (str_of_answer pushed) (str_of_answer rewritten)
        (str_of_answer direct)
        (if w_raw || wrong expected direct then "  (WRONG)" else ""));
  printf
    "array-raw     wrong on %d of %d\n\
     array-rewrite right on %d of %d, wrong on %d\n\
     array-direct  right on %d of %d, wrong on %d\n"
    !raw_wrong n !rewrite_right n !rewrite_wrong !direct_right n !direct_wrong;
  if !rewrite_wrong > 0 then fail "the rewrite gave a wrong answer";
  if (not array_gate) && (!raw_wrong > 0 || !direct_wrong > 0) then
    fail "the array-literal rewrite is off while the library answers wrongly";
  if (not array_gate) && !direct_right < n then
    fail "the array-literal rewrite is off and a case is left undecided";
  if regex_gate then
    printf "regex-raw     not asked: the refusal is on for this library\n"
  else
    List.iter regex_cases ~f:(fun (name, text) ->
        let ctx = Z3.mk_context [] in
        let solver = Z3.Solver.mk_solver ctx None in
        let params = Z3.Params.mk_params ctx in
        Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") 3000;
        Z3.Solver.set_parameters solver params;
        Z3.Solver.add solver
          (Z3.AST.ASTVector.to_expr_list
             (Z3.SMT.parse_smtlib2_string ctx text [] [] [] []));
        let t0 = Time_float.now () in
        let a = Z3.Solver.check solver [] in
        let secs =
          Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0)
        in
        printf "regex-raw     %-12s %s in %.1f s\n" name
          (Z3.Solver.string_of_status a)
          secs;
        if Float.(secs > 9.0) then
          fail (sprintf "regex query %s overran its 3 s budget" name));
  match !failures with
  | _ :: _ ->
      List.iter (List.rev !failures) ~f:(printf "FAIL: %s\n");
      exit 1
  | [] ->
      if array_gate && !raw_wrong = 0 then (
        printf
          "Z3 changed: this library is older than 5 and answers every \
           array-literal case correctly; the gate could be moved\n";
        exit 3)
      else (
        printf "OK: every gate is on exactly where its defect shows\n";
        exit 0)
