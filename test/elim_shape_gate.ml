(* Which side questions the predicate eliminator asks in this process
   ([Preprocessing.PvarEliminator.ShapeGate]): its bounded validity ask
   ([check_valid_bounded], the functional-predicate rules), its bounded
   satisfiability ask ([check_sat_bounded], the functional reading) and its
   universal-closure ask ([check_sat_forall], [ClauseOld.simplify] on an
   interpretation-dependent disjunct).

   Z3's sequence theory has a loop that reads neither its timeout nor its
   resource limit, so a question binding a sequence under a quantifier can
   stay open far past its budget while the process grows to its memory cap.
   So, with no fork margin set:
   - a question whose quantifier binds a sequence is NOT asked: the answer is
     the undecided one each caller already reads conservatively (keep the
     predicate, add no consequence, refute nothing, keep the disjunct), and
     the phase event [not-asked-shape/<site>] is counted -- each refused
     question is one the solver decides at once, so any other answer could
     only come from asking;
   - a question binding only an integer over a FREE sequence is asked and its
     answer read as before;
   and with the margin set, a refused shape is asked in a killed copy.
   Prints one line per check and exits 1 on any failure.  Run from the
   repository root:
     dune build test/elim_shape_gate.exe
     ./_build/default/test/elim_shape_gate.exe *)

open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface
module PE = Preprocessing.PvarEliminator

let failures = ref 0

let check name ok detail =
  printf "%-66s %s  %s\n" name (if ok then "ok" else "FAIL") detail;
  Out_channel.flush stdout;
  if not ok then incr failures

module E =
  PE.Make
    ((val Common.Debug.Config.disable))
    (struct
      let resolution_threshold = 0
      let resolution_complete_max_clauses = Int.max_value
      let resolution_complete_prebound = false
      let resolution_complete_early_exit = false
      let resolution_complete_budget_ms = None
      let resolution_complete_skip_recursive = false
      let propagate_lb_ub = false
      let fp_arith_bound_questions = true
      let condense_resolvents = false
      let condense_resolvents_by_predicate = false
      let condense_pure_resolvents = false
      let condense_pure_min_side_size = None
      let condense_pure_unknown_free_resolvents = false
      let condense_pure_max_checks = 20_000
      let condense_pure_shape_candidates = false
      let condense_pure_shape_commutative = false
      let condense_pure_inclusion_candidates = false
      let condense_pure_memo_failures = false
      let condense_pure_max_search_nodes = None
      let split_seq_reads = true
      let valid_timeout = 1000
      let valid_rlimit = None
      let seq_axiom_rlimit = None
      (* every call asks: a recorded answer would hide the switch *)
      let valid_memo = false
      let valid_memo_reasks = 0
      let valid_memo_reask_timeout = 500
      let valid_memo_reask_max_disjuncts = Int.max_value
      let valid_warm_reask_ms = None
      let valid_memo_alpha = false
      let valid_fresh_quantified = false
      let valid_defer_pure_min_disjuncts = None
      let seq_axiom_fallback_ms = Some 0
      let seq_axiom_fallback_once = false
      let seq_axiom_fallback_after_refusal_only = false
      let seq_axiom_fallback_charge_build = false
      let split_seq_prefix_over_concat = false
      let guarded_length_only_sequences = false
      let fork_refused_ms = None
      let cvc5_retry_ms = None
      let cvc5_retry_when_no_unknown_left = false
      let subsume_clauses = false
      let tautology_test = false
      let assign_before_cnf = false
      let merge_definitions = false
    end)

(* how many questions a gated site left unasked, by the phase account *)
let refused site =
  Stdlib.Hashtbl.fold
    (fun path (a : Common.PhaseTime.acc) n ->
      if String.is_suffix path ~suffix:("not-asked-shape/" ^ site) then
        n + a.count
      else n)
    Common.PhaseTime.table 0

let show_valid = function
  | `Valid -> "valid"
  | `Invalid -> "invalid"
  | `Unknown -> "undecided"
  | `Timeout -> "timeout"

let show_sat = function
  | `Sat -> "sat"
  | `Unsat -> "unsat"
  | `Unknown -> "undecided"
  | `Timeout -> "timeout"

let () =
  printf "Z3 version: %s\n" Z3.Version.to_string;
  E.id () := Some 7611;
  Common.PhaseTime.on := true;
  Atomic.set PE.fork_quantified_margin_ms None;
  let se = T_int.SInt in
  let seq_sort = T_seq.SSeq se in
  let s = Ident.Tvar "esg_s" and x = Ident.Tvar "esg_x" in
  let st = Term.mk_var s seq_sort and xt = Term.mk_var x T_int.SInt in
  let len = T_seq.mk_len se st in
  let zero = T_int.mk_int Z.zero in
  (* refused shapes: a quantifier binding a sequence; each question is one
     the solver decides at once, so an answer other than the conservative one
     can only come from asking *)
  let seq_valid = Formula.forall [ (s, seq_sort) ] (Formula.geq len zero) in
  let seq_unsat = Formula.exists [ (s, seq_sort) ] (Formula.lt len zero) in
  let seq_forall_unsat =
    Formula.forall [ (s, seq_sort) ] (Formula.lt len zero)
  in
  (* admitted shapes: the sequence is free, the binder an integer *)
  let int_valid =
    Formula.forall
      [ (x, T_int.SInt) ]
      (Formula.or_of [ Formula.lt xt len; Formula.geq xt len ])
  in
  let int_unsat =
    Formula.exists
      [ (x, T_int.SInt) ]
      (Formula.and_of [ Formula.lt xt len; Formula.gt xt len ])
  in
  let int_forall_unsat =
    Formula.forall [ (x, T_int.SInt) ] (Formula.lt (T_int.mk_add len xt) xt)
  in
  check "the sequence binders are refused by the shape test"
    (Zi.may_not_return seq_valid && Zi.may_not_return seq_unsat
   && Zi.may_not_return seq_forall_unsat)
    "";
  check "the integer binders over a free sequence are admitted"
    (not
       (Zi.may_not_return int_valid || Zi.may_not_return int_unsat
       || Zi.may_not_return int_forall_unsat))
    "";
  (* the bounded validity ask (functional-predicate rules): refused reads as
     undecided, which keeps the predicate / adds no consequence *)
  let n0 = refused "valid-bounded" in
  let r = E.check_valid_bounded ~timeout:1000 seq_valid in
  check "valid-bounded: a sequence binder is not asked, undecided"
    (Poly.equal r `Unknown && refused "valid-bounded" = n0 + 1)
    (sprintf "%s, %d refused" (show_valid r) (refused "valid-bounded" - n0));
  let n0 = refused "valid-bounded" in
  let r = E.check_valid_bounded ~timeout:1000 int_valid in
  check "valid-bounded: an integer binder is asked and proved"
    (Poly.equal r `Valid && refused "valid-bounded" = n0)
    (show_valid r);
  (* the bounded satisfiability ask (functional reading): only [`Unsat]
     refutes, so refused reads as undecided and refutes nothing *)
  let n0 = refused "sat-bounded" in
  let r = E.check_sat_bounded ~timeout:1000 seq_unsat in
  check "sat-bounded: a sequence binder is not asked, undecided"
    (Poly.equal r `Unknown && refused "sat-bounded" = n0 + 1)
    (sprintf "%s, %d refused" (show_sat r) (refused "sat-bounded" - n0));
  let n0 = refused "sat-bounded" in
  let r = E.check_sat_bounded ~timeout:1000 int_unsat in
  check "sat-bounded: an integer binder is asked and refuted"
    (Poly.equal r `Unsat && refused "sat-bounded" = n0)
    (show_sat r);
  (* the universal-closure ask of [ClauseOld.simplify]: refused keeps the
     disjunct *)
  let n0 = refused "sat-forall" in
  let r = E.check_sat_forall seq_forall_unsat in
  check "sat-forall: a sequence binder is not asked, undecided"
    (Poly.equal r `Unknown && refused "sat-forall" = n0 + 1)
    (sprintf "%s, %d refused" (show_sat r) (refused "sat-forall" - n0));
  let n0 = refused "sat-forall" in
  let r = E.check_sat_forall int_forall_unsat in
  check "sat-forall: an integer binder is asked and refuted"
    (Poly.equal r `Unsat && refused "sat-forall" = n0)
    (show_sat r);
  (* with the fork margin set, a refused shape is asked in a killed copy *)
  Atomic.set PE.fork_quantified_margin_ms (Some 1000);
  let n0 = refused "valid-bounded" in
  let r = E.check_valid_bounded ~timeout:1000 seq_valid in
  check "valid-bounded with the margin: asked in a copy and proved"
    (Poly.equal r `Valid && refused "valid-bounded" = n0)
    (show_valid r);
  Atomic.set PE.fork_quantified_margin_ms None;
  if !failures = 0 then printf "OK\n"
  else (
    printf "FAILED: %d\n" !failures;
    exit 1)
