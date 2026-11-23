(* Does the predicate eliminator's [seq_axioms_first_ms] (preprocessor field
   [pvar_elim_seq_axioms_first_ms]) ask a sequence question in the axiom form
   first, read only a proof from that ask, and otherwise ask it natively?
   Checked through the eliminator's own [check_valid], with the sequence-axiom
   fallback off, so that an axiom-form ask can only be the first one:
   - a valid quantifier-free sequence question is valid with the switch, and
     its first ask is counted as asked and proved;
   - an invalid one ([len (s ++ t) > len s], false at [t = empty]) is never
     valid with the switch: the first ask is counted as asked and not proved,
     and the native ask then answers [`Invalid];
   - a question with no sequence is not asked in the axiom form;
   - with the switch off nothing is asked in the axiom form, and the answers
     are the same.
   Prints one line per check and exits 1 on any failure.  Run from the
   repository root:
     dune build test/elim_axioms_first.exe
     ./_build/default/test/elim_axioms_first.exe *)

open Core
open Ast
open Ast.LogicOld
module P = Preprocessing.PvarEliminator

let failures = ref 0

let check name ok detail =
  printf "%-60s %s  %s\n" name (if ok then "ok" else "FAIL") detail;
  Out_channel.flush stdout;
  if not ok then incr failures

let show = function
  | `Valid -> "valid"
  | `Invalid -> "invalid"
  | `Unknown -> "undecided"

module E =
  P.Make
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
      let valid_timeout = 3000
      let valid_rlimit = None
      let seq_axiom_rlimit = None
      (* no record: every call below asks *)
      let valid_memo = false
      let valid_memo_reasks = 4
      let valid_memo_reask_timeout = 500
      let valid_memo_reask_max_disjuncts = Int.max_value
      let valid_warm_reask_ms = None
      let valid_memo_alpha = false
      let valid_fresh_quantified = false
      let valid_defer_pure_min_disjuncts = None
      (* no sequence-axiom fallback: an axiom-form ask is the first one *)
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

let ask ~switch phi =
  Atomic.set P.seq_axioms_first_ms switch;
  let a0 = Atomic.get P.seq_axioms_first_asked
  and p0 = Atomic.get P.seq_axioms_first_proved in
  let r = E.check_valid phi in
  ( r,
    Atomic.get P.seq_axioms_first_asked - a0,
    Atomic.get P.seq_axioms_first_proved - p0 )

let () =
  E.id () := Some 7421;
  let si = T_seq.SSeq T_int.SInt in
  let s = Term.mk_var (Ident.Tvar "eaf_s") si in
  let t = Term.mk_var (Ident.Tvar "eaf_t") si in
  let x = Term.mk_var (Ident.Tvar "eaf_x") T_int.SInt in
  let len u = T_seq.mk_len T_int.SInt u in
  let cat = T_seq.mk_concat T_int.SInt s t in
  let valid = Formula.geq (len cat) (len s) in
  let invalid = Formula.gt (len cat) (len s) in
  let no_seq = Formula.or_of [ Formula.geq x (T_int.zero ()); Formula.lt x (T_int.zero ()) ] in
  let on = Some 2000 in
  let r, a, p = ask ~switch:on valid in
  check "valid: proved with the switch" (Poly.equal r `Valid) (show r);
  check "valid: first ask asked and proved" (a = 1 && p = 1)
    (sprintf "asked %d proved %d" a p);
  let r, a, p = ask ~switch:on invalid in
  check "invalid: never valid with the switch" (not (Poly.equal r `Valid)) (show r);
  check "invalid: first ask asked, not proved" (a = 1 && p = 0)
    (sprintf "asked %d proved %d" a p);
  check "invalid: the native ask refutes it" (Poly.equal r `Invalid) (show r);
  let r, a, _ = ask ~switch:on no_seq in
  check "no sequence: not asked in the axiom form" (a = 0) (sprintf "asked %d" a);
  check "no sequence: valid" (Poly.equal r `Valid) (show r);
  let r, a, _ = ask ~switch:None valid in
  check "off, valid: no axiom-form ask, still valid"
    (a = 0 && Poly.equal r `Valid)
    (sprintf "%s, asked %d" (show r) a);
  let r, a, _ = ask ~switch:None invalid in
  check "off, invalid: no axiom-form ask, invalid"
    (a = 0 && Poly.equal r `Invalid)
    (sprintf "%s, asked %d" (show r) a);
  Atomic.set P.seq_axioms_first_ms None;
  printf "elim_axioms_first: %s\n" (if !failures = 0 then "all ok" else sprintf "%d failed" !failures);
  exit (if !failures = 0 then 0 else 1)
