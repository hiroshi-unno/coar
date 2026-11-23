(* Does the predicate eliminator's [onepoint_questions] (preprocessor field
   [pvar_elim_onepoint_questions]) ask each quantified validity question after
   the one-point rule, the binder splits and the singleton-range rule, and does
   that never change an answer?

   The rewrite ([Evaluator.elim_onepoint_singleton_and_split_binders]) is an
   equivalence in every model, so a question is valid with the switch exactly
   when it is valid without it.  Checked through the eliminator's own
   [check_valid] (one instance, the record of answers off so every call asks,
   the sequence-axiom fallback off), on questions of the shape the input's
   [let]s give a resolvent: a bound integer fixed by an arithmetic equation
   ([exists t. 0 = t - a /\ ...]) and read through [int_to_bv] of a sequence
   word, as on Rust-derived bit sets:
   - on: the valid one-point question is [`Valid], and the rewrite ran (the
     phase account's [onepoint] count grows);
   - on: its invalid twin (the conclusion read one bit further) is never
     [`Valid];
   - on: a quantifier-free question is asked without the rewrite;
   - off: no rewrite, and every answer that is decided both ways is the same
     on a set of valid and invalid controls (with and without binders);
   - the rewritten form of each question is equivalent to it (asked of Z3
     as [phi <=> rewrite phi]: never refuted, valid where Z3 decides it).
   Prints one line per check and exits 1 on any failure.  Run from the
   repository root:
     dune build test/elim_onepoint.exe
     ./_build/default/test/elim_onepoint.exe *)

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

let show = function
  | `Valid -> "valid"
  | `Invalid -> "invalid"
  | `Unknown -> "undecided"
  | `Timeout -> "timeout"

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
      let valid_timeout = 3000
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

(* the number of [onepoint] phases the account has closed *)
let rewrites () =
  Stdlib.Hashtbl.fold
    (fun path (a : Common.PhaseTime.acc) n ->
      if String.is_suffix path ~suffix:"onepoint" then n + a.count else n)
    Common.PhaseTime.table 0

let int_var name = Term.mk_var (Ident.Tvar name) T_int.SInt
let num n = T_int.mk_int (Z.of_int n)
let size = Some 64
let seq_int = T_seq.mk_seq_sort T_int.SInt

(* bit [k mod 64] of word [k div 64] of [s] is set, read as rustc's bit set
   reads it *)
let bit_set s k =
  let word =
    T_seq.mk_nth T_int.SInt s (T_int.mk_div Value.Euclidean k (num 64))
  in
  let shifted =
    T_bv.mk_bvlshr ~size
      (T_irb.mk_int_to_bv ~size word)
      (T_irb.mk_int_to_bv ~size (T_int.mk_rem Value.Euclidean k (num 64)))
  in
  Formula.eq
    (T_bv.mk_bvand ~size shifted (T_bv.mk_bvnum ~size (Z.of_int 1)))
    (T_bv.mk_bvnum ~size (Z.of_int 1))

let () =
  printf "Z3 version: %s\n" Z3.Version.to_string;
  E.id () := Some 7513;
  Common.PhaseTime.on := true;
  let s = Term.mk_var (Ident.Tvar "eop_s") seq_int in
  let a = int_var "eop_a" in
  let t = Ident.Tvar "eop_t" in
  let tt = Term.mk_var t T_int.SInt in
  (* (exists t. 0 = t - a /\ 0 <= t /\ not bit(t)) \/ a < 0 \/ bit(a):
     valid, the existential's witness being fixed to [a] *)
  let premise =
    Formula.exists
      [ (t, T_int.SInt) ]
      (Formula.and_of
         [
           Formula.eq (num 0) (T_int.mk_sub tt a);
           Formula.leq (num 0) tt;
           Formula.mk_neg (bit_set s tt);
         ])
  in
  let valid =
    Formula.or_of [ premise; Formula.lt a (num 0); bit_set s a ]
  in
  let invalid =
    Formula.or_of
      [ premise; Formula.lt a (num 0); bit_set s (T_int.mk_add a (num 1)) ]
  in
  let x = Ident.Tvar "eop_x" in
  let xt = Term.mk_var x T_int.SInt in
  let q_valid =
    Formula.forall [ (x, T_int.SInt) ] (Formula.gt (T_int.mk_add xt (num 1)) xt)
  in
  let q_invalid = Formula.forall [ (x, T_int.SInt) ] (Formula.gt xt (num 0)) in
  let qf = Formula.gt (T_int.mk_add a (num 1)) a in
  let controls =
    [
      ("one-point valid", valid);
      ("one-point invalid twin", invalid);
      ("forall x. x + 1 > x", q_valid);
      ("forall x. x > 0", q_invalid);
      ("a + 1 > a", qf);
    ]
  in
  (* each rewrite an equivalence *)
  List.iter controls ~f:(fun (name, phi) ->
      let phi' = Evaluator.elim_onepoint_singleton_and_split_binders phi in
      let r =
        Zi.check_valid ~timeout:(Some 20000) ~id:None (get_fenv ())
          (Formula.mk_iff phi phi')
      in
      (* Z3 may leave the equivalence of a bit-vector question open; only a
         refutation of it is a failure *)
      check
        (sprintf "the rewrite of %s is not refuted equivalent" name)
        (match r with `Invalid _ -> false | _ -> true)
        (match r with
        | `Valid -> "valid"
        | `Invalid _ -> "INVALID"
        | _ -> "undecided"));
  (* off *)
  Atomic.set PE.onepoint_questions false;
  let n0 = rewrites () in
  let off = List.map controls ~f:(fun (name, phi) -> (name, E.check_valid phi)) in
  check "off: no rewrite" (rewrites () = n0) "";
  List.iter off ~f:(fun (name, r) -> printf "  off: %-40s %s\n" name (show r));
  (* on *)
  Atomic.set PE.onepoint_questions true;
  let n0 = rewrites () in
  let r = E.check_valid valid in
  check "on: the one-point question is valid" (Poly.equal r `Valid) (show r);
  check "on: ... and was rewritten" (rewrites () > n0)
    (sprintf "%d rewrites" (rewrites () - n0));
  let r = E.check_valid invalid in
  check "on: the invalid twin is never valid"
    (not (Poly.equal r `Valid))
    (show r);
  let n1 = rewrites () in
  let r = E.check_valid qf in
  check "on: a quantifier-free question is asked without the rewrite"
    (Poly.equal r `Valid && rewrites () = n1)
    (show r);
  List.iter2_exn controls off ~f:(fun (name, phi) (_, r_off) ->
      let r_on = E.check_valid phi in
      let decided = function `Valid | `Invalid -> true | _ -> false in
      check
        (sprintf "on/off agree where both decide: %s" name)
        ((not (decided r_on && decided r_off)) || Poly.equal r_on r_off)
        (sprintf "on %s, off %s" (show r_on) (show r_off)));
  Atomic.set PE.onepoint_questions false;
  printf "%d failure(s)\n" !failures;
  exit (if !failures = 0 then 0 else 1)
