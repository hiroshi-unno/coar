(* Does the predicate eliminator's [fork_quantified_margin_ms] (preprocessor
   field [pvar_elim_fork_quantified_margin_ms]) ask every quantified validity
   question it would ask in process in a forked copy killed at the question's
   budget plus the margin, reading only a proof?

   Z3's sequence theory has a loop that reads neither its timeout nor its
   resource limit, so a question asked in process can stay open far past its
   budget; the switch makes a killed process the bound.  Checked through the
   eliminator's own [check_valid] and [check_valid_bounded] (one instance,
   the record of answers off so that every call asks, the sequence-axiom
   fallback off) and through [check_valid_maybe_forked] itself:
   - the questions below are admitted by the shape test, so they are asked
     natively and not refused (the switch is not vacuous);
   - on: a valid quantified question ([forall x. x + 1 > x]) is valid, and it
     was asked in a forked copy (the phase account's [fork-quantified] count
     grows by one);
   - on: an invalid quantified question ([forall x. x > 0]) is [`Invalid],
     read back from its forked copy (never valid), through the unbounded and
     the bounded ask;
   - on: a quantified question no solver decides quickly (a twelve-pigeon,
     eleven-hole disequality system beside a quantified disjunct) comes back
     [`Timeout] within the budget plus the margin plus 1.5 s, through the
     bounded ask and through the helper, and no child is left (no copy
     registered, no child to reap);
   - on: a quantifier-free question is asked in process (no copy);
   - off: the valid question is valid and the invalid one [`Invalid], as
     before, with no copy forked.
   Prints one line per check and exits 1 on any failure.  Run from the
   repository root:
     dune build test/elim_fork_quantified.exe
     ./_build/default/test/elim_fork_quantified.exe *)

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

let timed f =
  let started = Time_float.now () in
  let r = f () in
  (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) started))

(* the number of [fork-quantified] phases the account has closed *)
let forks () =
  Stdlib.Hashtbl.fold
    (fun path (a : Common.PhaseTime.acc) n ->
      if String.is_suffix path ~suffix:"fork-quantified" then n + a.count
      else n)
    Common.PhaseTime.table 0

(* no forked copy registered and no child left to reap *)
let no_child () =
  List.is_empty (Atomic.get Common.ForkGuard.live)
  &&
  match Core_unix.wait_nohang `Any with
  | exception Core_unix.Unix_error (Core_unix.ECHILD, _, _) -> true
  | None -> false
  | Some _ -> false

let margin = 1000

let () =
  printf "Z3 version: %s\n" Z3.Version.to_string;
  E.id () := Some 7511;
  Common.PhaseTime.on := true;
  let x = Ident.Tvar "efq_x" in
  let xt = Term.mk_var x T_int.SInt in
  let valid =
    Formula.forall
      [ (x, T_int.SInt) ]
      (Formula.gt (T_int.mk_add xt (T_int.mk_int Z.one)) xt)
  in
  let invalid =
    Formula.forall [ (x, T_int.SInt) ] (Formula.gt xt (T_int.mk_int Z.zero))
  in
  (* twelve pigeons in eleven holes, pairwise distinct: unsatisfiable, and not
     decided within a few seconds; the quantified disjunct [forall x. x > x]
     is false, so the question is valid exactly when the system is
     unsatisfiable, and it has a quantifier *)
  let pigeons =
    List.init 12 ~f:(fun i ->
        Term.mk_var (Ident.Tvar ("efq_p" ^ Int.to_string i)) T_int.SInt)
  in
  let system =
    List.concat_map pigeons ~f:(fun p ->
        [
          Formula.leq (T_int.mk_int Z.zero) p;
          Formula.leq p (T_int.mk_int (Z.of_int 10));
        ])
    @ List.concat_mapi pigeons ~f:(fun i p ->
        List.filter_mapi pigeons ~f:(fun j q ->
            if i < j then Some (Formula.mk_neg (Formula.eq p q)) else None))
  in
  let hard =
    Formula.or_of
      [
        Formula.mk_neg (Formula.and_of system);
        Formula.forall [ (x, T_int.SInt) ] (Formula.gt xt xt);
      ]
  in
  let qf = Formula.gt (T_int.mk_add xt (T_int.mk_int Z.one)) xt in
  check "the quantified questions are admitted by the shape test"
    (not (Zi.may_not_return valid || Zi.may_not_return invalid
        || Zi.may_not_return hard))
    "";
  (* off *)
  Atomic.set PE.fork_quantified_margin_ms None;
  let n0 = forks () in
  let r, secs = timed (fun () -> E.check_valid valid) in
  check "off: the valid question is valid" (Poly.equal r `Valid)
    (sprintf "%s in %.2f s" (show r) secs);
  let r, secs = timed (fun () -> E.check_valid invalid) in
  check "off: the invalid question is invalid, as before"
    (Poly.equal r `Invalid)
    (sprintf "%s in %.2f s" (show r) secs);
  check "off: no copy forked" (forks () = n0) "";
  (* on *)
  Atomic.set PE.fork_quantified_margin_ms (Some margin);
  let n0 = forks () in
  let r, secs = timed (fun () -> E.check_valid valid) in
  check "on: the valid question is valid" (Poly.equal r `Valid)
    (sprintf "%s in %.2f s" (show r) secs);
  check "on: ... and was asked in a forked copy" (forks () = n0 + 1)
    (sprintf "%d copies" (forks () - n0));
  let n_inv = forks () in
  let r, secs = timed (fun () -> E.check_valid invalid) in
  check "on: the invalid question is invalid, read back from its copy"
    (Poly.equal r `Invalid && forks () = n_inv + 1)
    (sprintf "%s in %.2f s, %d copies" (show r) secs (forks () - n_inv));
  let n1 = forks () in
  let r, secs = timed (fun () -> E.check_valid qf) in
  check "on: a quantifier-free question is asked in process"
    (Poly.equal r `Valid && forks () = n1)
    (sprintf "%s in %.2f s, %d copies" (show r) secs (forks () - n1));
  let limit = (Float.of_int (1000 + margin) /. 1000.) +. 1.5 in
  let r, secs = timed (fun () -> E.check_valid_bounded ~timeout:1000 hard) in
  check "on: an undecided bounded question is killed within budget + margin"
    (Poly.equal r `Timeout && Float.(secs < limit))
    (sprintf "%s in %.2f s (limit %.1f s)" (show r) secs limit);
  check "on: ... and no child is left" (no_child ()) "";
  let r, secs =
    timed (fun () ->
        PE.check_valid_maybe_forked ~timeout:1000 ~id:(Some 7512)
          Map.Poly.empty hard)
  in
  check "on: the helper kills the same question within budget + margin"
    (Poly.equal r `Timeout && Float.(secs < limit))
    (sprintf "%s in %.2f s"
       (match r with
       | `Valid -> "valid"
       | `Invalid _ -> "invalid"
       | `Timeout -> "timeout"
       | `Unknown s -> "unknown " ^ s
       | _ -> "other")
       secs);
  check "on: ... and no child is left" (no_child ()) "";
  let r, _ = timed (fun () -> E.check_valid_bounded ~timeout:1000 valid) in
  check "on: the bounded ask proves the valid question" (Poly.equal r `Valid)
    (show r);
  let r, _ = timed (fun () -> E.check_valid_bounded ~timeout:1000 invalid) in
  check "on: the bounded ask refutes the invalid question"
    (Poly.equal r `Invalid)
    (show r);
  Atomic.set PE.fork_quantified_margin_ms None;
  if !failures = 0 then printf "OK\n"
  else (
    printf "FAILED: %d\n" !failures;
    exit 1)
