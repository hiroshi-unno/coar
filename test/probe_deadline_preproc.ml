(* Does the predicate eliminator read a probe's strict deadline exactly when
 * asked ([probes.deadline_in_preprocessing])?
 *
 * A probe's nested solve runs under [SolveDeadline.within ~strict_budget:true],
 * but without the switch nothing in the preprocessing reads that deadline, so a
 * probe whose elimination outlasts its budget runs on.  Checked here:
 *   - [check_in_preprocessing] raises only when the switch is set AND a strict
 *     deadline has passed: not with the switch off, not with no deadline, not
 *     under a non-strict deadline that has passed, not before a strict one
 *     passes;
 *   - [with_preprocessing_check] restores the switch on return and on raise,
 *     and a nested [false] does not clear an enclosing [true];
 *   - [Expired_in_preprocessing] is not asynchronous, so the probes' handlers
 *     (which catch every exception [Common.Timer.is_async] rejects) catch it;
 *   - end to end on a chain of eight unknowns, P0(x) <= x >= 0,
 *     P(i+1)(x) <= P(i)(x), P7(x) => x >= 0: under an expired strict deadline
 *     [elim_pvs] raises [Expired_in_preprocessing] with the switch on and
 *     eliminates every unknown with it off; with the switch on and a generous
 *     deadline it eliminates the same unknowns and leaves the same clauses.
 *
 *   dune build test/probe_deadline_preproc.exe && ./_build/default/test/probe_deadline_preproc.exe *)

open Core
open Ast
open Ast.LogicOld
open PCSatCommon
module PE = Preprocessing.PvarEliminator

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let raises f =
  match f () with
  | () -> false
  | exception SolveDeadline.Expired_in_preprocessing -> true

let sleep s = ignore (Core_unix.nanosleep s)

let () =
  let open SolveDeadline in
  check "switch off, no deadline: no raise" (not (raises check_in_preprocessing));
  check "switch on, no deadline: no raise"
    (not (with_preprocessing_check true (fun () -> raises check_in_preprocessing)));
  check "switch off, strict deadline passed: no raise"
    (not
       (within ~strict_budget:true ~seconds:0.001 (fun () ->
            sleep 0.01;
            raises check_in_preprocessing)));
  check "switch on, non-strict deadline passed: no raise"
    (not
       (with_preprocessing_check true (fun () ->
            within ~seconds:0.001 (fun () ->
                sleep 0.01;
                raises check_in_preprocessing))));
  check "switch on, strict deadline not yet passed: no raise"
    (not
       (with_preprocessing_check true (fun () ->
            within ~strict_budget:true ~seconds:60. (fun () ->
                raises check_in_preprocessing))));
  check "switch on, strict deadline passed: raises"
    (with_preprocessing_check true (fun () ->
         within ~strict_budget:true ~seconds:0.001 (fun () ->
             sleep 0.01;
             raises check_in_preprocessing)));
  check "restored on return" (not (in_preprocessing ()));
  (try with_preprocessing_check true (fun () -> failwith "x")
   with Failure _ -> ());
  check "restored on raise" (not (in_preprocessing ()));
  check "a nested false keeps an enclosing true"
    (with_preprocessing_check true (fun () ->
         with_preprocessing_check false (fun () -> in_preprocessing ())));
  check "not asynchronous (the probes' handlers catch it)"
    (not (Common.Timer.is_async Expired_in_preprocessing))

(* --- end to end through the eliminator --- *)

let int_s = T_int.SInt
let lint = Logic.ExtTerm.of_old_sort int_s
let lbool = Logic.ExtTerm.of_old_sort T_bool.SBool
let n = 8
let pv i = Ident.Pvar (sprintf "P%d" i)
let app i x = Formula.mk_atom (Atom.mk_pvar_app (pv i) [ int_s ] [ x ])
let x = Term.mk_var (Ident.Tvar "x") int_s
let zero = T_int.mk_int Z.zero

let exi_senv =
  Map.Poly.of_alist_exn
    (List.init n ~f:(fun i ->
         (Ident.Tvar (sprintf "P%d" i), Logic.Sort.mk_fun [ lint; lbool ])))

let phis =
  (Formula.mk_imply (Formula.geq x zero) (app 0 x)
  :: List.init (n - 1) ~f:(fun i -> Formula.mk_imply (app i x) (app (i + 1) x)))
  @ [ Formula.mk_imply (app (n - 1) x) (Formula.geq x zero) ]

module E =
  PE.Make
    ((val Common.Debug.Config.disable))
    (struct
      let resolution_threshold = 4
      let resolution_complete_max_clauses = 100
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
      let split_seq_reads = false
      let valid_timeout = 5000
      let valid_rlimit = None
      let seq_axiom_rlimit = None
      let valid_fresh_quantified = false
      let valid_memo = false
      let valid_memo_reasks = 4
      let valid_memo_reask_timeout = 500
      let valid_memo_reask_max_disjuncts = Int.max_value
      let valid_warm_reask_ms = None
      let valid_memo_alpha = false
      let valid_defer_pure_min_disjuncts = None
      let seq_axiom_fallback_ms = None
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

let run () =
  let params = PCSP.Params.make exi_senv in
  let pcsp =
    PCSP.Problem.of_old_formulas ~params
      (Set.Poly.of_list
         (List.map phis ~f:(fun phi ->
              (Map.Poly.singleton (Ident.Tvar "x") int_s, phi))))
  in
  let _, res = E.elim_pvs pcsp in
  let fs = Set.to_list (PCSP.Problem.old_formulas_of res) in
  (* the unknowns the eliminator removed: those no clause left mentions *)
  let left = Set.Poly.union_list (List.map fs ~f:Formula.pvs_of) in
  ( n - Set.length left,
    List.map ~f:Formula.str_of fs |> List.sort ~compare:String.compare )

let () =
  let open SolveDeadline in
  let expired_strict f =
    within ~strict_budget:true ~seconds:0.001 (fun () ->
        sleep 0.01;
        f ())
  in
  let off_elim, off_res = expired_strict run in
  check
    (sprintf "switch off, strict deadline passed: %d of %d unknowns eliminated"
       off_elim n)
    (off_elim = n);
  check "switch on, strict deadline passed: elim_pvs raises"
    (match with_preprocessing_check true (fun () -> expired_strict run) with
    | _ -> false
    | exception Expired_in_preprocessing -> true);
  check "switch restored after the raise" (not (in_preprocessing ()));
  let on_elim, on_res =
    with_preprocessing_check true (fun () ->
        within ~strict_budget:true ~seconds:600. run)
  in
  check "switch on, generous deadline: the same unknowns eliminated"
    (on_elim = off_elim);
  check "switch on, generous deadline: the same clauses left"
    (List.equal String.equal on_res off_res);
  check "mutation: a different clause list is told apart"
    (not (List.equal String.equal on_res ("x" :: off_res)))

let () =
  printf "probe_deadline_preproc: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
