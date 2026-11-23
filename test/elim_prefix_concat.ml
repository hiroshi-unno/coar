(* Does the predicate eliminator's validity question with
   [split_seq_prefix_over_concat] (preprocessor field
   [pvar_elim_split_seq_prefix_over_concat]) ask the rewritten question, and
   does the rewrite decide the question it was built for?

   With the switch, [check_valid] asks each question with every
   [extract (a ++ b) 0 k] replaced by
   [ite (k <= len a) (extract a 0 k) (a ++ extract b 0 (k - len a))], an
   identity in every model.  Checked, through the eliminator's own
   [check_valid] (two instances of [PvarEliminator.Make], switch on and off,
   on two solver instance ids so that neither answers in a solver the other
   has tried; the switch-on instance is asked first):
   - the question of benchmarks/SMT/simple/z3_warm_reask_qf_seq_unsat.smt2
     (the negation of an unsatisfiable quantifier-free sequence formula, so a
     valid question; a disjunction of two instances of the identity, which z3
     left undecided for 10 s under five seeds in a process of its own) is
     answered valid within a budget of 2 s with the switch on;
   - with the switch on, no assertion handed to the solver extracts a prefix
     of a concatenation; with it off the question handed over does (so the
     check is not vacuous);
   - with the switch off, the answer is never [`Invalid] (the question is
     valid); whether it is decided within the same 2 s is printed, not
     required;
   - an invalid question of the shape ([extract (a ++ b) 0 k = extract a 0 k]
     for free [a], [b], [k]) is answered invalid with the switch on and off.
   Prints one line per check and exits 1 on any failure.  Run from the
   repository root:
     dune build test/elim_prefix_concat.exe
     ./_build/default/test/elim_prefix_concat.exe *)

open Core
open Ast
open Ast.LogicOld
module Z = Z3Smt.Z3interface

let failures = ref 0

let check name ok detail =
  printf "%-60s %s  %s\n" name (if ok then "ok" else "FAIL") detail;
  Out_channel.flush stdout;
  if not ok then incr failures

let show = function
  | `Valid -> "valid"
  | `Invalid -> "invalid"
  | `Unknown -> "undecided"

module E (Sw : sig
  val on : bool
end) =
  Preprocessing.PvarEliminator.Make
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
      let valid_timeout = 2000
      let valid_rlimit = None
      let seq_axiom_rlimit = None
      let valid_fresh_quantified = false
      let valid_memo = true
      let valid_memo_reasks = 4
      let valid_memo_reask_timeout = 500
      let valid_memo_reask_max_disjuncts = Int.max_value
      let valid_warm_reask_ms = None
      let valid_memo_alpha = false
      let valid_defer_pure_min_disjuncts = None
      (* no sequence-axiom fallback: the native question alone is measured *)
      let seq_axiom_fallback_ms = Some 0
      let seq_axiom_fallback_once = false
      let seq_axiom_fallback_after_refusal_only = false
      let seq_axiom_fallback_charge_build = false
      let split_seq_prefix_over_concat = Sw.on
      (* the length-only rewrite off: the split alone shapes the questions *)
      let guarded_length_only_sequences = false
      let fork_refused_ms = None
      let cvc5_retry_ms = None
      let cvc5_retry_when_no_unknown_left = false
      let subsume_clauses = false
      let tautology_test = false
      let assign_before_cnf = false
      let merge_definitions = false
    end)

module On = E (struct
  let on = true
end)

module Off = E (struct
  let on = false
end)

(* Each question is dumped by the eliminator's own diagnostic
   ([COAR_ELIM_VALID_DUMP], one SMT-LIB file per solver check), so what is
   inspected is exactly what was handed to the solver, read back with the
   tree's SMT-LIB reader. *)
let dump_root = Filename_unix.temp_dir "elim_prefix_concat" ""
let calls = ref 0

(* a fresh dump directory for the next question (the two eliminator
   instances number their questions from 0 alike, so they must not share
   one) *)
let fresh_dump () =
  incr calls;
  let dir = sprintf "%s/%d" dump_root !calls in
  Core_unix.mkdir_p dir;
  Core_unix.putenv ~key:"COAR_ELIM_VALID_DUMP" ~data:dir;
  dir

let parse file = SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file

(* the formulas of every check dumped in [dir] *)
let asked dir =
  Sys_unix.readdir dir |> Array.to_list
  |> List.filter ~f:(String.is_suffix ~suffix:".smt2")
  |> List.map ~f:(fun f -> Formula.elim_let (parse (dir ^ "/" ^ f)))

(* does a formula extract a prefix of a concatenation? *)
let has_prefix_of_concat phi =
  let found = ref false in
  ignore
    (Formula.map_term phi ~f:(fun t ->
         (match t with
         | Term.FunApp
             ( T_seq.SqExtract _,
               [ Term.FunApp (T_seq.SqConcat _, _, _); off; _ ],
               _ )
           when T_int.is_zero off ->
             found := true
         | _ -> ());
         t));
  !found

let timed f =
  let dir = fresh_dump () in
  let started = Time_float.now () in
  let r = f () in
  ( r,
    Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) started),
    asked dir )

let () =
  printf "Z3 version: %s\n" Z3.Version.to_string;
  On.id () := Some 7401;
  Off.id () := Some 7402;
  (* the reader closes the file's constants existentially and keeps the
     file's lets; the eliminator asks the matrix with the constants free and
     no let (a let binding a sequence would count as a sequence binder and the
     question be refused), which is the same validity question *)
  let rec matrix phi =
    if Formula.is_exists phi then
      let _, body, _ = Formula.let_exists phi in
      matrix body
    else phi
  in
  let hard =
    Formula.negate
      (Formula.elim_let
         (matrix
            (parse "benchmarks/SMT/simple/z3_warm_reask_qf_seq_unsat.smt2")))
  in
  printf "question: %d chars, %s at the top\n"
    (String.length (Formula.str_of hard))
    (if Formula.is_bind hard then "a binder" else "no binder");
  check "the question is not refused by the shape test"
    (not (Z.may_not_return hard)) "";
  let r_on, s_on, asked_on = timed (fun () -> On.check_valid hard) in
  check "on: the benchmark question is valid within 2 s"
    (Poly.equal r_on `Valid && Float.(s_on < 2.5))
    (sprintf "%s in %.2f s" (show r_on) s_on);
  check "on: no asked assertion extracts a prefix of a concatenation"
    ((not (List.is_empty asked_on))
    && List.for_all asked_on ~f:(Fn.non has_prefix_of_concat))
    (sprintf "%d check(s)" (List.length asked_on));
  let r_off, s_off, asked_off = timed (fun () -> Off.check_valid hard) in
  check "off: the question asked still extracts a prefix of a concatenation"
    (List.exists asked_off ~f:has_prefix_of_concat)
    (sprintf "%d check(s)" (List.length asked_off));
  check "off: never invalid" (not (Poly.equal r_off `Invalid))
    (sprintf "%s in %.2f s" (show r_off) s_off);
  printf "off decided the benchmark question within 2 s: %b\n"
    (Poly.equal r_off `Valid);
  (* an invalid question of the shape *)
  let si = T_seq.SSeq T_int.SInt in
  let sv n = Term.mk_var (Ident.Tvar n) si in
  let k = Term.mk_var (Ident.Tvar "epc_k") T_int.SInt in
  let a = sv "epc_a" and b = sv "epc_b" in
  let invalid =
    Formula.eq
      (T_seq.mk_extract T_int.SInt
         (T_seq.mk_concat T_int.SInt a b)
         (T_int.zero ()) k)
      (T_seq.mk_extract T_int.SInt a (T_int.zero ()) k)
  in
  let r1, _, _ = timed (fun () -> On.check_valid invalid) in
  let r2, _, _ = timed (fun () -> Off.check_valid invalid) in
  check "an invalid question of the shape stays invalid, on and off"
    (Poly.equal r1 `Invalid && Poly.equal r2 `Invalid)
    (sprintf "on %s, off %s" (show r1) (show r2));
  if !failures = 0 then printf "OK\n"
  else (
    printf "FAILED: %d\n" !failures;
    exit 1)
