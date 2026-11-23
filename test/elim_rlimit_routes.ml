(* Is every solver check a validity question of the predicate eliminator makes
   bounded by a resource count once the count is set?

   [preprocessor.elimination.questions.rlimit] bounds each check by Z3's resource
   counter ([rlimit], a count of the solver's own steps), and with
   [pvar_elim_valid_kill_factor] the wall clock is only a kill.  A question can
   reach Z3 along several routes before and after its native ask, and a route
   asked outside the count runs under the wall clock alone.  For each route a
   hard question -- the pigeonhole principle for seven pigeons in six holes
   over integers, unsatisfiable, about 400,000 units of Z3's work -- is asked
   through the eliminator's own [check_valid] with the count at [limit] units
   and a kill of 12 times the budget, the resource log on ([COAR_Z3_RLIMIT_LOG]), and the
   test reads back what each check spent:
   - native, pooled and fresh: the question is undecided, and every check
     logged spent at most [limit] units (plus Z3's overshoot of a few
     thousand);
   - the words route ([pvar_elim_words_first]): a question reading an integer
     as a word; its checks (fresh contexts, quantifier-free) were logged and
     each is within the count;
   - the factor equalities ([pvar_elim_implied_factor_equalities]): a
     question with products whose linear facts are the pigeonhole; more
     checks than the native ask were logged, each within the count;
   - the sequence-axiom fallback with no count of its own: under the decided
     count its check is labelled [elim:seqax] and is within [limit];
   - the forked ask of a refused shape ([pvar_elim_fork_refused_ms]): the
     copy's checks are logged by the copy and are within the count;
   - the record's re-ask with [pvar_elim_valid_reask_rlimit] at half the
     count: its checks are within that half;
   - the record's re-ask with no count of its own: its kill is the factor
     times the first ask's budget, not times the shorter re-ask budget;
   - cvc5's retry with [pvar_elim_cvc5_rlimit]: a question cvc5 proves
     without the count (six pigeons) is not proved with a count of 1000;
   - controls that the count is what cuts: each hard question is proved by
     its route with no count, and with the count decided an easy question
     (five pigeons, about 8,000 units) is proved under a 1 ms wall budget that
     cuts it without the count.
   Re-executes itself once to put the log variable in its own environment
   (the solver interface reads it at start-up).  Prints one line per check,
   exits 1 on a failure.  Run from the repository root:
     dune build test/elim_rlimit_routes.exe
     ./_build/default/test/elim_rlimit_routes.exe *)

open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface
module PE = Preprocessing.PvarEliminator

let limit = 20_000

(* Z3 checks its counter between steps, so a check stops a little past the
   limit *)
let overshoot = 5_000
let failures = ref 0

let check name ok detail =
  printf "%-66s %s  %s\n" name (if ok then "ok" else "FAIL") detail;
  Out_channel.flush stdout;
  if not ok then incr failures

let show = function
  | `Valid -> "valid"
  | `Invalid -> "invalid"
  | `Unknown -> "undecided"

module E (Sw : sig
  val rlimit : int option
  val fresh : bool
  val valid_timeout : int
  val fork : int option
  val cvc5 : int option
end) =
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
      let split_seq_reads = false
      let valid_timeout = Sw.valid_timeout
      let valid_rlimit = Sw.rlimit
      let seq_axiom_rlimit = None
      let valid_fresh_quantified = Sw.fresh
      let valid_memo = true
      let valid_memo_reasks = 4
      (* shorter than a first ask's budget, as in the shipped configuration,
         so that the re-ask's kill can be told from the first ask's *)
      let valid_memo_reask_timeout = Int.max 1 (Sw.valid_timeout / 10)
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
      let fork_refused_ms = Sw.fork
      let cvc5_retry_ms = Sw.cvc5
      let cvc5_retry_when_no_unknown_left = false
      let subsume_clauses = false
      let tautology_test = false
      let assign_before_cnf = false
      let merge_definitions = false
    end)

let log_var = "COAR_Z3_RLIMIT_LOG"

(* the CHECK lines appended to the log since [from] lines: label, units,
   outcome, size, quantified, fresh *)
let checks_since log from =
  let lines = try In_channel.read_lines log with _ -> [] in
  List.drop lines from
  |> List.filter_map ~f:(fun l ->
      match String.split l ~on:'\t' with
      | "CHECK" :: _pid :: label :: units :: _secs :: outcome :: _budget :: size
        :: quant :: fresh :: _ ->
          Some
            ( label,
              Option.value (Float.of_string_opt units) ~default:Float.infinity,
              outcome,
              size,
              String.equal quant "true",
              String.equal fresh "true" )
      | _ -> None)

(* the wall-clock budgets (ms) of the CHECK lines appended since [from] *)
let budgets_since log from =
  let lines = try In_channel.read_lines log with _ -> [] in
  List.drop lines from
  |> List.filter_map ~f:(fun l ->
      match String.split l ~on:'\t' with
      | "CHECK" :: _ :: _ :: _ :: _ :: _ :: budget :: _ -> Int.of_string_opt budget
      | _ -> None)

let line_count log = try List.length (In_channel.read_lines log) with _ -> 0

(* ask [f phi] and return the answer with the checks it logged *)
let logged log f phi =
  let from = line_count log in
  let r = f phi in
  (r, checks_since log from)

let within bound cs =
  let b = Float.of_int (bound + overshoot) in
  List.for_all cs ~f:(fun (_, u, _, _, _, _) -> Float.(u <= b))

let describe cs =
  sprintf "%d checks, max %.0f units [%s]" (List.length cs)
    (List.fold cs ~init:0. ~f:(fun m (_, u, _, _, _, _) -> Float.max m u))
    (String.concat ~sep:" "
       (List.map cs ~f:(fun (l, u, o, _, q, f) ->
            sprintf "%s:%.0f:%s%s%s" l u o (if q then ":q" else "")
              (if f then ":fresh" else ""))))

let () =
  let log =
    match Sys.getenv log_var with
    | Some f -> f
    | None ->
        let f = Filename_unix.temp_file "elim_rlimit_routes" ".log" in
        let exe = Sys.get_argv () in
        Core_unix.putenv ~key:log_var ~data:f;
        Core_unix.exec ~prog:"/proc/self/exe" ~argv:(Array.to_list exe) ()
        |> never_returns
  in
  printf "Z3 version: %s, log %s\n" Z3.Version.to_string log;
  let vi n = Term.mk_var (Ident.Tvar n) T_int.SInt in
  (* the negation of the pigeonhole principle for [n] pigeons in [n-1]
     holes: valid, and hard for [n] = 7 *)
  let php n =
    let ps = List.init n ~f:(fun i -> vi (sprintf "elrl_p%d_%d" n i)) in
    Formula.or_of
      (List.concat_map ps ~f:(fun p ->
           [ Formula.lt p (T_int.zero ()); Formula.gt p (T_int.mk_int (Z.of_int (n - 2))) ])
      @ List.concat_mapi ps ~f:(fun i p ->
          List.filter_mapi ps ~f:(fun j q ->
              if i < j then Some (Formula.eq p q) else None)))
  in
  let hard = php 7 and easy = php 5 in
  let module Counted = E (struct
    let rlimit = Some limit
    let fresh = false
    let valid_timeout = 5000
    let fork = None
    let cvc5 = None
  end) in
  let module Free = E (struct
    let rlimit = None
    let fresh = false
    let valid_timeout = 60_000
    let fork = None
    let cvc5 = None
  end) in
  let module Fresh = E (struct
    let rlimit = Some limit
    let fresh = true
    let valid_timeout = 5000
    let fork = None
    let cvc5 = None
  end) in
  let module Forked = E (struct
    let rlimit = Some limit
    let fresh = false
    let valid_timeout = 5000
    let fork = Some 30_000
    let cvc5 = None
  end) in
  let module Cvc5 = E (struct
    let rlimit = Some limit
    let fresh = false
    let valid_timeout = 5000
    let fork = None
    let cvc5 = Some 20_000
  end) in
  let module Tight = E (struct
    let rlimit = Some 1_000_000
    let fresh = false
    let valid_timeout = 1
    let fork = None
    let cvc5 = None
  end) in
  let module TightFree = E (struct
    let rlimit = None
    let fresh = false
    let valid_timeout = 1
    let fork = None
    let cvc5 = None
  end) in
  Counted.id () := Some 7511;
  Free.id () := Some 7512;
  Fresh.id () := Some 7513;
  Forked.id () := Some 7514;
  Cvc5.id () := Some 7515;
  Tight.id () := Some 7516;
  TightFree.id () := Some 7517;
  Atomic.set PE.valid_kill_factor (Some 12);
  (* native, pooled *)
  let r, cs = logged log Counted.check_valid hard in
  check "native pooled: hard question undecided under the count"
    (Poly.equal r `Unknown && (not (List.is_empty cs)) && within limit cs)
    (show r ^ ", " ^ describe cs);
  let r, _ = logged log Free.check_valid hard in
  check "native pooled control: proved with no count" (Poly.equal r `Valid)
    (show r);
  (* native, fresh *)
  let z = Ident.Tvar "elrl_z" in
  let q_hard =
    Formula.forall [ (z, T_int.SInt) ]
      (Formula.mk_or hard (Formula.lt (Term.mk_var z T_int.SInt) (Term.mk_var z T_int.SInt)))
  in
  let r, cs = logged log Fresh.check_valid q_hard in
  check "native fresh: quantified hard question undecided under the count"
    (Poly.equal r `Unknown
    && List.exists cs ~f:(fun (_, _, _, _, _, f) -> f)
    && within limit cs)
    (show r ^ ", " ^ describe cs);
  (* the record's re-ask, at half the count *)
  Atomic.set PE.valid_reask_rlimit (Some (limit / 2));
  let r, cs = logged log Counted.check_valid hard in
  check "re-ask: checks within the re-ask count"
    (Poly.equal r `Unknown && (not (List.is_empty cs)) && within (limit / 2) cs)
    (show r ^ ", " ^ describe cs);
  Atomic.set PE.valid_reask_rlimit None;
  (* the record's re-ask under the first ask's count: its kill is the factor
     times the first ask's budget (5000 ms), not times the short re-ask
     budget, which would let the wall clock cut it before the count *)
  let from = line_count log in
  let r, cs = logged log Counted.check_valid hard in
  let budgets = budgets_since log from in
  check "re-ask under the first count: kill of the first ask's budget"
    (Poly.equal r `Unknown && (not (List.is_empty budgets))
    && within limit cs
    && List.for_all budgets ~f:(fun b -> b = 5000 * 12))
    (show r ^ ", budgets "
    ^ String.concat ~sep:" " (List.map budgets ~f:Int.to_string));
  (* the words route *)
  let x = vi "elrl_x" in
  let word =
    Formula.or_of
      [
        hard;
        Formula.lt x (T_int.zero ());
        Formula.geq x (T_int.mk_int (Z.of_int 256));
        Formula.and_of
          [
            Formula.eq
              (T_irb.mk_int_to_bv ~size:(Some 8) x)
              (T_bv.mk_bvnum ~size:(Some 8) Z.zero);
            Formula.eq x (T_int.mk_int Z.one);
          ];
      ]
  in
  Atomic.set PE.words_first true;
  check "words: the question reads an integer as a word"
    (Zi.reads_int_as_word word) "";
  let r, cs = logged log Counted.check_valid word in
  let words_checks = List.filter cs ~f:(fun (_, _, _, _, q, f) -> f && not q) in
  check "words: route asked, every check within the count"
    (Poly.equal r `Unknown
    && (not (List.is_empty words_checks))
    && within limit cs)
    (show r ^ ", " ^ describe cs);
  let r, cs = logged log Free.check_valid word in
  check "words control: proved with no count" (Poly.equal r `Valid)
    (show r ^ ", " ^ describe cs);
  Atomic.set PE.words_first false;
  (* the factor equalities: products whose linear facts are the pigeonhole *)
  let a = vi "elrl_a" and b = vi "elrl_b" and c = vi "elrl_c" and d = vi "elrl_d" in
  let products =
    Formula.mk_or hard (Formula.eq (T_int.mk_mul a b) (T_int.mk_mul c d))
  in
  Atomic.set PE.implied_factor_equalities true;
  let r, cs = logged log Counted.check_valid products in
  check "factor equalities: more checks than the native ask, each within"
    (Poly.equal r `Unknown && List.length cs >= 2 && within limit cs)
    (show r ^ ", " ^ describe cs);
  Atomic.set PE.implied_factor_equalities false;
  (* the sequence-axiom fallback, with no count of its own *)
  Zi.set_seq_axiom_fallback 30_000;
  let s = Term.mk_var (Ident.Tvar "elrl_s") (T_seq.SSeq T_int.SInt) in
  let seq_q =
    Formula.mk_or hard (Formula.lt (T_seq.mk_len T_int.SInt s) (T_int.zero ()))
  in
  let r, cs = logged log Counted.check_valid seq_q in
  let seqax = List.filter cs ~f:(fun (l, _, _, _, _, _) -> String.is_suffix l ~suffix:":seqax") in
  check "fallback: its check labelled, within the count"
    (Poly.equal r `Unknown && (not (List.is_empty seqax)) && within limit cs)
    (show r ^ ", " ^ describe cs);
  Atomic.set Zi.seq_axiom_fallback_budget None;
  (* the forked ask of a refused shape: a quantifier binding a sequence *)
  let v = Ident.Tvar "elrl_v" in
  let refused =
    Formula.forall
      [ (v, T_seq.SSeq T_int.SInt) ]
      (Formula.mk_or hard
         (Formula.lt (T_seq.mk_len T_int.SInt (Term.mk_var v (T_seq.SSeq T_int.SInt))) (T_int.zero ())))
  in
  check "fork: the question is refused by the shape test" (Zi.may_not_return refused) "";
  let r, cs = logged log Forked.check_valid refused in
  check "fork: the copy's checks logged, each within the count"
    (Poly.equal r `Unknown && (not (List.is_empty cs)) && within limit cs)
    (show r ^ ", " ^ describe cs);
  (* cvc5 with a count of its own *)
  let mid = php 6 in
  Atomic.set PE.cvc5_rlimit (Some 1000);
  let r, _ = logged log Cvc5.check_valid mid in
  check "cvc5: not proved under cvc5's count" (Poly.equal r `Unknown) (show r);
  Atomic.set PE.cvc5_rlimit None;
  let r, _ = logged log Cvc5.check_valid (Formula.mk_or mid (Formula.mk_false ())) in
  check "cvc5 control: proved with no cvc5 count (Z3 cut by its own)"
    (Poly.equal r `Valid) (show r);
  (* the count decides, not the wall clock: the 1 ms budget becomes a 100 s
     kill *)
  Atomic.set PE.valid_kill_factor (Some 100_000);
  let r, cs = logged log Tight.check_valid easy in
  check "kill: an easy question proved under a 1 ms budget the kill replaces"
    (Poly.equal r `Valid) (show r ^ ", " ^ describe cs);
  Atomic.set PE.valid_kill_factor None;
  let r, _ = logged log TightFree.check_valid easy in
  check "kill control: the 1 ms wall budget alone does not prove it"
    (not (Poly.equal r `Valid)) (show r);
  if !failures = 0 then printf "OK\n"
  else (
    printf "FAILED: %d\n" !failures;
    exit 1)
