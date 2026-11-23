(* Does the clean context pool ([Z3interface.lease_clean_instance], switch
   [clean_reset_pool]) answer what a fresh context answers, keep contexts that
   held a recursive definition out of the pool, and change nothing when off?

   A question that needs a context of its own ([check_sat ~fresh_solver:true],
   the sequence-axiom fallback) gets a fresh context, preceded by a forced full
   major collection, unless the pool is on; then it leases a context that was
   reset after an earlier question and whose solver was never pushed.

   Checks, in one process:
   - off: the incremental canary's quantified goal over [draws] identifier
     shifts, each asked with [~fresh_solver:true]; every ask makes a context
     and the pool's counters stay at 0;
   - on: the same draws after earlier quantifier-free and quantified questions
     in the pool; the pool serves the asks (contexts made at most 2), no draw
     answers unsat, and if the fresh contexts decided some draw the pooled
     ones decide some too (the count is a coin over the identifiers, so the
     two counts are printed, not compared);
   - on: three sequence laws proved by the sequence-axiom fallback in pooled
     contexts, each proved and the later ones served by the pool;
   - on: a question whose environment holds a recursive function: its context
     received the definition, is dropped rather than pooled, and no later
     question is asked in a context that ever received one.
   Prints one line per check and exits 1 on any failure. *)

open Core
open Ast
open Ast.LogicOld
module Z = Z3Smt.Z3interface

let canary = "benchmarks/SMT/simple/z3_incremental_mode_quantified_sat.smt2"
let draws = 16
let timeout_ms = 20000
let failures = ref []
let fail msg = failures := msg :: !failures

let check name ok detail =
  printf "%-44s %s  %s\n" name (if ok then "ok" else "FAIL") detail;
  Out_channel.flush stdout;
  if not ok then fail name

let parse_text text =
  let file = Filename_unix.temp_file "z3_clean_pool" ".smt2" in
  Out_channel.write_all file ~data:text;
  let phi =
    SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
  in
  Core_unix.unlink file;
  phi

let shifted phi k =
  Formula.and_of
  @@ phi
     :: List.init k ~f:(fun i ->
         let x = Term.mk_var (Ident.Tvar (sprintf "cshift%d" i)) T_int.SInt in
         Formula.eq x x)

type outcome = Sat | Unsat | Undecided

let ask_fresh ?(fenv = Map.Poly.empty) phi =
  match
    Z.check_sat ~timeout:(Some timeout_ms) ~fresh_solver:true ~id:None fenv
      [ phi ]
  with
  | `Sat _ -> Sat
  | `Unsat -> Unsat
  | `Unknown _ | `Timeout -> Undecided

let decided outcomes = List.count outcomes ~f:(function Sat -> true | _ -> false)
let unsat outcomes = List.exists outcomes ~f:(function Unsat -> true | _ -> false)

let pool_counts () =
  Atomic.
    ( get Z.clean_pool_hits,
      get Z.clean_pool_misses,
      get Z.clean_pool_returned,
      get Z.clean_pool_dropped_rec )

(* the contexts that have been given a recursive function, and the contexts
   each later query was checked in *)
let rec_ctxs : Z3.context list ref = ref []
let queried_ctxs : Z3.context list ref = ref []

let () =
  printf "Z3 version: %s\n" Z3.Version.to_string;
  Z.set_clean_reset_pool true;
  Z.set_clean_pool_max_uses 2;
  let count = Z.Count { new_context = 3; seq_axiom = 4 } in
  let fresh = Z.{ collection = count; pool = Fresh } in
  let clean = Z.{ collection = count; pool = Clean { max_uses = 3 } } in
  let fresh_off, inherited, collection_inherited, clean_on, clean_max,
      overlay_max, restored =
    Z.with_context_policy fresh (fun () ->
        let fresh_off = not (Z.clean_reset_pool_on ()) in
        let inherited =
          Stdlib.Domain.join
            (Stdlib.Domain.spawn (fun () -> not (Z.clean_reset_pool_on ())))
        in
        let collection_inherited =
          Stdlib.Domain.join
            (Stdlib.Domain.spawn (fun () ->
                 match Z.effective_collection_policy () with
                 | Z.Count { new_context = 3; seq_axiom = 4 } -> true
                 | _ -> false))
        in
        let clean_on, clean_max, overlay_max =
          Z.with_context_policy clean (fun () ->
              ( Z.clean_reset_pool_on (),
                Z.effective_clean_pool_max_uses (),
                Z.with_clean_reset_pool Z.effective_clean_pool_max_uses ))
        in
        (fresh_off, inherited, collection_inherited, clean_on, clean_max, overlay_max,
         not (Z.clean_reset_pool_on ())))
  in
  check "policy: Fresh is exclusive and inherited"
    (fresh_off && inherited && collection_inherited && restored)
    (sprintf "fresh %b pool-inherited %b collection-inherited %b restored %b"
       fresh_off inherited collection_inherited restored);
  check "policy: Clean owns its retirement limit"
    (clean_on && clean_max = 3)
    (sprintf "on %b max %d" clean_on clean_max);
  check "policy: stage overlay uses its own default" (overlay_max = 64)
    (sprintf "overlay max %d" overlay_max);
  let px = Term.mk_var (Ident.Tvar "policy_x") T_int.SInt in
  let policy_goal = Formula.eq px px in
  let made0 = Atomic.get Z.new_contexts in
  Z.with_context_policy fresh (fun () ->
      ignore (ask_fresh policy_goal);
      ignore (ask_fresh policy_goal));
  let fresh_made = Atomic.get Z.new_contexts - made0 in
  let made1 = Atomic.get Z.new_contexts in
  let dropped0 = Atomic.get Z.clean_pool_dropped_uses in
  Z.with_context_policy clean (fun () ->
      ignore (ask_fresh policy_goal);
      ignore (ask_fresh policy_goal);
      ignore (ask_fresh policy_goal));
  let clean_made = Atomic.get Z.new_contexts - made1 in
  let dropped1 = Atomic.get Z.clean_pool_dropped_uses in
  check "policy: scoped Fresh makes every context" (fresh_made = 2)
    (sprintf "%d contexts for 2 questions" fresh_made);
  check "policy: scoped Clean reuses then retires"
    (clean_made = 1 && dropped1 = dropped0 + 1)
    (sprintf "%d contexts for 3 questions, dropped-uses %d -> %d" clean_made
       dropped0 dropped1);
  Z.clear_instance_pool ();
  List.iter
    [
      Z.clean_pool_hits;
      Z.clean_pool_misses;
      Z.clean_pool_returned;
      Z.clean_pool_dropped_rec;
      Z.clean_pool_dropped_raised;
      Z.clean_pool_dropped_uses;
      Z.clean_pool_dropped_full;
    ]
    ~f:(fun counter -> Atomic.set counter 0);
  Z.set_clean_reset_pool false;
  Z.set_clean_pool_max_uses 64;
  (Z.rec_func_decl_hook := fun ctx _ -> rec_ctxs := ctx :: !rec_ctxs);
  (Z.query_solver_hook := fun ctx _ -> queried_ctxs := ctx :: !queried_ctxs);
  let goal = SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true canary in
  (* off *)
  let made0 = Atomic.get Z.new_contexts in
  let off = List.init draws ~f:(fun k -> ask_fresh (shifted goal k)) in
  let made_off = Atomic.get Z.new_contexts - made0 in
  let h, m, r, d = pool_counts () in
  check "off: a context per question" (made_off = draws)
    (sprintf "%d contexts for %d questions" made_off draws);
  check "off: pool untouched" (h = 0 && m = 0 && r = 0 && d = 0)
    (sprintf "hits %d misses %d returned %d dropped-rec %d" h m r d);
  check "off: no unsat" (not (unsat off))
    (sprintf "decided %d of %d" (decided off) draws);
  (* on *)
  Z.set_clean_reset_pool true;
  let qf = parse_text "(declare-const u Int) (declare-const v Int) (assert (> u (+ v 3))) (assert (< u 10))" in
  let q = parse_text "(declare-fun g (Int) Int) (assert (forall ((x Int)) (>= (g x) x))) (assert (< (g 3) 5))" in
  ignore (ask_fresh qf);
  ignore (ask_fresh q);
  let made1 = Atomic.get Z.new_contexts in
  let on = List.init draws ~f:(fun k -> ask_fresh (shifted goal k)) in
  let made_on = Atomic.get Z.new_contexts - made1 in
  let h, m, r, _ = pool_counts () in
  check "on: the pool serves the questions" (made_on <= 2 && h >= draws - 2)
    (sprintf "%d contexts for %d questions; hits %d misses %d returned %d"
       made_on draws h m r);
  check "on: no unsat" (not (unsat on))
    (sprintf "decided %d of %d (fresh contexts: %d of %d)" (decided on) draws
       (decided off) draws);
  check "on: decides some draw when fresh contexts do"
    (decided off = 0 || decided on > 0)
    (sprintf "pooled %d, fresh %d" (decided on) (decided off));
  (* the sequence-axiom fallback in pooled contexts *)
  Z.set_seq_axiom_fallback 5000;
  let laws =
    [
      "(declare-const s (Seq Int)) (declare-const t (Seq Int)) (assert (not (= \
       (seq.len (seq.++ s t)) (+ (seq.len s) (seq.len t)))))";
      "(declare-const s (Seq Int)) (assert (not (= (seq.++ s (as seq.empty \
       (Seq Int))) s)))";
      "(declare-const s (Seq Int)) (declare-const t (Seq Int)) (declare-const \
       w (Seq Int)) (assert (not (= (seq.len (seq.++ (seq.++ s t) w)) \
       (seq.len (seq.++ s (seq.++ t w))))))";
    ]
  in
  let h0, _, _, _ = pool_counts () in
  let made2 = Atomic.get Z.new_contexts in
  let proved =
    List.map laws ~f:(fun text ->
        match
          Z.prove_valid_by_seq_axioms ~timeout:5000 ~id:None Map.Poly.empty
            (Formula.negate (parse_text text))
        with
        | Z.SeqAxProved -> true
        | _ -> false)
  in
  let h1, _, _, _ = pool_counts () in
  let made_fb = Atomic.get Z.new_contexts - made2 in
  check "on: fallback proves the laws"
    (List.for_all proved ~f:Fn.id)
    (String.concat ~sep:" " (List.map proved ~f:Bool.to_string));
  check "on: fallback served by the pool" (made_fb <= 1 && h1 - h0 >= 2)
    (sprintf "%d contexts for %d questions, %d hits" made_fb
       (List.length laws) (h1 - h0));
  (* a recursive definition taints its context.  The question is quantified
     so that the solver interface's finite expansion of known functions (which
     answers a ground question about [cpool_rec] by unfolding it, in a context
     that never declares the function) declines it and the native recursive
     declaration is made. *)
  let rec_phi =
    parse_text
      "(define-fun-rec cpool_rec ((n Int)) Int (ite (<= n 0) 0 (cpool_rec (- n \
       1)))) (declare-const r Int) (assert (forall ((n Int)) (= (cpool_rec n) \
       r))) (assert (= r 0))"
  in
  let fenv = get_fenv () in
  let _, _, r0, d0 = pool_counts () in
  let rec_answer = ask_fresh ~fenv rec_phi in
  let _, _, r1, d1 = pool_counts () in
  check "on: a recursive definition drops the context"
    (d1 = d0 + 1 && r1 = r0 && not (List.is_empty !rec_ctxs))
    (sprintf "dropped-rec %d -> %d, returned %d -> %d, answer %s" d0 d1 r0 r1
       (match rec_answer with Sat -> "sat" | Unsat -> "unsat" | _ -> "undecided"));
  queried_ctxs := [];
  let later = List.init 4 ~f:(fun k -> ask_fresh (shifted qf k)) in
  check "on: no later question in a tainted context"
    (not
       (List.exists !queried_ctxs ~f:(fun c ->
            List.exists !rec_ctxs ~f:(fun t -> phys_equal c t))))
    (sprintf "%d later questions, %d answered sat" (List.length later)
       (List.count later ~f:(function Sat -> true | _ -> false)));
  printf "%s\n" (Z.clean_pool_report ());
  if List.is_empty !failures then printf "OK\n"
  else (
    printf "FAILED: %d\n" (List.length !failures);
    exit 1)
