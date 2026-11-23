(* Does Z3 still lose a quantified decision in incremental mode, and does the
   solver interface's fresh-context retry still recover it?

   A Z3 solver that has been pushed, or a context that holds a recursive
   function definition, answers a quantified goal with the smt core alone,
   without the tactic preprocessing a fresh solver runs first.  The solver
   interface pushes its pooled solvers routinely, so it can ask a quantified
   query again in a fresh context when the pooled one leaves it undecided
   (always on).  Whether that still earns anything depends on the Z3 version,
   and this test is what says so: if a version stops losing the decision in a
   pushed context, the retry is to be removed.

   WHY IT COUNTS RATHER THAN ASKS ONCE.  On the goal used here
   (benchmarks/SMT/simple/z3_incremental_mode_quantified_sat.smt2), whether a
   FRESH context decides is itself a coin: declaring a few unrelated constants
   before the goal -- which changes nothing but the internal identifiers of its
   terms -- flips the answer between [sat] and "incomplete quantifiers", about
   half of sixteen such draws deciding on Z3 4.15.2, while a pushed context
   decides none of them.  A test that asked once would pass or fail with any
   unrelated change to how the interface builds its terms.  So each case is
   asked over [draws] such shifts and reported as a count.

   Cases:
     raw-fresh    Z3 alone, a fresh context                       (required >= 1)
     raw-pushed   Z3 alone, after (push 1)(pop 1)                 (recorded)
     raw-rec      Z3 alone, fresh, with an unused define-fun-rec  (recorded)
     raw-notexists  Z3 alone, fresh, the goal's universals written
                  [not (exists ... (not ...))]                    (recorded)
     tactic-pushed  Z3's "default" tactic made a solver
                  ([Z3.Solver.mk_solver_t]), after (push 1)(pop 1) (recorded)
     tactic-rec   that tactic solver, fresh, with the unused
                  define-fun-rec                                  (recorded)
     retry        the solver interface with its always-on retry; the goal is
                  conjoined with k trivially true equations, which shifts the
                  identifiers the same way.  Required: every undecided pooled
                  answer was followed by a fresh attempt, every decision of a
                  fresh attempt reached the caller, and, when four or more
                  fresh attempts were asked, they decided at least once
                  (recorded otherwise: the pooled path now decides most draws,
                  so the retry is asked on a draw's say-so).

   WHAT THE THREE LATER CASES SAY (Z3 5.1.0).  The scope condition is a
   property of Z3's default solver, which switches to its incremental core for
   good once pushed: the same context's "default" tactic, made a solver,
   decides as a fresh context does after a push.  The recursive-definition
   condition is not: with any recursive function defined in the context the
   tactic's elimination of unconstrained terms eliminates nothing (its verbose
   trace shows the goal's size unchanged where it otherwise drops three
   terms), so none of the tested solver configurations of that context recovers the
   decision; among these tests only a context without the definition does.  And the negated-existential shape,
   which lost the decision on 4.15.2, decides as the plain goal does on 5.1.0.

   Outcomes and exit codes:
     0  current behaviour: raw-pushed, raw-rec and tactic-rec decide in no
        draw, raw-notexists and tactic-pushed decide in some draw, the required
        cases hold;
     3  "Z3 behaviour changed" -- the required cases hold and a recorded case
        departs from that pattern; not a failure, a signal that the retry and
        what the solver interface assumes about the three conditions should be
        re-measured;
     1  a required case fails, or any draw answers unsat (the goal is
        satisfiable, so that is a wrong answer). *)

open Core
open Ast
open Ast.LogicOld

let file = "benchmarks/SMT/simple/z3_incremental_mode_quantified_sat.smt2"

let notexists_file =
  "benchmarks/SMT/simple/z3_incremental_mode_quantified_notexists_sat.smt2"
let draws = 16
let timeout_ms = 20000

type outcome = Decided_sat | Wrong_unsat | Undecided

let raw ?(tactic = false) ~shift ~prelude ~push text =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  for i = 1 to shift do
    ignore (Z3.Arithmetic.Integer.mk_const_s ctx (sprintf "shift%d" i))
  done;
  let solver =
    if tactic then Z3.Solver.mk_solver_t ctx (Z3.Tactic.mk_tactic ctx "default")
    else Z3.Solver.mk_solver ctx None
  in
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") timeout_ms;
  Z3.Solver.set_parameters solver params;
  if push then (
    Z3.Solver.push solver;
    Z3.Solver.pop solver 1);
  let asts = Z3.SMT.parse_smtlib2_string ctx (prelude ^ text) [] [] [] [] in
  Z3.Solver.add solver (Z3.AST.ASTVector.to_expr_list asts);
  match Z3.Solver.check solver [] with
  | Z3.Solver.SATISFIABLE -> Decided_sat
  | Z3.Solver.UNSATISFIABLE -> Wrong_unsat
  | Z3.Solver.UNKNOWN -> Undecided

let via_interface phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some timeout_ms) ~id:None
      (get_fenv ()) [ phi ]
  with
  | `Sat _ -> Decided_sat
  | `Unsat -> Wrong_unsat
  | `Unknown _ | `Timeout -> Undecided

(* [phi] conjoined with [k] equations [x_i = x_i] over fresh integer
   variables: the same question, with the identifiers of its terms shifted *)
let shifted phi k =
  Formula.and_of
  @@ phi
     :: List.init k ~f:(fun i ->
         let x = Term.mk_var (Ident.Tvar (sprintf "shift%d" i)) T_int.SInt in
         Formula.eq x x)

let count outcomes =
  ( List.count outcomes ~f:(function Decided_sat -> true | _ -> false),
    List.exists outcomes ~f:(function Wrong_unsat -> true | _ -> false) )

let () =
  printf "Z3 version: %s\n" Z3.Version.to_string;
  let text = In_channel.read_all file in
  let unused_rec =
    "(define-fun-rec unused_rec ((n Int)) Int (ite (<= n 0) 0 (unused_rec (- n \
     1))))\n"
  in
  let over f = List.init draws ~f in
  let raw_fresh = over (fun k -> raw ~shift:k ~prelude:"" ~push:false text) in
  let raw_pushed = over (fun k -> raw ~shift:k ~prelude:"" ~push:true text) in
  let raw_rec =
    over (fun k -> raw ~shift:k ~prelude:unused_rec ~push:false text)
  in
  let notexists_text = In_channel.read_all notexists_file in
  let raw_notexists =
    over (fun k -> raw ~shift:k ~prelude:"" ~push:false notexists_text)
  in
  let tactic_pushed =
    over (fun k -> raw ~tactic:true ~shift:k ~prelude:"" ~push:true text)
  in
  let tactic_rec =
    over (fun k ->
        raw ~tactic:true ~shift:k ~prelude:unused_rec ~push:false text)
  in
  let phi = SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  (* Put the pooled instance through an ordinary quantifier-free query first,
     which is asked inside a scope: that is the state a pooled instance is in
     after any earlier query of a run. *)
  ignore
    (Z3Smt.Z3interface.check_sat ~id:None (get_fenv ())
       [ Formula.mk_atom (Atom.mk_true ()) ]);
  let retry = over (fun k -> via_interface (shifted phi k)) in
  let report = Z3Smt.Z3interface.fresh_retry_report () in
  let pooled_unknown = Atomic.get Z3Smt.Z3interface.fresh_retry_pooled_unknown
  and asked = Atomic.get Z3Smt.Z3interface.fresh_retry_attempted
  and refused = Atomic.get Z3Smt.Z3interface.fresh_retry_refused
  and pooled_timeout = Atomic.get Z3Smt.Z3interface.fresh_retry_pooled_timeout
  and fresh_sat = Atomic.get Z3Smt.Z3interface.fresh_retry_sat
  and fresh_decided =
    Atomic.get Z3Smt.Z3interface.fresh_retry_sat
    + Atomic.get Z3Smt.Z3interface.fresh_retry_unsat
  in
  let show name kind outcomes =
    let n, wrong = count outcomes in
    printf "%-11s %-9s decided %2d of %d%s\n" name kind n draws
      (if wrong then "  (AN UNSAT ANSWER: WRONG)" else "");
    (n, wrong)
  in
  let fresh_n, w1 = show "raw-fresh" "required" raw_fresh in
  let pushed_n, w2 = show "raw-pushed" "recorded" raw_pushed in
  let rec_n, w3 = show "raw-rec" "recorded" raw_rec in
  let notexists_n, w5 = show "raw-notexists" "recorded" raw_notexists in
  let tpushed_n, w6 = show "tactic-pushed" "recorded" tactic_pushed in
  let trec_n, w7 = show "tactic-rec" "recorded" tactic_rec in
  let retry_n, w4 = show "retry" "required" retry in
  printf "%s\n" report;
  printf "retry asked on %d of %d draws, the fresh attempts deciding %d%s\n"
    asked draws fresh_decided
    (if asked = 0 then " (the retry path was not exercised in this run)" else "");
  let every_unknown_retried = asked + refused = pooled_unknown in
  (* every draw the pooled path decided, plus every one a fresh attempt
     decided: what the caller receives must be the fresh answer where there
     was one *)
  let fresh_answer_returned =
    retry_n = draws - pooled_unknown - pooled_timeout + fresh_sat
  in
  let failures =
    List.filter_opt
      [
        (if w1 || w2 || w3 || w4 || w5 || w6 || w7 then
           Some "a draw answered unsat"
         else None);
        (if fresh_n = 0 then Some "a fresh context decided in no draw" else None);
        (if not every_unknown_retried then
           Some "an undecided pooled answer was not followed by a fresh attempt"
         else None);
        (if not fresh_answer_returned then
           Some "a decision of a fresh attempt did not reach the caller"
         else None);
        (* Not required: whether the retry is asked at all is a draw.  The
           interface asks a quantified question without a scope (it resets the
           pooled solver instead of pushing), so the pooled path decides as a
           fresh context does on most draws -- 16 of 16 on 2026-10-28, 15 of 16
           on 2026-10-31 -- and no input state was found that makes it lose
           deterministically: a recursive definition planted in the pooled
           context by an earlier query left it deciding 15 of 16.  So the
           fresh attempts' decisions are reported below, and their absence is
           a failure only when the retry was asked often enough to expect one
           (four undecided pooled draws: the fresh context decides about seven
           draws in sixteen). *)
        (if fresh_decided = 0 && asked >= 4 then
           Some "the fresh attempts of the retry decided in none of four or more draws"
         else None);
      ]
  in
  if not (List.is_empty failures) then (
    List.iter failures ~f:(printf "FAIL: %s\n");
    exit 1)
  else if pushed_n > 0 || rec_n > 0 then (
    printf "Z3 behaviour changed: the fresh-context retry may be redundant\n";
    exit 3)
  else if trec_n > 0 then (
    printf
      "Z3 behaviour changed: a recursive definition no longer stops the \
       default tactic from deciding\n";
    exit 3)
  else if notexists_n = 0 || tpushed_n = 0 then (
    printf
      "Z3 behaviour changed: the negated-existential shape or the default \
       tactic after a push no longer decides as a fresh context does\n";
    exit 3)
  else (
    printf
      "OK: current behaviour (a pushed context and one holding a recursive \
       definition decide in no draw, the default tactic recovers the first \
       and not the second, the negated-existential shape decides; every \
       undecided pooled answer was retried and its decision returned)\n";
    exit 0)
