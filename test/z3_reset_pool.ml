(* Does a pooled Z3 solver, after [Z3.Solver.reset], decide what a fresh
   context decides?

   The solver interface asks a question that must not lose a quantified
   decision in a context of its own, and so creates a new context for it.  A
   new context costs a forced full major collection (the collector does not see
   a context's memory, so dropped contexts are released only by finalisers).  A
   reset solver in a context that already exists would avoid both, provided the
   reset solver is as able as a fresh one.  The known loss is the combined
   solver's switch to incremental mode: a solver that has been pushed, or a
   context holding a recursive function definition, answers a quantified goal
   with the smt core alone, without the tactic preprocessing that decides it.

   The goal is the incremental canary's satisfiable quantified query
   (benchmarks/SMT/simple/z3_incremental_mode_quantified_sat.smt2).  Whether
   even a fresh context decides it is a coin over the internal identifiers of
   its terms, so each case is asked over [draws] shifts (k unrelated constants
   declared before the goal) and reported as a count, as the canary does.

   Cases, each in a context of its own per draw:
     fresh            a new context and solver                       (baseline)
     fresh-pushed     a new context whose solver was pushed and popped
     reset-after-qf   earlier unrelated quantifier-free queries in the context,
                      asked with push/pop as a pooled instance asks them, then
                      [Solver.reset] and the goal
     reset-after-q    the same with an earlier unrelated quantified query
     new-solver       the context of reset-after-qf, a second solver made in
                      it ([Solver.mk_solver]) instead of a reset
     reset-after-rec  an earlier query in the context declared a recursive
                      function (define-fun-rec), then [Solver.reset]
   No case may answer unsat: the goal is satisfiable.  Prints one line per case
   and exits 0 unless a draw answered unsat (exit 1).

   A second question, about a reused context's other property: a quantifier-
   free sequence question that times out in a solver of its own under every
   seed was seen to be decided by asking it a second time in the same solver,
   inside push/pop, once the first ask had had at least 100 ms.  Is that
   "warm re-ask" kept when the solver is reset between the two asks, as a
   pooled clean context would be, or when the second ask simply checks the
   same assertions again?  The question is
   benchmarks/SMT/simple/z3_warm_reask_qf_seq_unsat.smt2 (an
   unsatisfiable formula; a [sat] would be wrong).  Each case, per seed of
   [warm_seeds], in a fresh context:
     cold             one ask with the long budget
     pushed-once      push, assert, one ask with the long budget
     pushpop-noask    push/assert/pop with no ask, then push/assert/check(long)
     pushpop-Nms      as pushpop with a first ask of N ms
     pushpop          push/assert/check(short)/pop, then push/assert/check(long)
     same-solver      assert, check(short), check(long) on the same assertions
     reset-between    push/assert/check(short)/pop, [Solver.reset], assert,
                      check(long)
     reset-noscope    assert, check(short), [Solver.reset], assert, check(long)
     new-solver       assert, check(short) in one solver, then assert and
                      check(long) in a second solver of the same context
   One line per case: the count decided over the seeds and the per-seed
   answers. *)

open Core

let file = "benchmarks/SMT/simple/z3_incremental_mode_quantified_sat.smt2"
let draws = 16
let timeout_ms = 20000

type outcome = Sat | Unsat | Undecided

let set_timeout ctx solver =
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") timeout_ms;
  Z3.Solver.set_parameters solver params

let parse ctx text =
  Z3.AST.ASTVector.to_expr_list
  @@ Z3.SMT.parse_smtlib2_string ctx text [] [] [] []

(* earlier queries a pooled instance has answered: each inside a scope *)
let qf_history =
  [
    "(declare-const u Int) (declare-const v Int) (assert (> u (+ v 3))) (assert \
     (< u 10))";
    "(declare-const w Int) (declare-const s (Seq Int)) (assert (= (seq.len s) \
     w)) (assert (> w 2))";
    "(declare-datatypes ((P 0)) (((pr (fst Int) (snd Bool))))) (declare-const \
     q P) (assert (= (fst q) 7))";
  ]

let q_history =
  [
    "(declare-fun g (Int) Int) (assert (forall ((x Int)) (>= (g x) x))) \
     (assert (< (g 3) 5))";
  ]

let rec_history =
  [
    "(define-fun-rec unused_rec ((n Int)) Int (ite (<= n 0) 0 (unused_rec (- n \
     1)))) (declare-const r Int) (assert (= (unused_rec r) 0))";
  ]

let ask_history ctx solver history =
  List.iter history ~f:(fun text ->
      Z3.Solver.push solver;
      Z3.Solver.add solver (parse ctx text);
      ignore (Z3.Solver.check solver []);
      Z3.Solver.pop solver 1)

let shift ctx k =
  for i = 1 to k do
    ignore (Z3.Arithmetic.Integer.mk_const_s ctx (sprintf "shift%d" i))
  done

let check ctx solver text =
  set_timeout ctx solver;
  Z3.Solver.add solver (parse ctx text);
  match Z3.Solver.check solver [] with
  | Z3.Solver.SATISFIABLE -> Sat
  | Z3.Solver.UNSATISFIABLE -> Unsat
  | Z3.Solver.UNKNOWN -> Undecided

type how = Fresh | Fresh_pushed | Reset of string list | New_solver

let run how ~k text =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let solver = Z3.Solver.mk_solver ctx None in
  let solver =
    match how with
    | Fresh -> solver
    | Fresh_pushed ->
        Z3.Solver.push solver;
        Z3.Solver.pop solver 1;
        solver
    | Reset history ->
        ask_history ctx solver history;
        Z3.Solver.reset solver;
        solver
    | New_solver ->
        ask_history ctx solver qf_history;
        Z3.Solver.mk_solver ctx None
  in
  shift ctx k;
  check ctx solver text

let warm_file = "benchmarks/SMT/simple/z3_warm_reask_qf_seq_unsat.smt2"
let warm_seeds = [ 0; 1; 2 ]
let short_ms = 500
let long_ms = 5000

let check_with ctx solver ~ms ~seed =
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") ms;
  Z3.Params.add_int params (Z3.Symbol.mk_string ctx "random_seed") seed;
  Z3.Solver.set_parameters solver params;
  match Z3.Solver.check solver [] with
  | Z3.Solver.SATISFIABLE -> Sat
  | Z3.Solver.UNSATISFIABLE -> Unsat
  | Z3.Solver.UNKNOWN -> Undecided

type warm = Cold | Pushed_once | Pushpop_noask | Pushpop_first of int
          | Pushpop | Same_solver | Reset_between | Reset_noscope
          | Warm_new_solver

(* the answer of the LAST ask of the case *)
let warm_run how ~seed text =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let solver = Z3.Solver.mk_solver ctx None in
  let add s = Z3.Solver.add s (parse ctx text) in
  match how with
  | Cold ->
      add solver;
      check_with ctx solver ~ms:long_ms ~seed
  | Pushed_once ->
      Z3.Solver.push solver;
      add solver;
      check_with ctx solver ~ms:long_ms ~seed
  | Pushpop_noask ->
      Z3.Solver.push solver;
      add solver;
      Z3.Solver.pop solver 1;
      Z3.Solver.push solver;
      add solver;
      check_with ctx solver ~ms:long_ms ~seed
  | Pushpop_first ms ->
      Z3.Solver.push solver;
      add solver;
      ignore (check_with ctx solver ~ms ~seed);
      Z3.Solver.pop solver 1;
      Z3.Solver.push solver;
      add solver;
      check_with ctx solver ~ms:long_ms ~seed
  | Pushpop ->
      Z3.Solver.push solver;
      add solver;
      ignore (check_with ctx solver ~ms:short_ms ~seed);
      Z3.Solver.pop solver 1;
      Z3.Solver.push solver;
      add solver;
      check_with ctx solver ~ms:long_ms ~seed
  | Same_solver ->
      add solver;
      ignore (check_with ctx solver ~ms:short_ms ~seed);
      check_with ctx solver ~ms:long_ms ~seed
  | Reset_between ->
      Z3.Solver.push solver;
      add solver;
      ignore (check_with ctx solver ~ms:short_ms ~seed);
      Z3.Solver.pop solver 1;
      Z3.Solver.reset solver;
      add solver;
      check_with ctx solver ~ms:long_ms ~seed
  | Reset_noscope ->
      add solver;
      ignore (check_with ctx solver ~ms:short_ms ~seed);
      Z3.Solver.reset solver;
      add solver;
      check_with ctx solver ~ms:long_ms ~seed
  | Warm_new_solver ->
      add solver;
      ignore (check_with ctx solver ~ms:short_ms ~seed);
      let solver2 = Z3.Solver.mk_solver ctx None in
      add solver2;
      check_with ctx solver2 ~ms:long_ms ~seed

(* the question text up to its [check-sat]: declarations and the assertion *)
let warm_text () =
  let text = In_channel.read_all warm_file in
  match String.substr_index text ~pattern:"(check-sat)" with
  | Some i -> String.prefix text i
  | None -> text

let warm_cases wrong =
  let text = warm_text () in
  printf "warm re-ask: %s, first ask %d ms, second %d ms, seeds %s\n"
    warm_file short_ms long_ms
    (String.concat ~sep:"," (List.map warm_seeds ~f:Int.to_string));
  List.iter
    [
      ("cold", Cold);
      ("pushed-once", Pushed_once);
      ("pushpop-noask", Pushpop_noask);
      ("pushpop-10ms", Pushpop_first 10);
      ("pushpop-100ms", Pushpop_first 100);
      ("pushpop", Pushpop);
      ("same-solver", Same_solver);
      ("reset-between", Reset_between);
      ("reset-noscope", Reset_noscope);
      ("new-solver", Warm_new_solver);
    ]
    ~f:(fun (name, how) ->
      let outcomes =
        List.map warm_seeds ~f:(fun seed ->
            let started = Time_float.now () in
            let r = warm_run how ~seed text in
            ( r,
              Time_float.Span.to_sec
                (Time_float.diff (Time_float.now ()) started) ))
      in
      let decided =
        List.count outcomes ~f:(function Unsat, _ -> true | _ -> false)
      and sat = List.count outcomes ~f:(function Sat, _ -> true | _ -> false) in
      if sat > 0 then wrong := true;
      printf "%-16s decided %d of %d%s  [%s]\n" name decided
        (List.length warm_seeds)
        (if sat > 0 then sprintf "  (%d SAT: WRONG)" sat else "")
        (String.concat ~sep:" "
           (List.map outcomes ~f:(fun (r, secs) ->
                sprintf "%s/%.2fs"
                  (match r with Unsat -> "u" | Sat -> "S" | Undecided -> ".")
                  secs)));
      Out_channel.flush stdout)

let () =
  printf "Z3 version: %s\n" Z3.Version.to_string;
  let text = In_channel.read_all file in
  let cases =
    [
      ("fresh", Fresh);
      ("fresh-pushed", Fresh_pushed);
      ("reset-after-qf", Reset qf_history);
      ("reset-after-q", Reset (qf_history @ q_history));
      ("new-solver", New_solver);
      ("reset-after-rec", Reset (qf_history @ rec_history));
    ]
  in
  let wrong = ref false in
  List.iter cases ~f:(fun (name, how) ->
      let outcomes = List.init draws ~f:(fun k -> run how ~k text) in
      let decided = List.count outcomes ~f:(function Sat -> true | _ -> false)
      and unsat = List.count outcomes ~f:(function Unsat -> true | _ -> false) in
      if unsat > 0 then wrong := true;
      printf "%-16s decided %2d of %d%s  [%s]\n" name decided draws
        (if unsat > 0 then sprintf "  (%d UNSAT: WRONG)" unsat else "")
        (String.concat
           (List.map outcomes ~f:(function
             | Sat -> "s"
             | Unsat -> "U"
             | Undecided -> ".")));
      Out_channel.flush stdout);
  if Array.length (Sys.get_argv ()) <= 1
     || not (String.equal (Sys.get_argv ()).(1) "--canary-only")
  then warm_cases wrong;
  printf "DONE\n";
  if !wrong then exit 1
