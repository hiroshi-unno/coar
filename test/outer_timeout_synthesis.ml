(* Does a budget given around a PCSat call hold when the process timer fires
   while the template synthesizer's SMT query is running?

   [PCSPSolver.solve ~timeout:(Some s)] arms a one-shot SIGALRM that raises
   [Common.Timer.Timeout].  Almost all of a hard synthesis is spent inside the
   synthesis query, so that is where the exception usually arrives.  The
   synthesizer used to read it there as the query's own timeout and go on with
   the next query; the alarm being one-shot, nothing bounded the rest of the
   call.  The synthesis query now always re-raises the exception, and the
   call answers [Timeout] once the budget is spent.

   Fixture 1 is a well-foundedness demand no relation meets: the union of the
   three regions of a real-valued contraction
     0 <= x < 1/10,  y = 1/10 + 0.9635 x
     1/10 <= x <= 2/5, y = 0.9635 x
     1/10 <= x <= 2/5, y = 1/10 + 0.9635 x
   has an infinite chain (from x = 0.05 the first region lifts x above 1/10, the
   second walks it back below 1/10 in finitely many steps, and so on), so PCSat
   can only keep growing its template.  A 2 s budget must end the call with
   [Timeout] well within 2 s plus the longest single query.  Fixture 2 is a
   well-founded demand the same configuration solves; re-raising the timer
   must not stop it from answering [Sat] under a generous budget.

   Given a solver configuration as its argument the check runs on that one
   instead of the default PCSat configuration.

   Run from the repository root (the configuration names nested files by
   relative path):
     dune build test/outer_timeout_synthesis.exe && ./_build/default/test/outer_timeout_synthesis.exe *)

open Core

let ok = ref 0
let bad = ref 0

let report name cond detail =
  if cond then incr ok
  else (
    incr bad;
    printf "VIOLATION %s: %s\n%!" name detail)

let problem_of text =
  let file = Filename_unix.temp_file "outer_timeout" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
  in
  Sys_unix.remove file;
  pcsp

let non_wf_regions =
  "(set-logic HORN)\n\
   (declare-wfp W (Real Real) Bool)\n\
   (assert (forall ((x Real) (y Real)) (=> (and (<= 0.0 x) (< x 0.1) (= y (+ \
   0.1 (* 0.9635 x)))) (W x y))))\n\
   (assert (forall ((x Real) (y Real)) (=> (and (<= 0.1 x) (<= x 0.4) (= y (* \
   0.9635 x))) (W x y))))\n\
   (assert (forall ((x Real) (y Real)) (=> (and (<= 0.1 x) (<= x 0.4) (= y (+ \
   0.1 (* 0.9635 x)))) (W x y))))\n\
   (check-sat)\n"

let wf_regions =
  "(set-logic HORN)\n\
   (declare-wfp W (Int Int) Bool)\n\
   (assert (forall ((x Int) (y Int)) (=> (and (>= x 1) (= y (- x 1))) (W x \
   y))))\n\
   (check-sat)\n"

let () =
  let cfg =
    match
      PCSPSolver.Config.load_ext_file
        (Common.Util.ExtFile.Filename
           (match Sys.get_argv () with
           | [| _; path |] -> path
           | _ -> "./config/solver/pcsat_mustrat.json"))
    with
    | Ok c -> Common.Util.ExtFile.unwrap_or_abort c
    | Error e -> failwith (Error.to_string_hum e)
  in
  let module S = PCSPSolver.Solver.Make (struct
    let config = cfg
  end) in
  let run name budget text =
    let t0 = Time_float.now () in
    let r = S.solve ~timeout:(Some budget) (problem_of text) in
    let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
    let verdict =
      match r with
      | Ok (PCSP.Problem.Sat _, _) -> "sat"
      | Ok (PCSP.Problem.Timeout, _) -> "timeout"
      | Ok (sol, _) -> PCSP.Problem.str_of_sol_with_witness sol
      | Error e -> "error " ^ Error.to_string_hum e
    in
    printf "%s: %s in %.1f s (budget %d s)\n%!" name verdict secs budget;
    (verdict, secs)
  in
  let v, secs = run "non-WF regions" 2 non_wf_regions in
  report "non-WF regions answer" (String.equal v "timeout") v;
  report "non-WF regions within the budget" Float.(secs < 20.)
    (sprintf "%.1f s" secs);
  let v, _ = run "WF countdown" 60 wf_regions in
  report "WF countdown answer" (String.equal v "sat") v;
  printf "outer_timeout_synthesis: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
