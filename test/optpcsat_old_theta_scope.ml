open Core
open Ast
open Ast.Logic

let p = Ident.Tvar "P_old_theta_scope"
let x = Ident.Tvar "x_old_theta_scope"

let argument_sort pcsp =
  match Sort.args_of (Map.Poly.find_exn (PCSP.Problem.senv_of pcsp) p) with
  | [ sort ] -> sort
  | _ -> failwith "unexpected optimization-target sort"

let candidate sort =
  let arg = ExtTerm.mk_var x in
  ExtTerm.mk_lambda
    [ (x, sort) ]
    (Term.mk_apps (BoolTerm.mk_eq sort) [ arg; arg ])

let problem sort constant =
  let senv = Map.Poly.singleton p (Sort.mk_fun [ sort; BoolTerm.SBool ]) in
  PCSP.Problem.of_formulas ~params:(PCSP.Params.make senv)
    (Set.Poly.singleton (Map.Poly.empty, ExtTerm.mk_var_app p [ constant ]))

let int_problem () = problem IntTerm.SInt (IntTerm.mk_int Z.zero)
let real_problem () = problem RealTerm.SReal (RealTerm.mk_real Q.zero)

module Solver : PCSPSolver.Solver.SolverType = struct
  let solve ?timeout ?bpvs ?print_sol ?preds ?copreds ?objective pcsp =
    ignore (timeout, bpvs, print_sol, preds, copreds, objective);
    Ok
      ( PCSP.Problem.Sat (Map.Poly.singleton p (candidate (argument_sort pcsp))),
        0 )

  let solve_with_kind_certificates ?timeout ?bpvs pcsp =
    Result.map (solve ?timeout ?bpvs pcsp) ~f:(fun (sol, iter) ->
        (sol, iter, Map.Poly.empty))

  let solve_with_pqe_evidence ?timeout ?objective pcsp =
    Result.map (solve ?timeout ?objective pcsp) ~f:(fun (sol, iter) ->
        (sol, iter, None))

  let preprocess ?bpvs pcsp =
    ignore bpvs;
    Ok pcsp

  let reset () = ()
  let push () = ()
  let pop () = ()
end

type run_mode = Sequential | Concurrent

let run_mode = Atomic.make Sequential
let sync_mutex = Stdlib.Mutex.create ()
let sync_condition = Stdlib.Condition.create ()
let int_ready = ref false
let real_done = ref false

let set_flag flag =
  Stdlib.Mutex.protect sync_mutex (fun () ->
      flag := true;
      Stdlib.Condition.broadcast sync_condition)

let wait_for flag =
  Stdlib.Mutex.lock sync_mutex;
  while not !flag do
    Stdlib.Condition.wait sync_condition sync_mutex
  done;
  Stdlib.Mutex.unlock sync_mutex

module Checker : OptPCSat.OptimalityChecker.OptimalityCheckerType = struct
  let check ?only_simple _ _ pcsp _ theta =
    ignore only_simple;
    if Poly.equal (Atomic.get run_mode) Concurrent then
      if Poly.equal (argument_sort pcsp) IntTerm.SInt then (
        set_flag int_ready;
        wait_for real_done)
      else set_flag real_done;
    CHCOpt.Problem.OptSat theta
end

module Improver : OptPCSat.NonOptChecker.NonOptCheckerType = struct
  let improve _ _ _ = (ExtTerm.mk_bool true, Map.Poly.empty)
  let gen_maxc _ _ _ = (Map.Poly.empty, ExtTerm.mk_bool true)
  let is_dup _ = true
  let is_ddown _ = false
end

module Optimizer =
  OptPCSat.Optimizer.Make (Solver) (Checker) (Checker) (Improver)
    (struct
      let config = Result.ok_or_failwith (OptPCSat.Config.of_yojson (`Assoc []))
    end)

let optimize pcsp = fst (Optimizer.optimize [ p ] pcsp)

let solution_sort = function
  | CHCOpt.Problem.OptSat theta | CHCOpt.Problem.OptSatInSpace theta -> (
      let solution = Map.Poly.find_exn theta p in
      match fst (ExtTerm.let_lam solution) with
      | [ (_, sort) ] -> Some sort
      | _ -> None)
  | _ -> None

let has_sort solution expected =
  Option.exists (solution_sort solution) ~f:(Poly.equal expected)

let protect_real f = Exn.protect ~f ~finally:(fun () -> set_flag real_done)
let bad = ref 0

let check label condition =
  if condition then printf "ok  %s\n%!" label
  else (
    incr bad;
    printf "FAIL  %s\n%!" label)

let () =
  let first = optimize (int_problem ()) in
  let second = optimize (real_problem ()) in
  check "sequential first call keeps its integer target sort"
    (has_sort first IntTerm.SInt);
  check "sequential second call does not reuse the first call's candidate"
    (has_sort second RealTerm.SReal);

  int_ready := false;
  real_done := false;
  Atomic.set run_mode Concurrent;
  let int_run = Domain.spawn (fun () -> optimize (int_problem ())) in
  wait_for int_ready;
  let real_run =
    Domain.spawn (fun () -> protect_real (fun () -> optimize (real_problem ())))
  in
  let real_result = Domain.join real_run in
  let int_result = Domain.join int_run in
  check "overlapping integer call keeps its operation-local candidate"
    (has_sort int_result IntTerm.SInt);
  check "barrier-overlapped real call keeps its operation-local candidate"
    (has_sort real_result RealTerm.SReal);
  printf "optpcsat_old_theta_scope: 4 checks, %d failures\n%!" !bad;
  if !bad <> 0 then exit 1
