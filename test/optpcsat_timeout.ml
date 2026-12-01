(* A legal inconclusive answer from the improvement solver must survive the
   public optimizer API.  Stub only the solving stages, retaining preprocessing,
   candidate simplification and the real parallel round/priority loop.  The
   initial candidate P(x) = (x = 0) satisfies P(0) and P(x) => x >= 0.
   Both checkers decline to certify it, so no scheduling order can manufacture
   an optimality certificate that hides the improver's answer. *)
open Core
open Ast
open Ast.Logic

let p = Ident.Tvar "P_timeout_contract"
let x = Ident.Tvar "x_timeout_contract"
let zero = IntTerm.mk_int Z.zero
let arg = ExtTerm.mk_var x

let theta =
  Map.Poly.singleton p
    (ExtTerm.mk_lambda
       [ (x, IntTerm.SInt) ]
       (Term.mk_apps (BoolTerm.mk_eq IntTerm.SInt) [ arg; zero ]))

let problem () =
  let senv =
    Map.Poly.singleton p (Sort.mk_fun [ IntTerm.SInt; BoolTerm.SBool ])
  in
  PCSP.Problem.of_formulas ~params:(PCSP.Params.make senv)
    (Set.Poly.of_list
       [
         (Map.Poly.empty, ExtTerm.mk_var_app p [ zero ]);
         ( Map.Poly.singleton x IntTerm.SInt,
           ExtTerm.imply_of
             (ExtTerm.mk_var_app p [ arg ])
             (ExtTerm.geq_of arg zero) );
       ])

let calls = ref 0
let initial_timeout = ref false
let round_answer = ref PCSP.Problem.Timeout

module Solver : PCSPSolver.Solver.SolverType = struct
  let solve ?timeout ?bpvs ?print_sol ?preds ?copreds ?objective _ =
    ignore (timeout, bpvs, print_sol, preds, copreds, objective);
    incr calls;
    Ok
      ( (if !initial_timeout then PCSP.Problem.Timeout
         else if !calls = 1 then PCSP.Problem.Sat theta
         else if !calls = 2 then !round_answer
         else failwith "unexpected additional improvement query"),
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

module Checker : OptPCSat.OptimalityChecker.OptimalityCheckerType = struct
  let check ?only_simple _ _ _ _ _ =
    ignore only_simple;
    CHCOpt.Problem.Unknown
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

let bad = ref 0

let check label ~first_timeout answer expected expected_calls =
  calls := 0;
  initial_timeout := first_timeout;
  round_answer := answer;
  let passed =
    try
      let actual, iter = Optimizer.optimize [ p ] (problem ()) in
      Poly.equal actual expected && iter = 0 && !calls = expected_calls
    with exn ->
      Printf.eprintf "%s raised %s\n%!" label (Exn.to_string exn);
      false
  in
  if passed then Printf.printf "ok  %s\n%!" label
  else (
    incr bad;
    Printf.printf "FAIL  %s (solver calls %d)\n%!" label !calls)

let () =
  check "initial Timeout" ~first_timeout:true PCSP.Problem.Timeout
    CHCOpt.Problem.Timeout 1;
  check "improvement Timeout" ~first_timeout:false PCSP.Problem.Timeout
    CHCOpt.Problem.Timeout 2;
  check "improvement Unknown" ~first_timeout:false PCSP.Problem.Unknown
    CHCOpt.Problem.Unknown 2;
  if !bad <> 0 then Stdlib.exit 1
