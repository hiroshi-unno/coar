open Core
open Ast
open Ast.Logic

let p = Ident.Tvar "P_fixed_contract"
let q = Ident.Tvar "Q_fixed_contract"
let x = Ident.Tvar "x_fixed_contract"
let zero = IntTerm.mk_int Z.zero
let arg = ExtTerm.mk_var x
let lambda body = ExtTerm.mk_lambda [ (x, IntTerm.SInt) ] body
let p_sol = lambda (ExtTerm.leq_of arg zero)
let q_seed = lambda (Term.mk_apps (BoolTerm.mk_eq IntTerm.SInt) [ arg; zero ])
let seed = Map.Poly.of_alist_exn [ (p, p_sol); (q, q_seed) ]
let sort = Sort.mk_fun [ IntTerm.SInt; BoolTerm.SBool ]
let delta = Map.Poly.of_alist_exn [ (p, sort); (q, sort) ]
let calls = ref 0
let fixed_query_seen = ref false

let problem () =
  PCSP.Problem.of_formulas ~params:(PCSP.Params.make delta)
    (Set.Poly.of_list
       [
         (Map.Poly.empty, ExtTerm.mk_var_app q [ zero ]);
         ( Map.Poly.singleton x IntTerm.SInt,
           ExtTerm.imply_of
             (ExtTerm.mk_var_app p [ arg ])
             (ExtTerm.leq_of arg zero) );
       ])

module Solver : PCSPSolver.Solver.SolverType = struct
  let solve ?timeout ?bpvs ?print_sol ?preds ?copreds ?objective pcsp =
    ignore (timeout, bpvs, print_sol, preds, copreds, objective);
    incr calls;
    let answer =
      match !calls with
      | 1 -> PCSP.Problem.Sat seed
      | 2 | 4 -> PCSP.Problem.Unsat None
      | 3 ->
          fixed_query_seen :=
            (not (Map.Poly.mem (PCSP.Problem.senv_of pcsp) p))
            && Set.for_all (PCSP.Problem.formulas_of pcsp) ~f:(fun (_, phi) ->
                not (Set.mem (Term.fvs_of phi) p));
          PCSP.Problem.Sat
            (Map.Poly.singleton q (lambda (ExtTerm.mk_bool true)))
      | _ -> failwith "unexpected extra optimization round"
    in
    Ok (answer, 0)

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

module Improver =
  (val OptPCSat.LexicoNonOptChecker.make false
         (Map.Poly.of_alist_exn
            [ (p, Rtype.Assertion.DUp); (q, Rtype.Assertion.DUp) ])
         Map.Poly.empty false
      : OptPCSat.NonOptChecker.NonOptCheckerType)

module Optimizer =
  OptPCSat.Optimizer.Make (Solver) (Checker) (Checker) (Improver)
    (struct
      let config =
        Result.ok_or_failwith
          (OptPCSat.Config.of_yojson
             (`Assoc [ ("fix_improved_solutions", `Bool true) ]))
    end)

let () =
  let solution, _ = Optimizer.optimize [ p; q ] (problem ()) in
  let theta =
    match solution with
    | CHCOpt.Problem.OptSat theta | CHCOpt.Problem.OptSatInSpace theta -> theta
    | _ -> failwith "optimization did not return a final solution"
  in
  let apply symbol value =
    ExtTerm.beta_reduction
      (Term.mk_apps
         (Map.Poly.find_exn theta symbol)
         [ IntTerm.mk_int (Z.of_int value) ])
    |> ExtTerm.simplify_formula Map.Poly.empty Map.Poly.empty
  in
  let checks =
    [
      !calls = 4;
      !fixed_query_seen;
      BoolTerm.is_false (apply p 1);
      BoolTerm.is_true (apply p (-1));
      BoolTerm.is_true (apply q 1);
    ]
  in
  let failures = List.count checks ~f:not in
  printf "opt_fixed_solution: %d checks, %d failures\n%!" (List.length checks)
    failures;
  if failures <> 0 then exit 1
