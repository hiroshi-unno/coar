(* Is a minimality certificate that fixed the other predicates at their current
   values treated as exact only when it is?  The optimality check substitutes
   the current solution for every predicate but the target, so its certificate
   says "no smaller target leaves the others as they are".  For a minimized
   target that is weaker than "no smaller target at all" whenever a predicate
   in the body of a clause with the target in its head could shrink: the
   problem below,

     P(0)        Q(x) => P(x)        minimize P, then Q,

   started from P = Q = true, has P = (x = 0), Q = false as its optimum (Q is
   a target too, so preprocessing keeps it; an unconstrained auxiliary would
   be eliminated as false before any check), but with Q fixed at true the real
   minimality checker certifies P = true.  Only the solving stages are
   stubbed: the initial solution is the seed, and the improver finds the
   optimum after four seconds -- after the checker answers, within the five
   seconds an inexact certificate waits for the improver.  An optimizer that
   takes the certificate for exact ends with P = true, Q = false, which
   (P = (x = 0), Q = false) improves on P without worsening Q.  Pass [-v] for
   the optimizer's trace. *)
open Core
open Ast
open Ast.Logic

let p = Ident.Tvar "P_min_exactness"
let q = Ident.Tvar "Q_min_exactness"
let x = Ident.Tvar "x_min_exactness"
let zero = IntTerm.mk_int Z.zero
let arg = ExtTerm.mk_var x
let lambda body = ExtTerm.mk_lambda [ (x, IntTerm.SInt) ] body
let sort = Sort.mk_fun [ IntTerm.SInt; BoolTerm.SBool ]
let delta = Map.Poly.of_alist_exn [ (p, sort); (q, sort) ]

let seed =
  Map.Poly.of_alist_exn
    [ (p, lambda (ExtTerm.mk_bool true)); (q, lambda (ExtTerm.mk_bool true)) ]

let optimum =
  Map.Poly.of_alist_exn
    [
      (p, lambda (Term.mk_apps (BoolTerm.mk_eq IntTerm.SInt) [ arg; zero ]));
      (q, lambda (ExtTerm.mk_bool false));
    ]

let problem () =
  PCSP.Problem.of_formulas ~params:(PCSP.Params.make delta)
    (Set.Poly.of_list
       [
         (Map.Poly.empty, ExtTerm.mk_var_app p [ zero ]);
         ( Map.Poly.singleton x IntTerm.SInt,
           ExtTerm.imply_of
             (ExtTerm.mk_var_app q [ arg ])
             (ExtTerm.mk_var_app p [ arg ]) );
       ])

let calls = Atomic.make 0

module Solver : PCSPSolver.Solver.SolverType = struct
  let solve ?timeout ?bpvs ?print_sol ?preds ?copreds ?objective _pcsp =
    ignore (timeout, bpvs, print_sol, preds, copreds, objective);
    let answer =
      match Atomic.fetch_and_add calls 1 with
      | 0 -> PCSP.Problem.Sat seed
      | 1 ->
          ignore (Core_unix.nanosleep 4.0);
          PCSP.Problem.Sat optimum
      | _ -> PCSP.Problem.Unsat None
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

let config =
  Result.ok_or_failwith
    (OptPCSat.Config.of_yojson
       (`Assoc
          (if Array.mem ~equal:String.equal (Sys.get_argv ()) "-v" then
             [ ("verbose", `Bool true) ]
           else [])))
  |> OptPCSat.Config.instantiate_ext_files |> Or_error.ok_exn

module MaximalityChecker = (val OptPCSat.MaximalityChecker.make config)
module MinimalityChecker = (val OptPCSat.MinimalityChecker.make config)

module Improver =
  (val OptPCSat.LexicoNonOptChecker.make false
         (Map.Poly.of_alist_exn
            [ (p, Rtype.Assertion.DDown); (q, Rtype.Assertion.DDown) ])
         Map.Poly.empty false
      : OptPCSat.NonOptChecker.NonOptCheckerType)

module Optimizer =
  OptPCSat.Optimizer.Make (Solver) (MaximalityChecker) (MinimalityChecker)
    (Improver)
    (struct
      let config = config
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
      ("P(0) holds", BoolTerm.is_true (apply p 0));
      ("P(1) does not hold", BoolTerm.is_false (apply p 1));
      ("the improver was asked", Atomic.get calls >= 2);
    ]
  in
  List.iter checks ~f:(fun (name, ok) ->
      printf "%s %s\n" (if ok then "ok" else "FAILED") name);
  let failures = List.count checks ~f:(fun (_, ok) -> not ok) in
  printf "optpcsat_min_exactness: %d checks, %d failures\n%!"
    (List.length checks) failures;
  if failures <> 0 then exit 1
