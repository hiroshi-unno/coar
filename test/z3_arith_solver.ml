(* Does choosing Z3's arithmetic solver ([Z3interface.with_arith_solver] for
   the pooled queries, [~arith_solver] for [incr_check_sat_unsat_core]) reach
   the solver that answers, keep the queries asked without it as they were,
   and leave every answer as it was?

   Z3's [smt.arith.solver] picks the theory its [smt] core decides linear
   arithmetic with: 6 (the default) the [lp]-based [theory_lra], 2 the older
   simplex-based [theory_arith].  The two report different statistics -- the
   older one counts [arith-pivots], the newer one [arith-make-feasible] -- and
   that is how this test tells which one answered.  Checked:
   (a) on random quantifier-free linear integer formulas, [check_sat] under
       [Some 2] answers what it answers with no setting, wherever both decide,
       and a [Sat] model under [Some 2] satisfies the formula;
   (b) the pooled instance that answered under [Some 2] reports the older
       solver's statistics, and one that answered with no setting the newer
       one's -- the two settings are kept on instances of their own, since a
       solver keeps the theory it was first set up with;
   (c) the same for [incr_check_sat_unsat_core ~arith_solver:(Some 2)] on a
       solver of its own, with its answers equal to those of the call without
       it, over random formulas split into tracked conjuncts;
   (d) outside [with_arith_solver] the setting is gone, also after the body
       raised.

   Mutation-checked by hand: with [add_arith_solver_param] made the identity,
   (b) and (c) fail; with [check_sat] taking its instance from the default pool
   whatever the setting, (b) fails.

   Build and run with
     dune build test/z3_arith_solver.exe && ./_build/default/test/z3_arith_solver.exe *)
open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let rnd = Random.State.make [| 20261003 |]
let ivars = Array.init 4 ~f:(fun i -> Ident.Tvar (sprintf "x%d" i))
let pick a = a.(Random.State.int rnd (Array.length a))
let small () = Random.State.int rnd 7 - 3
let var x = Term.mk_var x T_int.SInt

let linear () =
  List.fold
    (List.init (1 + Random.State.int rnd 3) ~f:(fun _ -> pick ivars))
    ~init:(T_int.mk_int (Z.of_int (small ())))
    ~f:(fun acc x ->
      T_int.mk_add acc (T_int.mk_mul (T_int.mk_int (Z.of_int (small ()))) (var x)))

let atom () =
  let t = linear () and c = T_int.mk_int (Z.of_int (small ())) in
  Formula.mk_atom
    (match Random.State.int rnd 3 with
    | 0 -> T_int.mk_leq t c
    | 1 -> T_int.mk_gt t c
    | _ -> T_bool.mk_eq t c)

let rec gen depth =
  if depth <= 0 then atom ()
  else
    let sub () = gen (depth - 1) in
    match Random.State.int rnd 5 with
    | 0 | 1 -> Formula.mk_and (sub ()) (sub ())
    | 2 -> Formula.mk_or (sub ()) (sub ())
    | 3 -> Formula.mk_neg (sub ())
    | _ -> atom ()

let answer = function
  | `Sat _ -> "sat"
  | `Unsat -> "unsat"
  | `Unknown _ -> "unknown"
  | `Timeout -> "timeout"

let decided a = String.(a = "sat" || a = "unsat")
(* the API spells the keys with spaces where the command line has dashes *)
let keys stats =
  List.map (Z3.Statistics.get_keys stats)
    ~f:(String.map ~f:(function ' ' -> '-' | c -> c))
let older stats = List.mem (keys stats) "arith-pivots" ~equal:String.equal

let newer stats =
  List.mem (keys stats) "arith-make-feasible" ~equal:String.equal

(* the statistics of the instances of a pool that have answered something *)
let pool_stats pool =
  List.map (Hashtbl.Poly.data pool) ~f:(fun (inst : Zi.instance) ->
      Z3.Solver.get_statistics inst.solver)

let holds model phi =
  let sub =
    Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
    @@ List.filter_map model ~f:(fun ((x, _), t) ->
        Option.map t ~f:(fun t -> (x, t)))
  in
  let phi' = Formula.subst sub phi in
  (* a variable the model leaves out is unconstrained: try 0 for it *)
  let zero =
    Map.Poly.of_alist_exn
    @@ List.map (Set.to_list (Formula.tvs_of phi')) ~f:(fun x ->
        (x, T_int.zero ()))
  in
  match
    Zi.check_sat ~id:None Map.Poly.empty
      [ Formula.mk_neg (Formula.subst zero phi') ]
  with
  | `Unsat -> true
  | _ -> false

let () =
  (* (a) and (b) *)
  let agreed = ref 0 in
  for i = 0 to 399 do
    let phi = gen (1 + (i % 5)) in
    let a0 = Zi.check_sat ~id:None Map.Poly.empty [ phi ] in
    let a2 =
      Zi.with_arith_solver (Some 2) (fun () ->
          Zi.check_sat ~id:None Map.Poly.empty [ phi ])
    in
    let s0 = answer a0 and s2 = answer a2 in
    if decided s0 && decided s2 then (
      incr agreed;
      check (sprintf "random %d: %s against %s" i s0 s2) (String.equal s0 s2));
    match a2 with
    | `Sat model -> check (sprintf "random %d: model" i) (holds model phi)
    | _ -> ()
  done;
  check "most random formulas decided both ways" (!agreed > 350);
  let st2 = pool_stats (Zi.pool_of_arith_solver (Some 2)) in
  let st0 = pool_stats (Zi.pool_of_arith_solver None) in
  check "an instance answered under Some 2" (not (List.is_empty st2));
  check "the instances under Some 2 used the simplex-based solver"
    (List.for_all st2 ~f:older);
  check "the default instances used the lp-based solver"
    ((not (List.is_empty st0)) && List.for_all st0 ~f:(fun s -> not (older s)));
  (* (c) *)
  let ctx = Z3.mk_context [ ("model", "true"); ("unsat_core", "true") ] in
  let s0 = Z3.Solver.mk_solver ctx None and s2 = Z3.Solver.mk_solver ctx None in
  let unsat_count = ref 0 in
  for i = 0 to 99 do
    let conjuncts = List.init 4 ~f:(fun _ -> gen (i % 3)) in
    let labelled =
      Map.Poly.of_alist_exn
      @@ List.mapi conjuncts ~f:(fun j phi -> (sprintf "q%d_%d" i j, phi))
    in
    let ask arith s =
      Z3.Solver.reset s;
      match
        Zi.incr_check_sat_unsat_core
          ~tracking_state:(Zi.create_core_tracking_state ()) ~id:None ~arith_solver:arith s ctx
          Map.Poly.empty Set.Poly.empty labelled
      with
      | `Sat _ -> "sat"
      | `Unsat ks ->
          incr unsat_count;
          (* the cores may differ: both are cores *)
          ignore ks;
          "unsat"
      | `Timeout -> "timeout"
      | `Unknown _ -> "unknown"
    in
    let r0 = ask None s0 and r2 = ask (Some 2) s2 in
    check
      (sprintf "incremental %d: %s against %s" i r0 r2)
      (String.equal r0 r2)
  done;
  check "some incremental question is unsat" (!unsat_count > 0);
  check "the incremental solver under Some 2 used the simplex-based solver"
    (older (Z3.Solver.get_statistics s2));
  check "the incremental solver with no setting used the lp-based solver"
    (newer (Z3.Solver.get_statistics s0));
  (* (d) *)
  check "no setting outside"
    (Option.is_none (Stdlib.Domain.DLS.get Zi.arith_solver_key));
  (try Zi.with_arith_solver (Some 2) (fun () -> failwith "inside")
   with Failure _ -> ());
  check "no setting after a raise"
    (Option.is_none (Stdlib.Domain.DLS.get Zi.arith_solver_key));
  printf "z3_arith_solver: %d ok, %d violations (%d random formulas decided both ways)\n"
    !ok !bad !agreed;
  if !bad > 0 then exit 1
