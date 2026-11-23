(* Optional MIP engines: feasible linear models must remain Sat. An
   unavailable engine, unsupported quadratic problem or unclassified solver
   error must be Unknown, never an unsatisfiability claim. The unstructured
   lp adapter also loses certified infeasible statuses; test that conservative
   coverage loss explicitly until a structured adapter exists. *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

type outcome = Found of model | Refuted | Undecided of string

(* Lift the local functor result without conflating unknown and refutation. *)
let solver engine atoms env =
  let module Cfg = struct
    let config = { MIPSolver.Config.engine; verbose = false }
  end in
  let module S = MIPSolver.Solver.Make (Cfg) in
  match S.check_sat atoms env with
  | S.Sat model -> Found model
  | S.Unsat -> Refuted
  | S.Unknown message -> Undecided message

let () =
  let x = Ident.Tvar "x" and y = Ident.Tvar "y" in
  let vx = Term.mk_var x T_int.SInt and vy = Term.mk_var y T_int.SInt in
  (* x + y >= 3, x <= 1, y <= 2, x >= 0, y >= 0: the only integer point with
     both bounds tight is (1, 2) *)
  let atoms =
    [
      T_int.mk_geq (T_int.mk_add vx vy) (T_int.mk_int (Z.of_int 3));
      T_int.mk_leq vx (T_int.mk_int Z.one);
      T_int.mk_leq vy (T_int.mk_int (Z.of_int 2));
      T_int.mk_geq vx (T_int.zero ());
      T_int.mk_geq vy (T_int.zero ());
    ]
  in
  let env = Set.Poly.of_list [ (x, T_int.SInt); (y, T_int.SInt) ] in
  let value_of model v =
    List.find_map model ~f:(fun ((v', _), t) ->
        if Stdlib.( = ) v v' then t else None)
  in
  let glpk_sat =
    match (solver MIPSolver.Config.Glpk) atoms env with
    | Found model ->
        let ints =
          List.filter_map [ x; y ] ~f:(fun v ->
              Option.bind (value_of model v) ~f:(fun t ->
                  match T_int.let_int t with
                  | z -> Some (Z.to_int z)
                  | exception _ -> None))
        in
        Stdlib.( = ) ints [ 1; 2 ]
    | Refuted | Undecided _ -> false
  in
  check "GLPK solves the problem at (1, 2)" glpk_sat;
  let infeasible = T_int.mk_leq vx (T_int.mk_int Z.minus_one) :: atoms in
  check "GLPK infeasible error is conservatively Unknown"
    (match (solver MIPSolver.Config.Glpk) infeasible env with
    | Undecided reason -> not (String.is_empty reason)
    | Found _ | Refuted -> false);
  check "Best_available preserves Sat in a build without lp-gurobi"
    (MIPSolver.GurobiEngine.available
    ||
    match (solver MIPSolver.Config.Best_available) atoms env with
    | Found _ -> true
    | Refuted | Undecided _ -> false);
  check "unavailable explicit Gurobi preserves its error as Unknown"
    (MIPSolver.GurobiEngine.available
    ||
    match (solver MIPSolver.Config.Gurobi) atoms env with
    | Undecided reason -> not (String.is_empty reason)
    | Found _ | Refuted -> false);
  let real_x = Ident.Tvar "mip_quadratic_x" in
  let rx = Term.mk_var real_x T_real.SReal in
  let quadratic =
    [
      Atom.mk_psym_app T_bool.Eq [ T_real.mk_rmul rx rx; T_real.mk_real Q.one ];
    ]
  in
  (* x=1 is an exact satisfying witness. GLPK's unsupported-QCP error is
     not evidence against this formula's satisfiability. *)
  check "satisfiable quadratic unsupported by GLPK is Unknown"
    (match
       (solver MIPSolver.Config.Glpk)
         quadratic
         (Set.Poly.singleton (real_x, T_real.SReal))
     with
    | Undecided reason -> not (String.is_empty reason)
    | Found _ | Refuted -> false);
  check "False conjunction has a direct refutation"
    (match solver MIPSolver.Config.Glpk (Atom.mk_false () :: atoms) env with
    | Refuted -> true
    | Found _ | Undecided _ -> false);
  check "False-only avoids a zero-variable backend call"
    (match solver MIPSolver.Config.Glpk [ Atom.mk_false () ] Set.Poly.empty with
    | Refuted -> true
    | Found _ | Undecided _ -> false);
  check "True-only has an empty satisfying model"
    (match solver MIPSolver.Config.Glpk [ Atom.mk_true () ] Set.Poly.empty with
    | Found [] -> true
    | Found _ | Refuted | Undecided _ -> false);
  check "empty conjunction is satisfiable"
    (match solver MIPSolver.Config.Glpk [] Set.Poly.empty with
    | Found [] -> true
    | Found _ | Refuted | Undecided _ -> false);
  check "negative integer witness is retained"
    (match
       solver MIPSolver.Config.Glpk
         [ Atom.mk_psym_app T_bool.Eq [ vx; T_int.mk_int Z.minus_one ] ]
         (Set.Poly.singleton (x, T_int.SInt))
     with
    | Found model ->
        Option.value_map (value_of model x) ~default:false ~f:(fun t ->
            match t with
            | Term.FunApp (T_int.Int z, [], _) -> Z.equal z Z.minus_one
            | _ -> false)
    | Refuted | Undecided _ -> false);
  (* Exercise the translation independently of check_sat's False shortcut. *)
  check "False translates to an infeasible LP constraint"
    (match
       Lp_glpk.solve ~term_output:false
         (MIP.Problem.of_atoms (Atom.mk_false () :: atoms))
     with
    | Error _ -> true
    | Ok _ -> false);
  List.iter
    [ Z.one; Z.of_int 2 ]
    ~f:(fun rhs ->
      check
        ("constant-only arithmetic refuses without abort: 1=" ^ Z.to_string rhs)
        (match
           solver MIPSolver.Config.Glpk
             [
               Atom.mk_psym_app T_bool.Eq
                 [ T_int.mk_int Z.one; T_int.mk_int rhs ];
             ]
             Set.Poly.empty
         with
        | Undecided reason -> not (String.is_empty reason)
        | Found _ | Refuted -> false));
  check "translated cancellation is guarded despite a source variable"
    (match
       solver MIPSolver.Config.Glpk
         [ Atom.mk_psym_app T_bool.Eq [ T_int.mk_sub vx vx; T_int.zero () ] ]
         (Set.Poly.singleton (x, T_int.SInt))
     with
    | Undecided reason -> not (String.is_empty reason)
    | Found _ | Refuted -> false);
  let z n = T_int.mk_int (Z.of_string n) in
  let int_eq n = Atom.mk_psym_app T_bool.Eq [ vx; z n ] in
  let int_env = Set.Poly.singleton (x, T_int.SInt) in
  let unknown = function
    | Undecided reason -> not (String.is_empty reason)
    | Found _ | Refuted -> false
  in
  check "adjacent large integer contradiction is not certified Sat"
    (unknown
       (solver MIPSolver.Config.Glpk
          [ int_eq "9007199254740992"; int_eq "9007199254740993" ]
          int_env));
  check "exactly representable large integer retains its witness"
    (match
       solver MIPSolver.Config.Glpk [ int_eq "9007199254740992" ] int_env
     with
    | Found model ->
        Option.value_map (value_of model x) ~default:false ~f:(function
          | Term.FunApp (T_int.Int n, [], _) ->
              Z.equal n (Z.of_string "9007199254740992")
          | _ -> false)
    | Refuted | Undecided _ -> false);
  let real_eq q =
    Atom.mk_psym_app T_bool.Eq [ rx; T_real.mk_real (Q.of_string q) ]
  in
  let real_env = Set.Poly.singleton (real_x, T_real.SReal) in
  check "nearby real contradiction is not certified Sat"
    (unknown
       (solver MIPSolver.Config.Glpk
          [ real_eq "0"; real_eq "1/100000000" ]
          real_env));
  check "rounded one-third is declined instead of returning a false model"
    (unknown (solver MIPSolver.Config.Glpk [ real_eq "1/3" ] real_env));
  check "exact one-half retains its real witness"
    (match solver MIPSolver.Config.Glpk [ real_eq "1/2" ] real_env with
    | Found model ->
        Option.value_map (value_of model real_x) ~default:false ~f:(function
          | Term.FunApp (T_real.Real q, [], _) -> Q.equal q (Q.of_string "1/2")
          | _ -> false)
    | Refuted | Undecided _ -> false);
  let unused = Ident.Tvar "mip_irrelevant_model_slot" in
  check "irrelevant missing model value remains permitted"
    (match
       solver MIPSolver.Config.Glpk
         [ int_eq "1" ]
         (Set.add int_env (unused, T_real.SReal))
     with
    | Found model ->
        List.exists model ~f:(fun ((v, _), value) ->
            Stdlib.(v = unused) && Option.is_none value)
    | Refuted | Undecided _ -> false);
  check "omitted needed value cannot certify an open atom"
    (unknown (solver MIPSolver.Config.Glpk [ int_eq "1" ] Set.Poly.empty));
  let huge_real n = T_real.mk_real (Q.of_bigint (Z.pow (Z.of_int 10) n)) in
  check "literal float overflow is safely Unknown"
    (unknown
       (solver MIPSolver.Config.Glpk
          [ Atom.mk_psym_app T_bool.Eq [ rx; huge_real 400 ] ]
          real_env));
  check "derived coefficient overflow is safely Unknown"
    (unknown
       (solver MIPSolver.Config.Glpk
          [
            Atom.mk_psym_app T_bool.Eq
              [
                T_real.mk_rmul (huge_real 200)
                  (T_real.mk_rmul (huge_real 200) rx);
                T_real.mk_real Q.one;
              ];
          ]
          real_env));
  check "NaN from rounded subtraction does not become a refutation"
    (unknown
       (solver MIPSolver.Config.Glpk
          [
            Atom.mk_psym_app T_bool.Eq
              [
                T_real.mk_rmul
                  (T_real.mk_rsub (huge_real 400) (huge_real 400))
                  rx;
                T_real.mk_real Q.one;
              ];
          ]
          real_env));
  check "finite coefficient multiplication retains its exact witness"
    (match
       solver MIPSolver.Config.Glpk
         [
           Atom.mk_psym_app T_bool.Eq
             [
               T_real.mk_rmul
                 (T_real.mk_real (Q.of_int 2))
                 (T_real.mk_rmul (T_real.mk_real (Q.of_int 3)) rx);
               T_real.mk_real (Q.of_int 6);
             ];
         ]
         real_env
     with
    | Found model ->
        Option.value_map (value_of model real_x) ~default:false ~f:(function
          | Term.FunApp (T_real.Real q, [], _) -> Q.equal q Q.one
          | _ -> false)
    | Refuted | Undecided _ -> false);
  (* An atom with no linear row is a refusal: x <> 0 and x mod 2 = 1 are
     satisfiable (x = 1), so only Unknown or an exactly checked Sat is right,
     and an exception escaping check_sat is neither. *)
  let refused_or_exact_sat name atoms =
    check name
      (match solver MIPSolver.Config.Glpk atoms int_env with
      | Undecided reason -> not (String.is_empty reason)
      | Found model -> Option.is_some (value_of model x)
      | Refuted -> false
      | exception _ -> false)
  in
  refused_or_exact_sat "disequality is refused, not a crash"
    [ T_bool.mk_neq vx (T_int.zero ()) ];
  refused_or_exact_sat "remainder is refused, not a crash"
    [
      Atom.mk_psym_app T_bool.Eq
        [ T_int.mk_rem Value.Euclidean vx (z "2"); T_int.one () ];
    ];
  let flag = Ident.Tvar "mip_bool_flag" in
  check "a Bool variable in the environment gets no value, not a crash"
    (match
       solver MIPSolver.Config.Glpk [ int_eq "1" ]
         (Set.add int_env (flag, T_bool.SBool))
     with
    | Found model ->
        List.exists model ~f:(fun ((v, _), value) ->
            Stdlib.(v = flag) && Option.is_none value)
    | Refuted | Undecided _ -> false
    | exception _ -> false);
  printf "mip_engines: %d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
