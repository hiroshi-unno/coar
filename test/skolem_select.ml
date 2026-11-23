(* Does the model-guided solution of a pure-existential refinement keep its
   contract when a key's arguments are affine rather than variables?

   The strategy-synthesis solver refines one player's strategy by solving a
   small problem whose unknowns are all functional: nullary Skolem constants
   [C_i], one per universal [s_i], and copies [K] of the opponent's strategy
   keys, applied positively as [K(a_1, ..., a_n, r)].  Such a problem is solved
   from one model [M] of the formula with the key atoms weakened to [true]:
   each [C_i] becomes [M(s_i)], and each [K] a function that sends [a(M)] to
   [r(M)].  Where [r] is a variable, model-guided term selection gives a term
   for it over the other variables, and [K] generalises when that term can be
   written over [K]'s own parameters.  With variable arguments that is a
   renaming; with an argument [2 + s1] it needs [s1 = p - 2], which is what is
   tested here.

   Two things are checked for each case, and they fail differently.  The
   solution returned must make every formula of the problem valid -- the check
   is repeated here with the same Z3 query the solver makes, because a
   solution that is not valid refines a strategy with a step nothing supports.
   And the key's function must be, or must not be, a constant: when the
   argument is invertible the point of the extension is that the key mentions
   its parameter, and when it is not ([2 * s1] over the integers, whose inverse
   needs a divisibility guard, or an argument over two variables) the solver
   must fall back to the constant rather than build a function over a
   variable it cannot express.

   The problems are built directly because the shape is produced several
   stages inside a strategy-synthesis run and no input states it. *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  print_endline ("ok    " ^ what)

let tv s = Ident.Tvar s
let pv s = Ident.Pvar s

(* A problem of one formula

     not C_1(s_1) \/ ... \/ not C_n(s_n) \/ (phi /\ K(args, r))

   over universals of sort [sort], with every unknown of kind FN. *)
let problem ~sort ~vars ~phi ~key_args ~key_res =
  let old_sort = Logic.ExtTerm.to_old_sort sort in
  let consts = List.map vars ~f:(fun s -> ("C_" ^ s, s)) in
  let skolem_lits =
    List.map consts ~f:(fun (c, s) ->
        Formula.mk_neg @@ Formula.mk_atom
        @@ Atom.mk_pvar_app (pv c) [ old_sort ] [ Term.mk_var (tv s) old_sort ])
  in
  let key_atom =
    Formula.mk_atom
    @@ Atom.mk_pvar_app (pv "K")
         (List.map (key_args @ [ key_res ]) ~f:(fun _ -> old_sort))
         (key_args @ [ key_res ])
  in
  let body =
    Formula.or_of (skolem_lits @ [ Formula.and_of [ phi; key_atom ] ])
  in
  let uni_senv =
    Map.Poly.of_alist_exn (List.map vars ~f:(fun s -> (tv s, sort)))
  in
  let senv =
    Map.Poly.of_alist_exn
      (("K", List.length key_args + 1)
       :: List.map consts ~f:(fun (c, _) -> (c, 1))
      |> List.map ~f:(fun (u, n) ->
          ( tv u,
            Logic.Sort.mk_fun
              (List.init n ~f:(fun _ -> sort) @ [ Logic.BoolTerm.SBool ]) )))
  in
  let kind_map = Map.Poly.map senv ~f:(fun _ -> Kind.FN) in
  let params = PCSP.Params.make ~kind_map senv in
  PCSP.Problem.normalize
  @@ PCSP.Problem.of_formulas ~params
       (Set.Poly.singleton (uni_senv, Logic.ExtTerm.of_old_formula body))

(* the check the solver makes before it uses a solution *)
let valid pfwcsp sol =
  Set.for_all (PCSP.Problem.formulas_of pfwcsp) ~f:(fun (uni_senv, phi) ->
      let phi =
        Logic.ExtTerm.to_old_fml Map.Poly.empty uni_senv
        @@ Logic.ExtTerm.subst sol phi
      in
      match
        Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None
          (LogicOld.get_fenv ()) phi
      with
      | `Valid -> true
      | _ -> false)

(* does [K]'s function, [fun x_1 ... x_n y -> y = t], mention one of the
   [x_i]? *)
let key_mentions_params sol =
  match Map.Poly.find sol (tv "K") with
  | None -> None
  | Some f ->
      let params, body = Logic.Term.let_lam f in
      let xs =
        List.map (List.drop_last_exn params) ~f:fst |> Set.Poly.of_list
      in
      Some
        ( not (Set.is_empty (Set.inter xs (Logic.Term.fvs_of body))),
          Logic.ExtTerm.str_of f )

let case name ~expect_term pfwcsp =
  match MuStrat.Solver.SkolemTerms.solve pfwcsp with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason ->
      fail (sprintf "%s: no solution (%s)" name reason)
  | sol, _, _ -> (
      if valid pfwcsp sol then pass (name ^ ": the solution is valid")
      else fail (name ^ ": the solution is not valid");
      match key_mentions_params sol with
      | None -> fail (name ^ ": no function for the key")
      | Some (mentions, str) ->
          if Bool.equal mentions expect_term then
            pass
              (sprintf "%s: the key is %s  (%s)" name
                 (if expect_term then "a term over its parameters"
                  else "a constant")
                 str)
          else
            fail
              (sprintf "%s: the key is %s, expected %s  (%s)" name
                 (if mentions then "a term" else "a constant")
                 (if expect_term then "a term" else "a constant")
                 str))

let rvar s = Term.mk_var (tv s) T_real.SReal
let ivar s = Term.mk_var (tv s) T_int.SInt
let real q = T_real.mk_real (Q.of_string q)
let int n = T_int.mk_int (Z.of_int n)

let () =
  let sreal = Logic.RealTerm.SReal and sint = Logic.IntTerm.SInt in
  (* 0 <= s1 <= 1, s1 + 2 <= s2 <= s1 + 3: the selection for [s2] is a term
     over [s1] *)
  let lra_phi =
    Formula.and_of
      [
        Formula.geq (rvar "s1") (real "0");
        Formula.leq (rvar "s1") (real "1");
        Formula.geq (rvar "s2") (T_real.mk_radd (rvar "s1") (real "2"));
        Formula.leq (rvar "s2") (T_real.mk_radd (rvar "s1") (real "3"));
      ]
  in
  case "LRA, variable argument K(s1, s2)" ~expect_term:true
    (problem ~sort:sreal ~vars:[ "s1"; "s2" ] ~phi:lra_phi
       ~key_args:[ rvar "s1" ]
       ~key_res:(rvar "s2"));
  case "LRA, affine argument K(2 + s1, s2)" ~expect_term:true
    (problem ~sort:sreal ~vars:[ "s1"; "s2" ] ~phi:lra_phi
       ~key_args:[ T_real.mk_radd (real "2") (rvar "s1") ]
       ~key_res:(rvar "s2"));
  case "LRA, scaled argument K(3 - 2 * s1, s2)" ~expect_term:true
    (problem ~sort:sreal ~vars:[ "s1"; "s2" ] ~phi:lra_phi
       ~key_args:
         [ T_real.mk_rsub (real "3") (T_real.mk_rmul (real "2") (rvar "s1")) ]
       ~key_res:(rvar "s2"));
  (* an argument over two variables determines neither *)
  case "LRA, two-variable argument K(s1 + s3, s2) falls back" ~expect_term:false
    (problem ~sort:sreal ~vars:[ "s1"; "s2"; "s3" ]
       ~phi:
         (Formula.and_of
            [
              lra_phi;
              Formula.geq (rvar "s3") (real "0");
              Formula.leq (rvar "s3") (real "0");
            ])
       ~key_args:[ T_real.mk_radd (rvar "s1") (rvar "s3") ]
       ~key_res:(rvar "s2"));
  let lia_phi =
    Formula.and_of
      [
        Formula.geq (ivar "s1") (int 0);
        Formula.leq (ivar "s1") (int 5);
        Formula.geq (ivar "s2") (T_int.mk_add (ivar "s1") (int 1));
        Formula.leq (ivar "s2") (T_int.mk_add (ivar "s1") (int 4));
      ]
  in
  case "LIA, affine argument K(s1 + 2, s2)" ~expect_term:true
    (problem ~sort:sint ~vars:[ "s1"; "s2" ] ~phi:lia_phi
       ~key_args:[ T_int.mk_add (ivar "s1") (int 2) ]
       ~key_res:(ivar "s2"));
  case "LIA, negated argument K(3 - s1, s2)" ~expect_term:true
    (problem ~sort:sint ~vars:[ "s1"; "s2" ] ~phi:lia_phi
       ~key_args:[ T_int.mk_sub (int 3) (ivar "s1") ]
       ~key_res:(ivar "s2"));
  (* [s1 = p / 2] needs [2 | p], which a total function cannot assume *)
  case "LIA, coefficient 2 K(2 * s1, s2) falls back" ~expect_term:false
    (problem ~sort:sint ~vars:[ "s1"; "s2" ] ~phi:lia_phi
       ~key_args:[ T_int.mk_mul (int 2) (ivar "s1") ]
       ~key_res:(ivar "s2"));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
