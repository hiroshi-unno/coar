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
   its parameter, and when it is not (an argument over two variables, or
   [2 * s1] over the integers, which the one-sort route does not invert) the
   solver must fall back to the constant rather than build a function over a
   variable it cannot express.

   The second half covers the sorted route, for universals and keys that are
   integers and reals together: each key's term is selected in the theory of
   its result's sort over the formula with the other sort's atoms replaced by
   their truth values, each argument inverted in its own sort.  Besides the
   two checks above it checks which route answered (a formula with a cast
   must fall back to the constants), that [(p - k) div c] inverts [2*n + 1]
   only when that inverse is switched on, and that the validity check refuses
   a mutated function (the inverse's constant sign flipped).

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

(* A problem of one formula over universals of both sorts,

     not C_1(s_1) \/ ... \/ (phi /\ K_1(args_1, r_1) /\ ...),

   each key given with its arguments and result, each with its sort. *)
let mixed_problem ~vars ~phi ~keys =
  let consts = List.map vars ~f:(fun (s, sort) -> ("C_" ^ s, s, sort)) in
  let skolem_lits =
    List.map consts ~f:(fun (c, s, sort) ->
        let o = Logic.ExtTerm.to_old_sort sort in
        Formula.mk_neg @@ Formula.mk_atom
        @@ Atom.mk_pvar_app (pv c) [ o ] [ Term.mk_var (tv s) o ])
  in
  let key_atoms =
    List.map keys ~f:(fun (k, ts) ->
        Formula.mk_atom
        @@ Atom.mk_pvar_app (pv k)
             (List.map ts ~f:(fun (_, s) -> Logic.ExtTerm.to_old_sort s))
             (List.map ts ~f:fst))
  in
  let body =
    Formula.or_of (skolem_lits @ [ Formula.and_of (phi :: key_atoms) ])
  in
  let uni_senv =
    Map.Poly.of_alist_exn (List.map vars ~f:(fun (s, sort) -> (tv s, sort)))
  in
  let senv =
    Map.Poly.of_alist_exn
      (List.map keys ~f:(fun (k, ts) -> (k, List.map ts ~f:snd))
      @ List.map consts ~f:(fun (c, _, sort) -> (c, [ sort ]))
      |> List.map ~f:(fun (u, sorts) ->
          (tv u, Logic.Sort.mk_fun (sorts @ [ Logic.BoolTerm.SBool ]))))
  in
  let kind_map = Map.Poly.map senv ~f:(fun _ -> Kind.FN) in
  let params = PCSP.Params.make ~kind_map senv in
  PCSP.Problem.normalize
  @@ PCSP.Problem.of_formulas ~params
       (Set.Poly.singleton (uni_senv, Logic.ExtTerm.of_old_formula body))

(* [mixed_case name ~expect_term ~expect_sorted p]: the mixed problem [p]
   solved with the sorted route on; the solution must be valid, [K] a term or
   a constant as expected, and the route that answered the one expected.
   Returns the solution, for a mutation. *)
let mixed_case name ~expect_term ~expect_sorted ?div_inverse ?pinned pfwcsp =
  let lines = ref [] in
  match
    MuStrat.Solver.SkolemTerms.solve ~mixed_sorts:true ~mixed_terms:true
      ?div_inverse ?pinned
      ~report:(fun l -> lines := l :: !lines)
      pfwcsp
  with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason ->
      fail (sprintf "%s: no solution (%s)" name reason);
      None
  | sol, _, _ ->
      let sorted =
        List.exists !lines ~f:(String.is_substring ~substring:"sorted selection")
      in
      if Bool.equal sorted expect_sorted then
        pass
          (sprintf "%s: answered by the %s route" name
             (if sorted then "sorted" else "constants"))
      else
        fail
          (sprintf "%s: answered by the %s route  (%s)" name
             (if sorted then "sorted" else "constants")
             (String.concat ~sep:"; " (List.rev !lines)));
      if valid pfwcsp sol then pass (name ^ ": the solution is valid")
      else fail (name ^ ": the solution is not valid");
      (match key_mentions_params sol with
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
                 str));
      Some sol

let mixed_cases () =
  let sreal = Logic.RealTerm.SReal and sint = Logic.IntTerm.SInt in
  (* a real-result key over a real argument beside an integer one, with an
     integer atom in a disjunction *)
  let phi1 =
    Formula.and_of
      [
        Formula.geq (rvar "x") (real "0");
        Formula.leq (rvar "x") (real "1");
        Formula.geq (rvar "y") (T_real.mk_radd (rvar "x") (real "2"));
        Formula.leq (rvar "y") (T_real.mk_radd (rvar "x") (real "3"));
        Formula.geq (ivar "n") (int 0);
        Formula.leq (ivar "n") (int 5);
        Formula.or_of
          [ Formula.geq (ivar "n") (int 3); Formula.leq (ivar "m") (int (-1)) ];
      ]
  in
  let vars1 = [ ("n", sint); ("m", sint); ("x", sreal); ("y", sreal) ] in
  let key1 =
    ( "K",
      [
        (ivar "n", sint);
        (T_real.mk_radd (rvar "x") (real "2"), sreal);
        (rvar "y", sreal);
      ] )
  in
  let p1 = mixed_problem ~vars:vars1 ~phi:phi1 ~keys:[ key1 ] in
  let sol1 =
    mixed_case "mixed, real result K(n, x + 2, y)" ~expect_term:true
      ~expect_sorted:true p1
  in
  (* the mutation: the inverse [p - 2] of the argument [x + 2] turned into
     [p + 2]; the check must refuse it *)
  (match sol1 with
  | None -> ()
  | Some sol -> (
      match Map.Poly.find sol (tv "K") with
      | None -> ()
      | Some f ->
          let params, body = Logic.Term.let_lam f in
          let xp = fst (List.nth_exn params 1) in
          let shifted =
            Logic.ExtTerm.of_old_term
              (T_real.mk_radd (Term.mk_var xp T_real.SReal) (real "4"))
          in
          let body' =
            Logic.Term.subst (Map.Poly.singleton xp shifted) body
          in
          let sol' =
            Map.Poly.set sol ~key:(tv "K")
              ~data:(Logic.Term.mk_lambda params body')
          in
          if valid p1 sol' then
            fail "mixed, mutation: the inverse's sign flipped is checked valid"
          else pass "mixed, mutation: the inverse's sign flipped is refused"));
  (* an integer-result key with a real atom in a disjunction *)
  let phi2 =
    Formula.and_of
      [
        Formula.geq (ivar "n") (int 0);
        Formula.leq (ivar "n") (int 5);
        Formula.geq (ivar "k") (T_int.mk_add (ivar "n") (int 1));
        Formula.leq (ivar "k") (T_int.mk_add (ivar "n") (int 4));
        Formula.or_of
          [ Formula.geq (rvar "x") (real "1/2"); Formula.leq (rvar "x") (real "-1/2") ];
      ]
  in
  let vars2 = [ ("n", sint); ("k", sint); ("x", sreal) ] in
  ignore
    (mixed_case "mixed, integer result K(x, n, k)" ~expect_term:true
       ~expect_sorted:true
       (mixed_problem ~vars:vars2 ~phi:phi2
          ~keys:[ ("K", [ (rvar "x", sreal); (ivar "n", sint); (ivar "k", sint) ]) ]));
  (* a pinned key beside the selected one: [P(x, w)] given [w = x] *)
  let phi3 =
    Formula.and_of [ phi1; Formula.geq (rvar "w") (real "0") ]
  in
  let pinned_p =
    let a = Ident.Tvar "pa" and b = Ident.Tvar "pb" in
    Logic.Term.mk_lambda
      [ (a, sreal); (b, sreal) ]
      (Logic.Term.mk_apps (Logic.ExtTerm.mk_eq sreal)
         [ Logic.Term.mk_var b; Logic.Term.mk_var a ])
  in
  ignore
    (mixed_case "mixed, a pinned key P beside K(n, x + 2, y)" ~expect_term:true
       ~expect_sorted:true
       ~pinned:(fun k ->
         if Ident.tvar_equal k (tv "P") then Some pinned_p else None)
       (mixed_problem
          ~vars:(vars1 @ [ ("w", sreal) ])
          ~phi:phi3
          ~keys:[ key1; ("P", [ (rvar "x", sreal); (rvar "w", sreal) ]) ]));
  (* an integer argument [2*n + 1]: determines [n] only by [(p - 1) div 2] *)
  let phi4 =
    Formula.and_of
      [
        Formula.geq (ivar "n") (int 0);
        Formula.leq (ivar "n") (int 5);
        Formula.geq (ivar "k") (T_int.mk_add (ivar "n") (int 1));
        Formula.leq (ivar "k") (T_int.mk_add (ivar "n") (int 4));
        Formula.geq (rvar "x") (real "0");
      ]
  in
  let p4 =
    mixed_problem ~vars:vars2 ~phi:phi4
      ~keys:
        [
          ( "K",
            [
              (T_int.mk_add (T_int.mk_mul (int 2) (ivar "n")) (int 1), sint);
              (rvar "x", sreal);
              (ivar "k", sint);
            ] );
        ]
  in
  ignore
    (mixed_case "mixed, K(2*n + 1, x, k) with the div inverse" ~expect_term:true
       ~expect_sorted:true ~div_inverse:true p4);
  ignore
    (mixed_case "mixed, K(2*n + 1, x, k) without it, a constant"
       ~expect_term:false ~expect_sorted:true p4);
  (* a cast: not sort-separated, so the constants route answers *)
  ignore
    (mixed_case "mixed, a cast to_real(n) <= x falls back" ~expect_term:false
       ~expect_sorted:false
       (mixed_problem ~vars:vars1
          ~phi:
            (Formula.and_of
               [ phi1; Formula.leq (T_irb.mk_int_to_real (ivar "n")) (rvar "y") ])
          ~keys:[ key1 ]))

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
  (* the one-sort route offers no inverse for an integer coefficient other
     than [+-1] ([(p - k) div c] is on the sorted route only) *)
  case "LIA, coefficient 2 K(2 * s1, s2) falls back" ~expect_term:false
    (problem ~sort:sint ~vars:[ "s1"; "s2" ] ~phi:lia_phi
       ~key_args:[ T_int.mk_mul (int 2) (ivar "s1") ]
       ~key_res:(ivar "s2"));
  mixed_cases ();
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
