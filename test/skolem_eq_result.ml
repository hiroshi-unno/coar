(* Does model-guided selection return the term a lifted play states for a
   key's result, rather than that result's value in the model?

   On a lifted play the opponent's move is a free variable [s1] of the
   formula (its value lives only in the model), and the refuted side's key is
   applied as [K(s1, r)] with its result [r] a term over that move -- [s1]
   itself after preprocessing has substituted an equality [y = x] away.  The
   published selection (Farzan and Kincaid, IJCAI 2016, Section 4.1) answers
   an equality atom [y = t] of the formula with [t]; the solver reaches that
   case only when the result is a variable of its own, so with [eq_result]
   such a key gets a fresh result [z] and the atom [z = r].  Checked: with
   [eq_result] the key is a term over its parameter where [r] is a term over
   the argument, a constant where [r] is ground, and the solution is valid in
   every case; without it the key is a constant (the old reading, which on
   [forall x. exists y. x = y] proposed one guarded constant per refinement
   and never ended).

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

let case name ~eq_result ~expect_term pfwcsp =
  match MuStrat.Solver.SkolemTerms.solve ~eq_result pfwcsp with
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

let ivar s = Term.mk_var (tv s) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)

let () =
  let sint = Logic.IntTerm.SInt in
  let phi =
    Formula.and_of
      [ Formula.geq (ivar "s1") (int 0); Formula.leq (ivar "s1") (int 5) ]
  in
  let k_res res =
    problem ~sort:sint ~vars:[ "s1" ] ~phi ~key_args:[ ivar "s1" ] ~key_res:res
  in
  (* K(s1, s1): the result is the argument, as [x = y] becomes after
     preprocessing *)
  case "K(s1, s1) with eq_result" ~eq_result:true ~expect_term:true
    (k_res (ivar "s1"));
  case "K(s1, s1) without eq_result" ~eq_result:false ~expect_term:false
    (k_res (ivar "s1"));
  case "K(s1, s1 + 1) with eq_result" ~eq_result:true ~expect_term:true
    (k_res (T_int.mk_add (ivar "s1") (int 1)));
  (* a ground result stays a constant *)
  case "K(s1, 3) with eq_result" ~eq_result:true ~expect_term:false
    (k_res (int 3));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
