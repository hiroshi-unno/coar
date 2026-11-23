(* Does [Logic.Term.subst_rename_on_capture] return what [Logic.Term.subst]
   returns, up to the names of bound variables, on the shape the sat-side
   solution checker gives it: a constraint over predicate variables and a map
   from each to a lambda, possibly with quantifiers nested in its body?

   Cases, each compared against [Logic.Term.subst] by alpha-equivalence:
   (a) a body binder whose name is free in an argument (capture by the body);
   (b) a constraint binder that shadows a key of the map;
   (c) a constraint binder whose name is free in a term of the map's range
       (capture by the constraint);
   (d) a partial application, an over-application, and a lambda whose two
       parameters share a name (the later one shadows);
   (e) a lambda argument to a higher-order parameter, whose substitution
       creates a redex that must be reduced in turn;
   (f) a nested let in the body whose name is free in an argument;
   (g) constraint generation's template substitution: a predicate's template,
       a lambda over hole applications and a quantified hole application,
       into an example atom under the clause's parameter binders, one of
       them named like a template parameter and one like the template's
       bound index;
   (h) constraint generation's renaming (variables to variables, one target
       named like a binder of the disjunction) and grounding (variables to
       closed terms) of a clause's disjunction.
   Then a body with binders nested 300 deep, applied several times, is
   compared and timed both ways; the times are information, not a check. *)
open Core
open Ast
open Ast.Logic

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let int = IntTerm.SInt
let v name = Term.mk_var (Ident.Tvar name)
let tv name = Ident.Tvar name

(* alpha-equivalence: bound names may differ, free names may not *)
let rec alpha env t1 t2 =
  match (t1, t2) with
  | Var (x, _), Var (y, _) -> (
      match List.Assoc.find env ~equal:Ident.tvar_equal x with
      | Some y' -> Ident.tvar_equal y y'
      | None ->
          (not (List.exists env ~f:(fun (_, y') -> Ident.tvar_equal y y')))
          && Ident.tvar_equal x y)
  | Con (s1, _), Con (s2, _) -> Stdlib.( = ) s1 s2
  | App (a1, b1, _), App (a2, b2, _) -> alpha env a1 a2 && alpha env b1 b2
  | Bin (k1, x, s1, b1, _), Bin (k2, y, s2, b2, _) ->
      Stdlib.( = ) k1 k2 && Stdlib.( = ) s1 s2 && alpha ((x, y) :: env) b1 b2
  | Let (x, s1, a1, b1, _), Let (y, s2, a2, b2, _) ->
      Stdlib.( = ) s1 s2 && alpha env a1 a2 && alpha ((x, y) :: env) b1 b2
  | TyApp (a1, s1, _), TyApp (a2, s2, _) ->
      Stdlib.( = ) s1 s2 && alpha env a1 a2
  | TyLam (v1, a1, _), TyLam (v2, a2, _) ->
      Stdlib.( = ) v1 v2 && alpha env a1 a2
  | _ -> false

let env_of l = Map.Poly.of_alist_exn (List.map l ~f:(fun (h, t) -> (tv h, t)))

let agrees name env t =
  let old = Term.subst env t and fast = Term.subst_rename_on_capture env t in
  check (name ^ ": alpha-equivalent to subst") (alpha [] old fast)

let lam ps body = Term.mk_lambda (List.map ps ~f:(fun p -> (tv p, int))) body
let geq a b = ExtTerm.geq_of a b
let forall x body = BoolTerm.forall [ (tv x, int) ] body

let () =
  (* (a) the body binds j; the argument mentions a free j *)
  let env =
    env_of
      [
        ( "h",
          lam [ "x"; "y" ]
            (forall "j" (geq (v "x") (IntTerm.sum [ v "j"; v "y" ]))) );
      ]
  in
  agrees "(a) capture by the body" env (Term.mk_apps (v "h") [ v "j"; v "k" ]);
  (* (b) a constraint binder named like a key *)
  agrees "(b) a binder shadowing a key" env
    (BoolTerm.and_of
       [
         Term.mk_apps (v "h") [ v "a"; v "b" ];
         BoolTerm.exists [ (tv "h", int) ] (geq (v "h") (ExtTerm.zero ()));
       ]);
  (* (c) the range mentions a free y; the constraint binds y around h *)
  let env_c = env_of [ ("h", lam [ "x" ] (geq (v "x") (v "y"))) ] in
  agrees "(c) capture by the constraint" env_c
    (forall "y"
       (BoolTerm.and_of [ Term.mk_app (v "h") (v "y"); geq (v "y") (v "w") ]));
  (* (d) *)
  agrees "(d) a partial application" env (Term.mk_app (v "h") (v "a"));
  agrees "(d) an over-application" env
    (Term.mk_apps (v "h") [ v "a"; v "b"; v "c" ]);
  let env_d = env_of [ ("h", lam [ "x"; "x" ] (geq (v "x") (v "z"))) ] in
  agrees "(d) parameters sharing a name" env_d
    (Term.mk_apps (v "h") [ v "a"; v "b" ]);
  (* (e) a higher-order parameter: h f x = f x, applied to a lambda *)
  let env_e =
    Map.Poly.singleton (tv "h")
      (Term.mk_lambda
         [ (tv "f", Sort.mk_arrow int BoolTerm.SBool); (tv "x", int) ]
         (Term.mk_app (v "f") (v "x")))
  in
  agrees "(e) a created redex" env_e
    (Term.mk_apps (v "h") [ lam [ "z" ] (geq (v "z") (v "q")); v "a" ]);
  (* (f) a let in the body whose name is free in the argument *)
  let env_f =
    env_of
      [
        ( "h",
          lam [ "x" ] (Term.mk_let (tv "t") int (v "x") (geq (v "t") (v "x")))
        );
      ]
  in
  agrees "(f) a let in the body" env_f (Term.mk_app (v "h") (v "t"));
  (* (g) P x y := h1 x y \/ forall j. h2 x j, holes h1 h2 free *)
  let env_g =
    env_of
      [
        ( "P",
          lam [ "x"; "y" ]
            (BoolTerm.or_of
               [
                 Term.mk_apps (v "h1") [ v "x"; v "y" ];
                 forall "j" (Term.mk_apps (v "h2") [ v "x"; v "j" ]);
               ]) );
      ]
  in
  agrees "(g) a template into a parametric atom" env_g
    (forall "x"
       (forall "j"
          (BoolTerm.or_of
             [
               BoolTerm.neg_of (geq (v "x") (v "j"));
               Term.mk_apps (v "P") [ v "j"; v "x" ];
               BoolTerm.neg_of (Term.mk_apps (v "P") [ v "x"; v "c" ]);
             ])));
  (* (h) renaming a, b to j, k and grounding c to 3, under a binder j *)
  let env_h =
    Map.Poly.of_alist_exn
      [
        (tv "a", v "j");
        (tv "b", v "k");
        (tv "c", IntTerm.mk_int (Z.of_int 3));
      ]
  in
  agrees "(h) renaming and grounding a disjunction" env_h
    (BoolTerm.or_of
       [
         forall "j" (geq (v "a") (IntTerm.sum [ v "j"; v "c" ]));
         geq (v "b") (v "a");
         BoolTerm.exists [ (tv "k", int) ] (geq (v "k") (v "c"));
       ]);
  (* deep: 300 nested quantifiers, 5 parameters, applied 6 times *)
  let deep =
    let ps = [ "x0"; "x1"; "x2"; "x3"; "x4" ] in
    let body =
      List.fold (List.init 300 ~f:Fn.id)
        ~init:(geq (v "x0") (v "x4"))
        ~f:(fun acc i ->
          forall (sprintf "b%d" i)
            (BoolTerm.or_of
               [ geq (v (sprintf "b%d" i)) (v (sprintf "x%d" (i % 5))); acc ]))
    in
    lam ps body
  in
  let env_deep = env_of [ ("p", deep) ] in
  let t =
    BoolTerm.and_of
      (List.init 6 ~f:(fun i ->
           Term.mk_apps (v "p")
             (List.init 5 ~f:(fun k -> v (sprintf "a%d_%d" i k)))))
  in
  let time f =
    let t0 = Time_float.now () in
    let r = f () in
    (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))
  in
  let old, t_old = time (fun () -> Term.subst env_deep t) in
  let fast, t_fast = time (fun () -> Term.subst_rename_on_capture env_deep t) in
  check "deep body: alpha-equivalent to subst" (alpha [] old fast);
  printf
    "deep body (information): subst %.3f s, subst_rename_on_capture %.3f s\n"
    t_old t_fast;
  printf "subst_rename_on_capture: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
