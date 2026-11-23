(* Does closing a map of recorded definitions give what substituting the whole
   map into every entry until nothing changes gave, up to the names of bound
   variables, and drop the same entries?

   [PCSP.Problem.extend_sol] closes the definitions recorded for eliminated
   predicates under each other and under the solver's solution, then drops
   every entry that still mentions a predicate.  The closure used to substitute
   the whole map into every entry once per link of the longest chain of
   definitions; it now closes each entry once, depth first, and reuses the
   closed entry.  The reference here is the earlier procedure, kept in this
   file, and the two are compared through [extend_sol] on:
   (a) a chain of definitions, each mentioning the next under a binder of its
       own, ending in the solver's solution;
   (b) a diamond: two definitions sharing a third, which both copies reach;
   (c) a cycle of two definitions, a definition that reaches it, and one that
       does not -- the first three dropped by both, the last kept by both;
   (d) an entry that mentions no key but holds a redex, which both reduce;
   (e) a chain of 12 definitions each mentioning the next twice.
   Every kept entry must be alpha-equivalent, and the kept key sets equal.

   Build and run with
     dune build test/close_subst.exe && ./_build/default/test/close_subst.exe *)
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
  | TyApp (a1, s1, _), TyApp (a2, s2, _) -> Stdlib.( = ) s1 s2 && alpha env a1 a2
  | TyLam (v1, a1, _), TyLam (v2, a2, _) -> Stdlib.( = ) v1 v2 && alpha env a1 a2
  | _ -> false

(* the earlier closure and pruning, the reference *)
let close_iterated subst =
  let keys = Map.key_set subst in
  let rec inner fuel subst =
    let subst' = Map.Poly.map subst ~f:(ExtTerm.subst subst) in
    if
      fuel > 0
      && Map.Poly.exists subst' ~f:(fun term ->
          Set.exists (ExtTerm.fvs_of term) ~f:(Set.mem keys))
      && not (Map.Poly.equal Stdlib.( = ) subst subst')
    then inner (fuel - 1) subst'
    else subst'
  in
  inner (Map.length subst) subst

let prune subst =
  Map.Poly.filter subst ~f:(fun term ->
      let params, body = ExtTerm.let_lam term in
      Set.is_subset (ExtTerm.fvs_of body)
        ~of_:(Set.Poly.of_list @@ List.map ~f:fst params))

let reference sol sol' =
  prune @@ close_iterated
  @@ Map.Poly.merge sol sol' ~f:(fun ~key:_ -> function
    | `Left v | `Right v -> Some v
    | `Both (v, _) -> Some v)

let int = IntTerm.SInt
let tv s = Ident.Tvar s
let v name = Term.mk_var (tv name)
let x = tv "x"
let lam body = Term.mk_lambda [ (x, int) ] body
let app p t = Term.mk_apps (v p) [ t ]
let plus t k = Term.mk_apps (IntTerm.mk_add ()) [ t; IntTerm.mk_int (Z.of_int k) ]
let geq t k = ExtTerm.geq_of t (IntTerm.mk_int (Z.of_int k))

(* p := \x. exists y. y >= x /\ q (y + k) *)
let def_via q k =
  lam
  @@ BoolTerm.mk_exists [ (tv "y", int) ]
  @@ BoolTerm.and_of [ ExtTerm.geq_of (v "y") (v "x"); app q (plus (v "y") k) ]

let compare_case name sol sol' =
  let expected = reference sol sol' in
  match PCSP.Problem.extend_sol (PCSP.Problem.Sat sol) sol' with
  | PCSP.Problem.Sat got ->
      check (name ^ ": the same entries kept")
        (Set.equal (Map.key_set expected) (Map.key_set got));
      Map.Poly.iteri expected ~f:(fun ~key ~data ->
          match Map.Poly.find got key with
          | Some t ->
              check
                (sprintf "%s: %s alpha-equivalent" name (Ident.name_of_tvar key))
                (alpha [] data t)
          | None -> ())
  | _ -> check (name ^ ": still a solution") false

let solver_sol = Map.Poly.of_alist_exn [ (tv "s", lam (geq (v "x") 0)) ]

let () =
  (* (a) *)
  let chain n =
    Map.Poly.of_alist_exn
      (List.init n ~f:(fun i ->
           let next = if i = n - 1 then "s" else sprintf "p%d" (i + 1) in
           (tv (sprintf "p%d" i), def_via next i)))
  in
  compare_case "(a) chain" solver_sol (chain 6);
  (* (b) *)
  let diamond =
    Map.Poly.of_alist_exn
      [
        ( tv "top",
          lam (BoolTerm.or_of [ app "l" (v "x"); app "r" (plus (v "x") 1) ]) );
        (tv "l", def_via "bottom" 1);
        (tv "r", def_via "bottom" 2);
        (tv "bottom", def_via "s" 3);
      ]
  in
  compare_case "(b) diamond" solver_sol diamond;
  (* (c) *)
  let cycle =
    Map.Poly.of_alist_exn
      [
        (tv "c1", def_via "c2" 1);
        (tv "c2", def_via "c1" 2);
        (tv "reach", def_via "c1" 3);
        (tv "free", def_via "s" 4);
      ]
  in
  compare_case "(c) cycle" solver_sol cycle;
  (match
     PCSP.Problem.extend_sol (PCSP.Problem.Sat solver_sol) cycle
   with
  | PCSP.Problem.Sat got ->
      check "(c) the cycle and what reaches it are dropped"
        (not
           (List.exists [ "c1"; "c2"; "reach" ] ~f:(fun k ->
                Map.Poly.mem got (tv k))));
      check "(c) the entry off the cycle is kept" (Map.Poly.mem got (tv "free"))
  | _ -> check "(c) a solution" false);
  (* (d) *)
  let redex =
    Map.Poly.of_alist_exn
      [ (tv "d", lam (Term.mk_apps (lam (geq (v "x") 5)) [ plus (v "x") 1 ])) ]
  in
  compare_case "(d) a redex and no key" solver_sol redex;
  (match PCSP.Problem.extend_sol (PCSP.Problem.Sat solver_sol) redex with
  | PCSP.Problem.Sat got ->
      check "(d) the redex is reduced"
        (match Map.Poly.find got (tv "d") with
        | Some t ->
            let _, body = ExtTerm.let_lam t in
            not (alpha [] body (Term.mk_apps (lam (geq (v "x") 5)) [ plus (v "x") 1 ]))
        | None -> false)
  | _ -> check "(d) a solution" false);
  (* (e) *)
  let fan n =
    Map.Poly.of_alist_exn
      (List.init n ~f:(fun i ->
           let next = if i = n - 1 then "s" else sprintf "f%d" (i + 1) in
           ( tv (sprintf "f%d" i),
             lam
               (BoolTerm.and_of
                  [ app next (v "x"); app next (plus (v "x") i) ]) )))
  in
  compare_case "(e) fan-out chain" solver_sol (fan 12);
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
