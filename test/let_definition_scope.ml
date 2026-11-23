(* Is a [let]'s definition read outside the bound name's scope by every
   free-variable function, as [Logic.Term.subst], [rename] and [occurs_free]
   read it (and as SMT-LIB's [let] does)?

   Random formulas over integer variables x0..x5 with nested quantifiers and
   lets reusing those names, where a let's definition is drawn to mention its
   own bound name often ([let x1 = x1 + x2 in ..]).  Checked, per formula:
   - [Logic.Term.fvs_of] holds x iff [occurs_free x] does, for each x0..x5;
   - [fvs_of_shared ()] gives the set [fvs_of] gives;
   - [MuStrat.Solver.TermAlternatives.mem_fv x] agrees with [fvs_of];
   - [subst_sharing sub] is alpha-equivalent to [subst sub] for a random
     substitution (it skips [subst] when [fvs_of] reports no key free, so a
     definition-scoping [fvs_of] left the definition's occurrence alone);
   - the old representation: [LogicOld.Formula.term_sort_env_of] and
     [LogicOld.Term.term_sort_env_of] of the converted formula hold x iff
     [LogicOld.Formula.tvs_of] does.
   A mutant [fvs_of] that removes the bound name from the definition's
   variables too (the shape before the repair) must be told apart.  No solver
   runs.

     dune build test/let_definition_scope.exe && ./_build/default/test/let_definition_scope.exe *)
open Core
open Ast
open Ast.Logic

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    if !bad <= 5 then printf "VIOLATION: %s\n%!" name)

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
  | TyLam (v1, a1, _), TyLam (v2, a2, _) -> Stdlib.( = ) v1 v2 && alpha env a1 a2
  | _ -> false

let int = IntTerm.SInt
let x i = Ident.Tvar (sprintf "x%d" i)
let v i = Term.mk_var (x i)
let xs = List.init 6 ~f:x

let gen rng =
  let r k = Random.State.int rng k in
  let rec phi d =
    if d <= 0 then ExtTerm.geq_of (v (r 6)) (v (r 6))
    else
      match r 6 with
      | 0 -> BoolTerm.and_of [ phi (d - 1); phi (d - 1) ]
      | 1 -> BoolTerm.or_of [ phi (d - 1); phi (d - 1) ]
      | 2 -> BoolTerm.forall [ (x (r 6), int) ] (phi (d - 1))
      | 3 -> BoolTerm.exists [ (x (r 6), int) ] (phi (d - 1))
      | _ ->
          let b = r 6 in
          (* the definition mentions the bound name on about half the lets *)
          let def =
            if r 2 = 0 then
              Term.mk_apps (IntTerm.mk_add ()) [ v b; v (r 6) ]
            else v (r 6)
          in
          Term.mk_let (x b) int def (phi (d - 1))
  in
  let sub =
    List.init (1 + r 2) ~f:(fun _ ->
        ( x (r 6),
          if r 2 = 0 then v (r 6)
          else Term.mk_apps (IntTerm.mk_add ()) [ v (r 6); v (r 6) ] ))
    |> Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
  in
  (phi (2 + r 5), sub)

(* the mutant: the shape before the repair, which removed the bound name from
   the union of the definition's and the body's variables *)
let rec fvs_mutant = function
  | Var (y, _) -> Set.Poly.singleton y
  | Con _ -> Set.Poly.empty
  | App (a, b, _) -> Set.union (fvs_mutant a) (fvs_mutant b)
  | Bin (_, y, _, b, _) -> Set.remove (fvs_mutant b) y
  | Let (y, _, a, b, _) -> Set.remove (Set.union (fvs_mutant a) (fvs_mutant b)) y
  | TyApp (a, _, _) | TyLam (_, a, _) -> fvs_mutant a

let () =
  let rng = Random.State.make [| 29 |] in
  let mutant_caught = ref 0 in
  let n = 20000 in
  for i = 1 to n do
    let phi, sub = gen rng in
    let fvs = Term.fvs_of phi in
    let shared = Term.fvs_of_shared () phi in
    check (sprintf "case %d: fvs_of_shared = fvs_of" i) (Set.equal fvs shared);
    List.iter xs ~f:(fun y ->
        check
          (sprintf "case %d: fvs_of agrees with occurs_free on %s" i
             (Ident.name_of_tvar y))
          (Bool.equal (Set.mem fvs y) (Term.occurs_free y phi));
        check
          (sprintf "case %d: mem_fv agrees with fvs_of on %s" i
             (Ident.name_of_tvar y))
          (Bool.equal (Set.mem fvs y)
             (MuStrat.Solver.TermAlternatives.mem_fv y phi)));
    if not (Set.equal fvs (fvs_mutant phi)) then incr mutant_caught;
    check
      (sprintf "case %d: subst_sharing alpha-equivalent to subst" i)
      (alpha [] (Term.subst sub phi) (Term.subst_sharing sub phi));
    (* the old representation *)
    let old =
      ExtTerm.to_old_fml Map.Poly.empty
        (Map.Poly.of_alist_exn (List.map xs ~f:(fun y -> (y, int))))
        phi
    in
    let tvs = LogicOld.Formula.tvs_of old in
    let env = Set.Poly.map ~f:fst (LogicOld.Formula.term_sort_env_of old) in
    let env_t =
      Set.Poly.map ~f:fst
        (LogicOld.Term.term_sort_env_of (LogicOld.T_bool.of_formula old))
    in
    check (sprintf "case %d: old term_sort_env_of agrees with tvs_of" i)
      (Set.equal tvs env);
    check (sprintf "case %d: old Term.term_sort_env_of agrees with tvs_of" i)
      (Set.equal tvs env_t);
    check (sprintf "case %d: old tvs_of agrees with fvs_of" i)
      (Set.equal tvs fvs)
  done;
  (* one hand-made case, the shape that motivated the repair *)
  let phi =
    Term.mk_let (x 1) int
      (Term.mk_apps (IntTerm.mk_add ()) [ v 1; IntTerm.mk_int Z.one ])
      (ExtTerm.geq_of (v 1) (v 2))
  in
  let sub = Map.Poly.singleton (x 1) (v 3) in
  check "let x1 = x1 + 1 in x1 >= x2: x1 free" (Set.mem (Term.fvs_of phi) (x 1));
  check "let x1 = x1 + 1 in ..: subst_sharing replaces the definition's x1"
    (alpha [] (Term.subst sub phi) (Term.subst_sharing sub phi)
    && not (Term.occurs_free (x 1) (Term.subst_sharing sub phi)));
  check "the mutant is told apart" (!mutant_caught > 0);
  printf "%d of %d formulas have a let whose definition mentions its own name freely (the mutant differs)\n"
    !mutant_caught n;
  printf "let_definition_scope: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
