(* Does [Logic.Term.subst_sharing_linear] return what [Logic.Term.subst]
   returns (and so what [Logic.Term.subst_sharing] means to), up to the names
   of bound variables, and return a subtree in which
   no substituted variable occurs physically?

   Random beta-normal formulas over integer variables x0..x5 with nested
   universal and existential binders and lets reusing those names (so that a
   binder shadows a key, and a binder is named like a variable of the
   substitution's range), substituted by random maps from some of x0..x5 to a
   variable or a sum of variables (the one-point rounds of quantifier
   elimination substitute such terms).  A mutant that never renames a binder
   is told apart (capture).  The reference is [subst], whose result
   [subst_sharing] is to agree with up to bound names.  A formula with binders nested 2000 deep is
   substituted both ways and timed; the times are information.

     dune build test/subst_sharing_linear.exe && ./_build/default/test/subst_sharing_linear.exe *)
open Core
open Ast
open Ast.Logic

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" name)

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

let rec pp = function
  | Var (x, _) -> Ident.name_of_tvar x
  | Con (s, _) -> (try Term.str_of_sym s with _ -> "c")
  | App (a, b, _) -> sprintf "(%s %s)" (pp a) (pp b)
  | Bin (k, x, _, b, _) ->
      sprintf "(%s %s. %s)" (match k with Forall -> "A" | Exists -> "E" | Lambda -> "L" | _ -> "?") (Ident.name_of_tvar x) (pp b)
  | Let (x, _, a, b, _) -> sprintf "(let %s = %s in %s)" (Ident.name_of_tvar x) (pp a) (pp b)
  | _ -> "?"

let int = IntTerm.SInt
let x i = Ident.Tvar (sprintf "x%d" i)
let v i = Term.mk_var (x i)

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
      | 4 -> Term.mk_let (x (r 6)) int (v (r 6)) (phi (d - 1))
      | _ -> phi 0
  in
  let sub =
    List.init (1 + r 2) ~f:(fun _ ->
        ( x (r 6),
          if r 2 = 0 then v (r 6) else Term.mk_apps (IntTerm.mk_add ()) [ v (r 6); v (r 6) ] ))
    |> Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
  in
  (phi (2 + r 5), sub)

(* the mutant: binders entered and never renamed *)
let rec no_rename env t =
  match t with
  | Var (y, _) -> Option.value ~default:t (Map.Poly.find env y)
  | Con _ -> t
  | App (a, b, i) -> App (no_rename env a, no_rename env b, i)
  | Bin (k, y, s, b, i) -> Bin (k, y, s, no_rename (Map.Poly.remove env y) b, i)
  | Let (y, s, a, b, i) ->
      Let (y, s, no_rename env a, no_rename (Map.Poly.remove env y) b, i)
  | TyApp (a, s, i) -> TyApp (no_rename env a, s, i)
  | TyLam (s, a, i) -> TyLam (s, no_rename env a, i)

let () =
  let rng = Random.State.make [| 9 |] in
  let mutant_caught = ref 0 in
  for i = 1 to 20000 do
    let phi, sub = gen rng in
    let reference = Term.subst sub phi in
    let fast = Term.subst_sharing_linear sub phi in
    check (sprintf "case %d: alpha-equivalent" i) (alpha [] reference fast);
    if !bad = 1 && not (alpha [] reference fast) then
      printf "  phi %s\n  sub %s\n  ref %s\n  new %s\n%!" (pp phi)
        (String.concat ~sep:", " (List.map (Map.Poly.to_alist sub) ~f:(fun (k, t) -> Ident.name_of_tvar k ^ ":=" ^ pp t)))
        (pp reference) (pp fast);
    if not (alpha [] reference (no_rename sub phi)) then incr mutant_caught;
    let absent =
      Map.Poly.filter_keys sub ~f:(fun k -> not (Term.occurs_free k phi))
    in
    if not (Map.Poly.is_empty absent) then
      check (sprintf "case %d: physically unchanged" i)
        (phys_equal phi (Term.subst_sharing_linear absent phi))
  done;
  check "the no-renaming mutant is told apart" (!mutant_caught > 0);
  printf "the no-renaming mutant captures on %d of 20000 cases\n" !mutant_caught;
  let deep =
    let rec go d =
      if d = 0 then ExtTerm.geq_of (v 0) (v 1)
      else BoolTerm.forall [ (Ident.Tvar (sprintf "b%d" d), int) ]
             (BoolTerm.or_of [ ExtTerm.geq_of (v 0) (Term.mk_var (Ident.Tvar (sprintf "b%d" d))); go (d - 1) ])
    in
    go 2000
  in
  let sub = Map.Poly.singleton (x 0) (v 2) in
  let t0 = Time_ns.now () in
  let a = Term.subst_sharing sub deep in
  let t1 = Time_ns.now () in
  let b = Term.subst_sharing_linear sub deep in
  let t2 = Time_ns.now () in
  check "deep: alpha-equivalent" (alpha [] a b);
  printf "deep (2000 binders): subst_sharing %.3f s, linear %.3f s\n"
    (Time_ns.Span.to_sec (Time_ns.diff t1 t0))
    (Time_ns.Span.to_sec (Time_ns.diff t2 t1));
  printf "subst_sharing_linear: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
