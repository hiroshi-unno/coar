(* Do old-AST sort matching, predicate substitution and binder deduplication
   compare complete sorts without following SPoly's Set.Poly comparator? *)
open Core
open Ast
open Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check name condition =
  if condition then incr passed
  else (
    incr failed;
    printf "FAILED: %s\n%!" name)

let () =
  let a = Ident.Svar "sort_boundary_a" in
  let vars1 = Set.Poly.singleton a in
  let vars2 = Set.add Set.Poly.empty a in
  let poly1 = Sort.SPoly (vars1, Sort.SVar a) in
  let poly2 = Sort.SPoly (vars2, Sort.SVar a) in
  let omap, smap, emap = Term.pat_match_sort poly1 poly2 in
  check "pattern matching accepts independently built equal SPoly sorts"
    (Map.Poly.is_empty omap && Map.Poly.is_empty smap && Map.Poly.is_empty emap);

  let x = Ident.Tvar "sort_boundary_x" in
  let short =
    Formula.subst_sorts_bounds Map.Poly.empty [ (x, poly1); (x, poly2) ]
  in
  check "short binder deduplication keeps one equal SPoly binding"
    (match short with
    | [ (x', s) ] -> Ident.tvar_equal x x' && Term.equal_sort s poly2
    | _ -> false);

  let prefix =
    List.init 15 ~f:(fun i ->
        (Ident.Tvar ("sort_boundary_" ^ Int.to_string i), T_int.SInt))
  in
  let long =
    Formula.subst_sorts_bounds Map.Poly.empty
      ((x, poly1) :: prefix @ [ (x, poly2) ])
  in
  check "large binder deduplication keeps one equal SPoly binding"
    (List.length long = 16
    && match List.last_exn long with
       | x', s -> Ident.tvar_equal x x' && Term.equal_sort s poly2);

  let p = Ident.Pvar "SortBoundaryP" in
  let formal = Ident.Tvar "sort_boundary_formal" in
  let atom = Atom.mk_pvar_app p [ poly1 ] [ Term.mk_var x poly1 ] in
  let psub =
    Map.Poly.singleton p ([ (formal, poly2) ], Formula.mk_true ())
  in
  check "predicate substitution matches independently built equal SPoly signatures"
    (Formula.is_true (Atom.subst_preds psub atom));

  check "a distinct sort remains distinct" (not (Term.equal_sort poly1 T_int.SInt));
  printf "sort_equality_boundaries: %d passed, %d failed\n%!" !passed !failed;
  if !failed <> 0 then exit 1
