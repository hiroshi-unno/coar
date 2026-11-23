(* Does [ClauseOld.reduce_sort_map_shared] ([elim_cnf_shared_fvs]) give the
 * sort map [ClauseOld.reduce_sort_map] gives, on every clause?
 *
 * Checked on 200 random clause sets of 50 clauses each, one shared function
 * per set as the clausal form uses it.  Pure parts are disjunctions of
 * disjuncts drawn from a pool that is physically shared between clauses (so
 * the memo is hit) and rebuilt afresh (so it is missed), including disjuncts
 * that bind a variable (a quantifier, a [let]) and nested disjunctions under a
 * negation; the sort environment holds variables that occur and variables that
 * do not, and a variable bound in a disjunct that is free in another.  Also
 * the predicate variables of the atoms.  A mutant that leaves out the atoms'
 * variables must be told apart.
 *
 * The maps the shared function returns are kept once (a weak set by their
 * bindings, [ClauseOld.SortMapSet]): so each map must also be the plain map's
 * tree ([Stdlib.compare] reads the tree, as the clause sets do), half of the
 * clauses take a second sort environment that gives the same variables other
 * sorts (a map kept for one environment must never be returned for the
 * other), and equal maps must be shared physically on most of the clauses
 * whose variables repeat.  No solver runs.
 *
 *   dune build test/cnf_shared_fvs.exe && ./_build/default/test/cnf_shared_fvs.exe *)

open Core
open Ast
open Ast.LogicOld

let int_s = T_int.SInt
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z"; "u"; "w" |]
let pick a = a.(Random.int (Array.length a))

let senv =
  Map.Poly.of_alist_exn
    (List.map ("unused" :: Array.to_list vars) ~f:(fun n ->
         (Ident.Tvar n, Logic.ExtTerm.of_old_sort int_s)))

let atom () =
  let p = Ident.Pvar (if Random.bool () then "P" else "Q") in
  Atom.mk_pvar_app p [ int_s; int_s ]
    [ v (pick vars); T_int.mk_add (v (pick vars)) (num 1) ]

let fresh_disjunct i =
  let a = vars.(i mod 5) and b = vars.((i + 2) mod 5) in
  match i mod 5 with
  | 0 -> Formula.geq (v a) (num i)
  | 1 ->
      Formula.mk_neg
        (Formula.mk_or (Formula.leq (v a) (v b)) (Formula.eq (v b) (num i)))
  | 2 ->
      Formula.forall
        [ (Ident.Tvar a, int_s) ]
        (Formula.mk_or (Formula.geq (v a) (v b)) (Formula.leq (v a) (num i)))
  | 3 ->
      Formula.mk_let_formula (Ident.Tvar a) int_s
        (T_int.mk_add (v b) (num i))
        (Formula.geq (v a) (v vars.((i + 1) mod 5)))
  | _ ->
      Formula.and_of
        (List.init 20 ~f:(fun j ->
             Formula.leq (T_int.mk_add (v vars.(j mod 5)) (num j)) (num (i + j))))

let pool = Array.init 15 ~f:fresh_disjunct

let disjunct () =
  let i = Random.int 15 in
  if Random.bool () then pool.(i) else fresh_disjunct i

(* the same names with Boolean sorts *)
let senv_bool =
  Map.Poly.map senv ~f:(fun _ -> Logic.ExtTerm.of_old_sort T_bool.SBool)

let clause () =
  let ps = Set.Poly.of_list (List.init (Random.int 2) ~f:(fun _ -> atom ())) in
  let ns = Set.Poly.of_list (List.init (Random.int 3) ~f:(fun _ -> atom ())) in
  let phi =
    Formula.or_of (List.init (Random.int 5) ~f:(fun _ -> disjunct ()))
  in
  ((if Random.bool () then senv else senv_bool), ps, ns, phi)

(* without the atoms' variables *)
let mutant ((senv, _, _, phi) : ClauseOld.t) =
  let fvs = Set.inter (Map.key_set senv) (Formula.fvs_of phi) in
  Map.Poly.of_alist_exn
    (List.map (Set.to_list fvs) ~f:(fun x -> (x, Map.Poly.find_exn senv x)))

let () =
  Random.init 20261005;
  let total = ref 0
  and agree = ref 0
  and mutant_caught = ref false
  and nonempty = ref 0
  and repeated = ref 0
  and shared_maps = ref 0 in
  for _ = 1 to 200 do
    let shared = ClauseOld.reduce_sort_map_shared () in
    let seen = ref [] in
    for _ = 1 to 50 do
      incr total;
      let cl = clause () in
      let s1, ps1, ns1, phi1 = ClauseOld.reduce_sort_map cl in
      let s2, ps2, ns2, phi2 = shared cl in
      (* the map already returned for these bindings, if any *)
      (match List.Assoc.find !seen (Map.Poly.to_alist s1) ~equal:Stdlib.( = ) with
      | Some m ->
          incr repeated;
          if phys_equal m s2 then incr shared_maps
      | None -> seen := (Map.Poly.to_alist s1, s2) :: !seen);
      if
        Map.equal Stdlib.( = ) s1 s2
        && List.equal Stdlib.( = ) (Map.Poly.keys s1) (Map.Poly.keys s2)
        && Stdlib.compare s1 s2 = 0
        && phys_equal ps1 ps2 && phys_equal ns1 ns2 && phys_equal phi1 phi2
      then incr agree
      else printf "FAIL clause %d: the shared map differs from the plain one\n" !total;
      if not (Map.is_empty s1) then incr nonempty;
      if not (Map.equal Stdlib.( = ) s1 (mutant cl)) then mutant_caught := true
    done
  done;
  printf "agree: %d of %d\n" !agree !total;
  printf "non-empty maps: %d of %d\n" !nonempty !total;
  printf "atom-free mutant caught: %b\n" !mutant_caught;
  printf "maps shared: %d of %d clauses whose bindings repeat\n" !shared_maps !repeated;
  let ok =
    !agree = !total && !nonempty * 2 > !total && !mutant_caught
    && !repeated > 0 && !shared_maps * 2 > !repeated
  in
  printf "cnf_shared_fvs: %s\n" (if ok then "ok" else "FAILED");
  if not ok then exit 1
