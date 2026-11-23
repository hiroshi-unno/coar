(* [ClauseGraph.resolve_find_map ~order:Generation], the refutation's lazy walk
 * (built one resolvent at a time, stopping at the first the reader answers),
 * against the eager walk ([Whole_set]: [Set.find_map] over the set
 * [ClauseGraph.resolve_one_step_all] builds).
 *
 * The two need not answer with the same resolvent: [Set.find_map] reads a
 * set's tree in pre-order, so the eager walk's first answer depends on the
 * shape of the whole set, which no walk that builds fewer resolvents can know.
 * What is checked, per case:
 *   - both answer, or neither does;
 *   - every resolvent the lazy walk reads is a member of the eager set (so its
 *     answer is the reader's answer on one of the same resolvents);
 *   - a reader that never answers makes the lazy walk read every member of the
 *     eager set (no resolvent is lost; a repeated one may be read twice);
 *   - [Whole_set] answers exactly as [Set.find_map] over the eager set.
 *
 * Random clause sets over two integer predicates of arity one and two (heads of
 * zero or one atom, one to four body atoms, a linear pure part), random units
 * (positive or negative, with a parameter or ground), and a reader that
 * answers on a pseudo-random subset of the resolvents (a hash of the
 * resolvent's printed form, so a resolvent gets the same answer in every walk).
 * The terms bind nothing, so no construction draws a fresh name and printed
 * forms are comparable across constructions.
 *
 * Build and run with
 *   dune build test/resolve_find_map_order.exe && ./_build/default/test/resolve_find_map_order.exe *)

open Core
open Ast
module L = LogicOld

let ok = ref 0
let bad = ref 0
let int_s = L.T_int.SInt
let p1 = Ident.Pvar "P"
let p2 = Ident.Pvar "Q"
let var n = L.Term.mk_var (Ident.Tvar n) int_s
let num i = L.T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z" |]

let rand_term () =
  match Random.int 4 with
  | 0 -> num (Random.int 3)
  | 1 -> L.T_int.mk_add (var vars.(Random.int 3)) (num (1 + Random.int 2))
  | _ -> var vars.(Random.int 3)

let rand_atom () =
  if Random.bool () then L.Atom.mk_pvar_app p1 [ int_s ] [ rand_term () ]
  else L.Atom.mk_pvar_app p2 [ int_s; int_s ] [ rand_term (); rand_term () ]

let rand_phi () =
  match Random.int 3 with
  | 0 -> L.Formula.mk_false ()
  | 1 -> L.Formula.geq (var vars.(Random.int 3)) (num (Random.int 3))
  | _ ->
      L.Formula.or_of
        [
          L.Formula.leq (var vars.(Random.int 3)) (num (Random.int 3));
          L.Formula.eq (var vars.(Random.int 3)) (rand_term ());
        ]

let exi_senv =
  Map.Poly.of_alist_exn
    [
      ( Ident.pvar_to_tvar p1,
        Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.BoolTerm.SBool ] );
      ( Ident.pvar_to_tvar p2,
        Logic.Sort.mk_fun
          [ Logic.IntTerm.SInt; Logic.IntTerm.SInt; Logic.BoolTerm.SBool ] );
    ]

let uni_senv =
  Map.Poly.of_alist_exn
    (List.map (Array.to_list vars) ~f:(fun v ->
         (Ident.Tvar v, Logic.IntTerm.SInt)))

let rand_clause i =
  let heads = List.init (Random.int 2) ~f:(fun _ -> rand_atom ()) in
  let body = List.init (1 + Random.int 4) ~f:(fun _ -> rand_atom ()) in
  ( Clause.canon
      ( uni_senv,
        Set.Poly.of_list (List.map heads ~f:Logic.ExtTerm.of_old_atom),
        Set.Poly.of_list (List.map body ~f:Logic.ExtTerm.of_old_atom),
        Logic.ExtTerm.of_old_formula (rand_phi ()) ),
    Set.Poly.singleton i )

let rand_unit () =
  let pv = Ident.Tvar "a" in
  let arg () = if Random.bool () then L.Term.mk_var pv int_s else num (Random.int 3) in
  let atm =
    if Random.bool () then L.Atom.mk_pvar_app p1 [ int_s ] [ arg () ]
    else L.Atom.mk_pvar_app p2 [ int_s; int_s ] [ arg (); arg () ]
  in
  ( (Map.Poly.singleton pv Logic.IntTerm.SInt, Logic.ExtTerm.of_old_atom atm),
    Set.Poly.singleton (-1) )

let key_of (((cl, _), _, _) : _ * _ * _) = Clause.str_of exi_senv cl

let () =
  Random.init 20261029;
  let print _ = () in
  for case = 1 to 3000 do
    let cs = Set.Poly.of_list (List.init (1 + Random.int 8) ~f:rand_clause) in
    let u = Set.Poly.singleton (rand_unit ()) in
    let positive, negative =
      if Random.bool () then (u, Set.Poly.empty) else (Set.Poly.empty, u)
    in
    let salt = Random.int 7 in
    let reader seen r =
      let k = key_of r in
      seen := k :: !seen;
      if (String.hash k + salt) % 5 = 0 then Some k else None
    in
    let eager_set =
      ClauseGraph.resolve_one_step_all ~print positive negative exi_senv cs
    in
    let members = String.Set.of_list (List.map ~f:key_of (Set.to_list eager_set)) in
    let a_eager = Set.find_map eager_set ~f:(reader (ref [])) in
    let a_whole =
      ClauseGraph.resolve_find_map ~order:ClauseGraph.Whole_set ~print positive
        negative exi_senv cs ~f:(reader (ref []))
    in
    let seen = ref [] in
    let a_gen =
      ClauseGraph.resolve_find_map ~order:ClauseGraph.Generation ~print positive
        negative exi_senv cs ~f:(reader seen)
    in
    let all = ref [] in
    ignore
      (ClauseGraph.resolve_find_map ~order:ClauseGraph.Generation ~print positive
         negative exi_senv cs ~f:(fun r ->
           all := key_of r :: !all;
           None));
    let same =
      Option.equal String.equal a_eager a_whole
      && Bool.equal (Option.is_some a_eager) (Option.is_some a_gen)
      && List.for_all !seen ~f:(Set.mem members)
      && String.Set.equal members (String.Set.of_list !all)
    in
    if same then incr ok
    else (
      incr bad;
      printf "FAIL case %d\n" case)
  done;
  printf "resolve_find_map_order: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
