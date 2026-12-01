(* Does PCSP.Problem.instantiate_quantified_premises select and deduplicate
 * instance terms without applying polymorphic comparison to substitution
 * maps?  An ordinary two-candidate instance makes the old implementation
 * compare two Map.Poly values.  These are public typed-API inputs; no solver
 * runs.
 *
 * Build and run with
 *   dune build test/quantified_premise_inst.exe &&
 *   ./_build/default/test/quantified_premise_inst.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let apply sort args =
  let p = Ident.Pvar "QuantifiedPremiseInst" in
  let z = Ident.Tvar "quantified_premise_z" in
  let body =
    Formula.mk_atom
      (T_int.mk_geq (Term.mk_var z sort) (T_int.zero ()))
  in
  let premise = Formula.mk_exists [ (z, sort) ] body in
  let app =
    Formula.mk_atom (Atom.mk_pvar_app p (List.map args ~f:Term.sort_of) args)
  in
  let phi = Formula.or_of [ premise; app ] in
  let psort = Sort.mk_fun (List.map args ~f:Term.sort_of @ [ T_bool.SBool ]) in
  let params =
    PCSP.Params.make
      (Map.Poly.singleton (Ident.pvar_to_tvar p)
         (Logic.ExtTerm.of_old_sort psort))
  in
  let senv =
    List.fold args ~init:Map.Poly.empty ~f:(fun senv -> function
      | Term.Var (x, s, _) -> Map.Poly.set senv ~key:x ~data:s
      | _ -> failwith "quantified_premise_inst expects variable candidates")
  in
  let problem =
    PCSP.Problem.of_old_formulas ~params
      (Set.Poly.singleton (senv, phi))
  in
  match
    Set.to_list
      (PCSP.Problem.old_formulas_of
         (PCSP.Problem.instantiate_quantified_premises problem))
  with
  | [ result ] -> Formula.disjuncts_list_of result
  | _ -> []

let var name sort = Term.mk_var (Ident.Tvar name) sort

let () =
  let ints = apply T_int.SInt [ var "ix" T_int.SInt; var "iy" T_int.SInt ] in
  check "two ordinary candidates produce two instances" (List.length ints = 4);
  let px = var "same" T_int.SInt in
  let duplicate = apply T_int.SInt [ px; px ] in
  check "extensionally equal candidate terms are instantiated once"
    (List.length duplicate = 3);
  printf "quantified_premise_inst: %d ok, %d violations\n" !ok !bad;
  if !bad <> 0 then exit 1
