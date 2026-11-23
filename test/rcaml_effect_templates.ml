(* Constraint-free variables in lifted templates must not survive effect solving. *)
open Core
open Ast
open Ast.LogicOld

module Solver = RCaml.MBcsol.Make (struct
  let config : RCaml.MBcsol.Config.t =
    Common.Util.config_default RCaml.MBcsol.Config.of_yojson "{}"
end)

let passed = ref 0
let failed = ref 0
let check name result =
  if result then incr passed
  else (incr failed; printf "FAIL %s\n" name)

let comp s = Sort.{ op_sig = empty_closed_opsig; val_type = s; cont_eff = Pure }
let empty = Set.Poly.empty
let () =
  let e = Ident.mk_fresh_evar () and r = Ident.mk_fresh_rvar () in
  let nested =
    Sort.SArrow
      (T_int.SInt,
       Sort.{ op_sig = OpSig (Common.Util.ALMap.empty, Some r);
              val_type = T_real.SReal; cont_eff = EVar e })
  in
  let template = comp (Sort.mk_arrow nested T_real.SReal) in
  let omitted = Solver.solve empty empty in
  check "unmentioned effect not in legacy constraint universe"
    (not (Map.mem omitted.etheta e));
  let solve effects rows = Solver.solve ~templates:[template] effects rows in
  let sol = solve empty empty in
  check "unused nested effect defaults to pure"
    Poly.(Map.find_exn sol.etheta e = Sort.Pure);
  check "unused nested row defaults to closed"
    Poly.(Map.find_exn sol.otheta r = Sort.empty_closed_opsig);
  let result = Term.subst_triple (sol.otheta, sol.stheta, sol.etheta) template in
  check "stored template contains no unresolved effect"
    (Set.is_empty (Term.evs_of_triple result));
  check "stored template contains no unresolved row"
    (Set.is_empty (Term.rvs_of_triple result));
  check "value ranks preserved"
    Poly.(result.val_type = Sort.mk_arrow (Sort.mk_arrow T_int.SInt T_real.SReal) T_real.SReal);
  let cont_bound = Sort.Eff (comp T_int.SInt, comp T_real.SReal) in
  let constrained = solve (Set.Poly.singleton ([cont_bound], Sort.EVar e)) empty in
  check "known nonpure effect beats default"
    Poly.(Map.find_exn constrained.etheta e = cont_bound);
  let row = Sort.OpSig (Common.Util.ALMap.singleton "Tick" T_int.SInt, None) in
  let constrained = solve empty
    (Set.Poly.singleton (row, Sort.OpSig (Common.Util.ALMap.empty, Some r))) in
  (* Operation signatures use width subtyping: extra keys on the left are
     allowed, while keys required on the right must also be present. *)
  check "row weakening permits omitting a left-only operation"
    Poly.(Map.find_exn constrained.otheta r = Sort.empty_closed_opsig);
  let required = solve empty
    (Set.Poly.singleton (Sort.OpSig (Common.Util.ALMap.empty, Some r), row)) in
  check "required operation survives row closure"
    Poly.(Map.find_exn required.otheta r = row);
  let e2 = Ident.mk_fresh_evar () in
  let aliased = solve
    (Set.Poly.of_list [([cont_bound], Sort.EVar e2); ([Sort.EVar e2], Sort.EVar e)]) empty in
  check "effect aliases remain consistent"
    Poly.(Map.find_exn aliased.etheta e = Map.find_exn aliased.etheta e2);
  check "effect aliases retain nonpure effect"
    Poly.(Map.find_exn aliased.etheta e = cont_bound);
  let closed = comp (Sort.mk_arrow T_int.SInt T_real.SReal) in
  let sol = Solver.solve ~templates:[closed] empty empty in
  check "closed templates add no effect entries" (Map.is_empty sol.etheta);
  check "closed templates add no row entries" (Map.is_empty sol.otheta);
  let nested_effect = Sort.Eff (template, comp T_real.SReal) in
  let sol = Solver.solve ~templates:[{ closed with cont_eff = nested_effect }] empty empty in
  let resolved = Term.subst_cont (sol.otheta, sol.stheta, sol.etheta) nested_effect in
  check "unknowns inside effect answer types resolved"
    (Set.is_empty (Term.evs_of_cont resolved) && Set.is_empty (Term.rvs_of_cont resolved));
  check "explicit effect constructor retained" (match resolved with Sort.Eff _ -> true | _ -> false);
  printf "rcaml_effect_templates: %d ok, %d violations\n" !passed !failed;
  if !failed > 0 then exit 1
