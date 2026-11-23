open Core
open Ast
open Ast.LogicOld
module R = PCSatCommon.RecFunReconstruct

let ok = ref 0
let bad = ref 0

let check name value =
  if value then incr ok
  else (
    incr bad;
    eprintf "FAIL: %s\n%!" name)

let () =
  let g = Ident.Tvar "freshness_g" in
  let f = Ident.Tvar "freshness_r" in
  let n = Ident.Tvar "freshness_n" in
  let formal = [ (n, T_int.SInt) ] in
  let number n = T_int.mk_int (Z.of_int n) in
  let arg = Term.mk_var n T_int.SInt in
  let body fn factor =
    T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.leq arg (number 0)))
      (number 1)
      (T_int.mk_mul (number factor)
         (Term.mk_fvar_app fn [ T_int.SInt ] T_int.SInt
            [ T_int.mk_sub arg (number 1) ]))
  in
  let entry fn factor =
    (formal, T_int.SInt, body fn factor, true, Formula.mk_true ())
  in
  let r factor : R.reconstructed =
    {
      pvar = Ident.Pvar "freshness_relation";
      fname = f;
      formals = formal;
      sret = T_int.SInt;
      body = body f factor;
      branches = [];
      exhaustive = true;
    }
  in
  let env = Map.Poly.singleton g (entry g 1) in
  let total () = R.total_functions env in
  check "candidate is actually proved total" (Set.mem (total ()) g);
  check "equal definitions can be reused"
    (Option.equal Ident.tvar_equal
       (R.equal_existing ~fenv:env ~total (r 1))
       (Some g));
  check "different definitions are refused without a name collision"
    (Option.is_none (R.equal_existing ~fenv:env ~total (r 2)));
  let placeholder = Ident.Tvar "#recon_equal(freshness_g,freshness_r)" in
  let collision =
    Map.Poly.set env ~key:placeholder
      ~data:(formal, T_int.SInt, number 0, false, Formula.mk_true ())
  in
  let total () = R.total_functions collision in
  check "collision fixture is a total defining context"
    (Z3Smt.Z3interface.has_total_defining_context ~id:None collision);
  check "a user placeholder definition cannot prove unequal functions equal"
    (Option.is_none (R.equal_existing ~fenv:collision ~total (r 2)));
  let crowded =
    List.fold [ "!1"; "!2" ] ~init:collision ~f:(fun env suffix ->
        Map.Poly.set env
          ~key:(Ident.Tvar (Ident.name_of_tvar placeholder ^ suffix))
          ~data:(formal, T_int.SInt, number 0, false, Formula.mk_true ()))
  in
  check "several occupied placeholder names still refuse unequal definitions"
    (Option.is_none (R.equal_existing ~fenv:crowded ~total (r 2)));
  check "occupied names do not disable reuse of genuinely equal functions"
    (Option.equal Ident.tvar_equal
       (R.equal_existing ~fenv:crowded ~total (r 1))
       (Some g));
  let both = Map.Poly.set collision ~key:f ~data:(entry f 2) in
  let call fn = Term.mk_fvar_app fn [ T_int.SInt ] T_int.SInt [ number 1 ] in
  check "the two functions differ at argument one"
    (R.z3_valid ~fenv:both (Formula.mk_neg (Formula.eq (call g) (call f))));
  printf "recon_equality_freshness: %d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 then exit 1
