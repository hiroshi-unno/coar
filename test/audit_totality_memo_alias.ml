(* Regression: display-identical definitions need distinct certificates. *)
open Core
open Ast
open Ast.LogicOld
module ZS = Z3Smt.Z3interface

let () =
  let name = Ident.Tvar "memo_alias_f" in
  let call = Term.mk_fvar_app name [] T_bool.SBool [] in
  let bad_body =
    T_bool.of_formula (Formula.negate (Formula.of_bool_term call))
  in
  let printed = Term.str_of bad_body in
  let good_body = Term.mk_var (Ident.Tvar printed) T_bool.SBool in
  let entry body = ([], T_bool.SBool, body, true, Formula.mk_true ()) in
  let good = Map.Poly.singleton name (entry good_body) in
  let bad = Map.Poly.singleton name (entry bad_body) in
  printf "good_body=%S\nbad_body=%S\nprinted_equal=%b\nstructural_equal=%b\n%!"
    (Term.str_of good_body) (Term.str_of bad_body)
    (String.equal (Term.str_of good_body) (Term.str_of bad_body))
    Poly.(good_body = bad_body);
  printf "good_uncached=%b\nbad_uncached=%b\n%!"
    (ZS.has_total_defining_context_uncached ~id:None good)
    (ZS.has_total_defining_context_uncached ~id:None bad);
  Atomic.set ZS.total_context_memo [];
  let good_cached = ZS.has_total_defining_context ~id:None good in
  let bad_cached_after_good = ZS.has_total_defining_context ~id:None bad in
  printf "good_cached=%b\nbad_cached_after_good=%b\nmemo_entries=%d\n%!"
    good_cached bad_cached_after_good
    (List.length (Atomic.get ZS.total_context_memo))

let () =
  let name = Ident.Tvar "memo_regression_f" in
  let call = Term.mk_fvar_app name [] T_bool.SBool [] in
  let bad_body =
    T_bool.of_formula (Formula.negate (Formula.of_bool_term call))
  in
  let good_body =
    Term.mk_var (Ident.Tvar (Term.str_of bad_body)) T_bool.SBool
  in
  let env body =
    Map.Poly.singleton name ([], T_bool.SBool, body, true, Formula.mk_true ())
  in
  let good = env good_body and bad = env bad_body in
  let checks = ref 0 in
  let check label b =
    incr checks;
    if not b then failwith label
  in
  check "same display"
    (String.equal (Term.str_of good_body) (Term.str_of bad_body));
  check "different syntax" (not (Poly.equal good_body bad_body));
  check "uncached total" (ZS.has_total_defining_context_uncached ~id:None good);
  check "uncached inconsistent"
    (not (ZS.has_total_defining_context_uncached ~id:None bad));
  Atomic.set ZS.total_context_memo [];
  check "good first" (ZS.has_total_defining_context ~id:None good);
  check "bad after good" (not (ZS.has_total_defining_context ~id:None bad));
  check "separate memo entries"
    (List.length (Atomic.get ZS.total_context_memo) = 2);
  check "rebuilt equal content"
    (ZS.has_total_defining_context ~id:None (env good_body));
  check "content hit doesn't grow memo"
    (List.length (Atomic.get ZS.total_context_memo) = 2);
  Atomic.set ZS.total_context_memo [];
  check "bad first" (not (ZS.has_total_defining_context ~id:None bad));
  check "good after bad" (ZS.has_total_defining_context ~id:None good);
  printf "totality memo: %d checks, 0 failed\n%!" !checks
