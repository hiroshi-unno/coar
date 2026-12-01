open Core
open Ast
open Ast.LogicOld

module R = Mu2CHC.RecLimitProver.Make (struct
  let config = Common.Util.config_default Mu2CHC.Config.of_yojson "{}"
end)

let passed = ref 0
let failed = ref 0

let check name condition =
  if condition then incr passed
  else (
    incr failed;
    eprintf "FAIL %s\n" name)

let p = Ident.Pvar "P"

let app x =
  Formula.mk_atom
    (Atom.mk_pvar_app p [ T_int.SInt ] [ Term.mk_var x T_int.SInt ])

let transform original =
  let pred =
    MuCLP.Pred.make Predicate.Mu p [ (original, T_int.SInt) ] (app original)
  in
  R.For_test.elim_mu_with_rec (MuCLP.Problem.make [ pred ] (app original)) 1 0

let counter_vars formula =
  let pos, neg = Formula.pvar_apps_of formula in
  check "transformed application stays positive" (List.is_empty neg);
  List.filter_map pos ~f:(function
    | Atom.App (Predicate.Var (p', _), counter_arg :: _, _) when Stdlib.(p = p')
      ->
        Some (Term.tvs_of counter_arg)
    | _ -> None)

let check_case label original =
  let output = transform original in
  match output.preds with
  | [ pred ] -> (
      match pred.args with
      | (counter, T_int.SInt) :: [ (original', T_int.SInt) ] ->
          check
            (label ^ ": original argument is retained")
            Stdlib.(original = original');
          check
            (label ^ ": counter argument is fresh")
            (not Stdlib.(counter = original));
          check
            (label ^ ": transformed arguments are unique")
            (Set.length (Set.Poly.of_list (List.map pred.args ~f:fst))
            = List.length pred.args);
          let counter_uses = counter_vars pred.body in
          check
            (label ^ ": recursive call exists")
            (not (List.is_empty counter_uses));
          check
            (label ^ ": recursive counter uses the prepended argument")
            (List.for_all counter_uses ~f:(fun vars -> Set.mem vars counter));
          let query_uses = counter_vars output.query in
          check
            (label ^ ": rewritten query uses the allocated counter")
            ((not (List.is_empty query_uses))
            && List.for_all query_uses ~f:(fun vars ->
                Set.mem vars counter && not (Set.mem vars original)))
      | _ -> check (label ^ ": transformed predicate shape") false)
  | _ -> check (label ^ ": one transformed predicate") false

let () =
  check_case "generated-name collision" (Ident.Tvar "#rec_P");
  check_case "ordinary control" (Ident.Tvar "x");
  printf "mu2chc_rec_counter_fresh: %d ok, %d failed\n" !passed !failed;
  if !failed <> 0 then exit 1
