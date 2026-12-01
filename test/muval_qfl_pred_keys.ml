open Core
open Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check label b =
  if b then incr passed
  else (
    incr failed;
    eprintf "FAIL %s\n%!" label)

let () =
  let cfg =
    match
      CoAR.Solver.Config.load_config
        "./config/solver/muval_qfl_native_deg1.json"
    with
    | Ok (CoAR.Solver.Config.MuVal cfg) -> cfg
    | Ok _ -> failwith "the QFL test configuration is not MuVal"
    | Error error -> Error.raise error
  in
  let module Q = MuVal.QflSolver.Make (struct
    let config = cfg
  end) in
  let a = Ast.Ident.Svar "a" in
  let poly = Sort.SPoly (Set.Poly.singleton a, T_int.SInt) in
  let poly' = Sort.SPoly (Set.add Set.Poly.empty a, T_int.SInt) in
  let pred name arg sort =
    QFL.Pred.make Predicate.Mu (Ast.Ident.Tvar name) [ (Ast.Ident.Tvar arg, sort) ]
      (T_real.rzero ())
  in
  let p = pred "P" "x" poly in
  let q = pred "Q" "y" poly' in
  let preds = [ p; q ] in
  let names = Q.pred_name_set preds in
  check "independent SPoly predicates have two name keys" (Set.length names = 2);
  check "name selection preserves source order"
    (match Q.preds_named preds names with
    | [ selected_p; selected_q ] ->
        Ast.Ident.tvar_equal selected_p.name p.name
        && Ast.Ident.tvar_equal selected_q.name q.name
    | _ -> false);
  let only_q = Set.Poly.singleton q.name in
  check "name selection excludes the other predicate"
    (match Q.preds_named preds only_q with
    | [ selected ] -> Ast.Ident.tvar_equal selected.name q.name
    | _ -> false);
  let indexed = Q.pred_eps_map ~taken:(fun _ -> false) preds in
  check "epsilon indexing uses two name keys" (Map.Poly.length indexed = 2);
  check "epsilon lookup returns the named predicate"
    (match Map.Poly.find indexed q.name with
    | Some (selected, _) -> Ast.Ident.tvar_equal selected.name q.name
    | None -> false);
  printf "MuVal QFL predicate keys: %d passed, %d failed\n%!" !passed !failed;
  if !failed <> 0 then exit 1
