(* Concretizing a generic refinement must preserve its value and predicate ranks. *)
open Core
open Ast
open Ast.LogicOld

let config =
  match Yojson.Safe.from_file "config/solver/rcaml.json" with
  | `List [ _; json ] ->
      (Result.ok_or_failwith (RCaml.Config.of_yojson json)).cgen_config
  | _ -> failwith "RCaml config"

let passed = ref 0
let failed = ref 0

let check name result =
  if result then incr passed
  else (
    incr failed;
    printf "FAIL %s\n" name)

let same_shape t s =
  match (t, s) with
  | Rtype.RArrow _, Sort.SArrow _
  | Rtype.RTuple _, T_tuple.STuple _
  | Rtype.RRef _, T_ref.SRef _ ->
      true
  | Rtype.RGeneral (_, actual, _), (T_int.SInt | T_real.SReal | T_bool.SBool) ->
      Poly.(actual = s)
  | _ -> false

let () =
  let fn = Sort.mk_arrow T_int.SInt T_real.SReal in
  let sorts =
    [
      fn;
      T_tuple.STuple [ T_int.SInt; T_real.SReal ];
      T_ref.SRef T_int.SInt;
      T_int.SInt;
      T_real.SReal;
      T_bool.SBool;
    ]
  in
  List.iter sorts ~f:(fun target ->
      List.iter [ false; true ] ~f:(fun with_sub ->
          let a = Ident.mk_fresh_svar () in
          let source_sort = Sort.SVar a in
          let v = Ident.mk_fresh_tvar () and p = Ident.mk_fresh_pvar () in
          let pred =
            ( v,
              Formula.mk_atom
                (Atom.mk_pvar_app p [ source_sort ]
                   [ Term.mk_var v source_sort ]) )
          in
          let sub =
            if with_sub then Map.Poly.singleton a target else Map.Poly.empty
          in
          let ty, cs, kinds =
            Rtype.instantiate_val
              ~print:(fun _ -> ())
              ~config [] Map.Poly.empty (sub, Map.Poly.empty)
              (Rtype.mk_rbase source_sort pred, target)
          in
          let label =
            Term.str_of_sort target
            ^ if with_sub then " substituted" else " late"
          in
          if
            List.mem
              [ T_int.SInt; T_real.SReal; T_bool.SBool ]
              target ~equal:Poly.equal
          then check (label ^ " scalar shape") (same_shape ty target);
          (match target with
          | Sort.SArrow _ ->
              check (label ^ " arrow shape") (same_shape ty target);
              let _, ret_pred = Rtype.pred_of_val (Rtype.ret_of_val ty) in
              check
                (label ^ " structural return adds no refinement")
                (Formula.is_true ret_pred)
          | _ -> ());
          check (label ^ " value sort") Poly.(Rtype.sort_of_val ty = target);
          check
            (label ^ " predicate rank")
            (Set.mem (Rtype.pred_sort_env_of_val ty) (p, [ target ]));
          check
            (label ^ " no invented constraints or kinds")
            (Set.is_empty cs && Map.is_empty kinds)));
  let a = Ident.mk_fresh_svar () in
  let source_sort = Sort.SVar a in
  let v = Ident.mk_fresh_tvar () and p = Ident.mk_fresh_pvar () in
  let q = Ident.mk_fresh_pvar () and r = Ident.mk_fresh_tvar () in
  let refined =
    match Rtype.simple_val_of_sort ~config fn with
    | Rtype.RArrow (x, arg, c, outer) ->
        Rtype.mk_rarrow x arg
          {
            c with
            val_type =
              Rtype.mk_rbase T_real.SReal
                ( r,
                  Formula.mk_atom
                    (Atom.mk_pvar_app q [ T_real.SReal ]
                       [ Term.mk_var r T_real.SReal ]) );
          }
          outer
    | _ -> failwith "arrow fixture"
  in
  let source =
    Rtype.mk_rbase source_sort
      ( v,
        Formula.mk_atom
          (Atom.mk_pvar_app p [ source_sort ] [ Term.mk_var v source_sort ]) )
  in
  let original_kinds =
    Map.Poly.singleton (Ident.pvar_to_tvar q) (Kind.Adm Kind.Adm_expectation)
  in
  List.iter [ true; false ] ~f:(fun with_sub ->
      let sub = if with_sub then Map.Poly.singleton a fn else Map.Poly.empty in
      let ty, cs, kinds =
        Rtype.instantiate_val
          ~print:(fun _ -> ())
          ~config [] original_kinds
          (sub, Map.Poly.singleton a refined)
          (source, fn)
      in
      let label =
        if with_sub then "substituted template" else "late template"
      in
      check (label ^ " retains arrow structure") (same_shape ty fn);
      check
        (label ^ " retains the concrete value rank")
        Poly.(Rtype.sort_of_val ty = fn);
      check
        (label ^ " retains the inner return predicate")
        (Set.mem (Rtype.pred_sort_env_of_val ty) (q, [ T_real.SReal ]));
      check
        (label ^ " conjoins the instantiated outer predicate")
        (Set.mem (Rtype.pred_sort_env_of_val ty) (p, [ fn ]));
      check
        (label ^ " retains the caller's kinds")
        (Map.equal Poly.equal kinds original_kinds);
      check (label ^ " adds no extra constraints") (Set.is_empty cs));
  let refused =
    try
      ignore
        (Rtype.instantiate_val
           ~print:(fun _ -> ())
           ~config [] Map.Poly.empty
           (Map.Poly.empty, Map.Poly.empty)
           (Rtype.simple_val_of_sort ~config T_int.SInt, T_real.SReal));
      false
    with Failure message ->
      String.is_prefix message ~prefix:"[instantiate_val]"
  in
  check "an unrelated concrete Int/Real mismatch is still refused" refused;
  let b = Ident.mk_fresh_svar () in
  let ty, _, _ =
    Rtype.instantiate_val
      ~print:(fun _ -> ())
      ~config [] Map.Poly.empty
      (Map.Poly.singleton a (Sort.SVar b), Map.Poly.empty)
      (source, Sort.SVar b)
  in
  check "generic-to-generic use retains its requested rank"
    Poly.(Rtype.sort_of_val ty = Sort.SVar b);
  printf "rcaml_instantiation_rank: %d ok, %d violations\n" !passed !failed;
  if !failed > 0 then exit 1
