(* Check admissibility at an RCaml use without waiting for template search. *)
open Core
open Ast
open Ast.LogicOld

let rcaml_config =
  match Yojson.Safe.from_file "config/solver/rcaml.json" with
  | `List [ _; json ] -> Result.ok_or_failwith (RCaml.Config.of_yojson json)
  | _ -> failwith "expected RCaml configuration"

module Cgen = RCaml.Cgen.Make (struct
  let config = rcaml_config
end)

let config = rcaml_config.cgen_config
let passed = ref 0
let failed = ref 0

let check label b =
  if b then incr passed
  else (
    incr failed;
    printf "FAIL %s\n" label)

let pvs ty =
  let _, phi =
    Rtype.pred_of_val (Rtype.ret_of_val (Rtype.mono_type_of_val ty))
  in
  Set.Poly.map (Formula.pred_sort_env_of phi) ~f:fst

let generalize ty =
  Rtype.mk_type_poly ~config
    (Term.svs_of_sort (Rtype.sort_of_val ty))
    (Rtype.pure_comp_of_val ~config
       (Rtype.mk_pred_poly ~config
          (Common.Ext.Map.of_set_exn (Rtype.pred_sort_env_of_val ty))
          Set.Poly.empty
          (Rtype.pure_comp_of_val ~config ty)))

let instantiate mode ty sort kinds =
  let instantiated, _, kinds =
    Rtype.instantiate_val
      ~print:(fun _ -> ())
      ~config [] kinds
      (Map.Poly.empty, Map.Poly.empty)
      (ty, sort)
  in
  ( instantiated,
    Cgen.adm_kinds_at_instance mode ~xty0:ty ~xty:instantiated kinds )

let () =
  let mode = Cgen.HFL_Expectation Kind.Adm_expectation in
  let a = Ident.mk_fresh_svar () in
  let sort = Sort.SVar a in
  let p = Ident.mk_fresh_pvar () and v = Ident.mk_fresh_tvar () in
  let ty =
    Rtype.mk_rbase sort
      (v, Formula.mk_atom (Atom.mk_pvar_app p [ sort ] [ Term.mk_var v sort ]))
  in
  check "deferred recursive result has no early admissible kind"
    (Set.is_empty (Cgen.adm_pvars_of_rec_result mode ~is_rec:true ty));
  let source = generalize ty in
  let direct, kinds = instantiate mode source T_real.SReal Map.Poly.empty in
  check "direct answer instance is admissible"
    (Set.for_all (pvs direct) ~f:(fun p ->
         Poly.(
           Map.Poly.find kinds (Ident.pvar_to_tvar p) = Some (Kind.Adm Kind.Adm_expectation))));
  let alias, alias_kinds =
    instantiate mode source (Sort.SVar (Ident.mk_fresh_svar ())) Map.Poly.empty
  in
  check "deferred copy retains recursive result provenance"
    (Set.is_subset (pvs alias) ~of_:!Cgen.rec_result_pvars);
  check "deferred copy does not impose an early kind" (Map.is_empty alias_kinds);
  let indirect, alias_kinds =
    instantiate mode (generalize alias) T_real.SReal alias_kinds
  in
  check "Real instance through a deferred copy is admissible"
    (Set.for_all (pvs indirect) ~f:(fun p ->
         Poly.(
           Map.Poly.find alias_kinds (Ident.pvar_to_tvar p)
           = Some (Kind.Adm Kind.Adm_expectation))));
  let ordinary_p = Ident.mk_fresh_pvar () in
  let ordinary =
    Rtype.mk_rbase sort
      ( v,
        Formula.mk_atom
          (Atom.mk_pvar_app ordinary_p [ sort ] [ Term.mk_var v sort ]) )
  in
  let ordinary, ordinary_kinds =
    instantiate mode (generalize ordinary) T_real.SReal Map.Poly.empty
  in
  check "ordinary generic value receives no admissible kind"
    (Map.is_empty ordinary_kinds);
  check "ordinary generic value receives no recursive provenance"
    (Set.are_disjoint (pvs ordinary) !Cgen.rec_result_pvars);
  let ocaml_copy, ocaml_kinds =
    instantiate Cgen.OCaml source T_real.SReal Map.Poly.empty
  in
  check "OCaml use receives no admissible kind" (Map.is_empty ocaml_kinds);
  check "OCaml use receives no new recursive provenance"
    (Set.are_disjoint (pvs ocaml_copy) !Cgen.rec_result_pvars);
  List.iter [ T_int.SInt; T_bool.SBool ] ~f:(fun excluded ->
      let _, kinds = instantiate mode source excluded Map.Poly.empty in
      check
        ("non-answer result " ^ Term.str_of_sort excluded ^ " receives no kind")
        (Map.is_empty kinds));
  let current, current_kinds = (ref source, ref Map.Poly.empty) in
  for _ = 1 to 3 do
    let copy, kinds =
      instantiate mode !current
        (Sort.SVar (Ident.mk_fresh_svar ()))
        !current_kinds
    in
    check "each generic alias retains provenance"
      (Set.is_subset (pvs copy) ~of_:!Cgen.rec_result_pvars);
    check "each generic alias defers kind assignment" (Map.is_empty kinds);
    current := generalize copy;
    current_kinds := kinds
  done;
  let final_copy, kinds =
    instantiate mode !current T_real.SReal !current_kinds
  in
  check "Real use after three generic aliases is admissible"
    (Set.for_all (pvs final_copy) ~f:(fun p ->
         Poly.(
           Map.Poly.find kinds (Ident.pvar_to_tvar p) = Some (Kind.Adm Kind.Adm_expectation))));
  let target_sort = Rtype.sort_of_val alias in
  let target_p = Ident.mk_fresh_pvar () in
  let target =
    Rtype.mk_rbase target_sort
      ( v,
        Formula.mk_atom
          (Atom.mk_pvar_app target_p [ target_sort ]
             [ Term.mk_var v target_sort ]) )
  in
  let kinds =
    Cgen.adm_kinds_at_instance mode ~xty0:alias ~xty:target Map.Poly.empty
  in
  check "fresh binding return inherits provenance"
    (Set.is_subset (pvs target) ~of_:!Cgen.rec_result_pvars);
  check "fresh generic binding return still defers kind" (Map.is_empty kinds);
  let target, kinds = instantiate mode (generalize target) T_real.SReal kinds in
  check "fresh binding return is admissible at a later Real use"
    (Set.for_all (pvs target) ~f:(fun p ->
         Poly.(
           Map.Poly.find kinds (Ident.pvar_to_tvar p) = Some (Kind.Adm Kind.Adm_expectation))));
  let conditional = Cgen.HFL_Expectation Kind.Adm_conditional in
  let cond_p = Ident.mk_fresh_pvar () in
  let cond_source =
    Rtype.mk_rbase sort
      ( v,
        Formula.mk_atom
          (Atom.mk_pvar_app cond_p [ sort ] [ Term.mk_var v sort ]) )
  in
  check "conditional generic recursive result defers its kind"
    (Set.is_empty
       (Cgen.adm_pvars_of_rec_result conditional ~is_rec:true cond_source));
  let cond_source, kinds =
    instantiate conditional (generalize cond_source)
      (Sort.SVar (Ident.mk_fresh_svar ()))
      Map.Poly.empty
  in
  check "conditional deferred copy inherits provenance"
    (Set.is_subset (pvs cond_source) ~of_:!Cgen.rec_result_pvars);
  check "conditional deferred copy still has no kind" (Map.is_empty kinds);
  let cond_pair, kinds =
    instantiate conditional (generalize cond_source)
      (T_tuple.STuple [ T_real.SReal; T_real.SReal ])
      kinds
  in
  check "conditional pair receives the conditional admissible kind"
    (Set.for_all (pvs cond_pair) ~f:(fun p ->
         Poly.(
           Map.Poly.find kinds (Ident.pvar_to_tvar p) = Some (Kind.Adm Kind.Adm_conditional))));
  let _, kinds =
    instantiate conditional (generalize cond_source) T_real.SReal Map.Poly.empty
  in
  check "conditional scalar is not mistaken for a pair answer"
    (Map.is_empty kinds);
  let additional_sources =
    [
      "benchmarks/QHFL/simple/generic_identity_true_sat.ml";
      "benchmarks/QHFL/simple/generic_identity_false_unsat.ml";
      "benchmarks/QHFL/simple/recursive_identity_false_unsat.ml";
      "benchmarks/QHFL/simple/recursive_identity_true_sat.ml";
      "benchmarks/QHFL/simple/generic_identity_ordinary_true_sat.ml";
      "benchmarks/QHFL/simple/generic_identity_ordinary_false_unsat.ml";
      "benchmarks/QHFL/simple/recursive_generic_identity_call_true_sat.ml";
      "benchmarks/QHFL/simple/recursive_generic_identity_call_false_unsat.ml";
      "benchmarks/QHFL/simple/recursive_identity_two_calls_true_sat.ml";
      "benchmarks/QHFL/simple/recursive_identity_prefix_constraint_true_sat.ml";
      "benchmarks/QHFL/simple/recursive_identity_prefix_constraint_false_unsat.ml";
      "benchmarks/QHFL/simple/recursive_identity_shared_weak_true_sat.ml";
      "benchmarks/QHFL/simple/recursive_identity_shared_weak_false_unsat.ml";
      "benchmarks/QHFL/simple/recursive_identity_group_constraint_true_sat.ml";
      "benchmarks/QHFL/simple/recursive_identity_group_constraint_false_unsat.ml";
      "benchmarks/QHFL/simple/recursive_identity_group_reversed_true_sat.ml";
      "benchmarks/QHFL/simple/recursive_identity_group_two_applications_true_sat.ml";
      "benchmarks/QHFL/simple/recursive_identity_group_two_applications_false_unsat.ml";
      "benchmarks/QHFL/simple/recursive_identity_group_two_applications_reversed_true_sat.ml";
      "benchmarks/QHFL/simple/recursive_identity_group_two_applications_reversed_false_unsat.ml";
    ]
  in
  let selected_source =
    match List.tl_exn (Array.to_list (Sys.get_argv ())) with
    | [] -> None
    | [ source ] when List.mem additional_sources source ~equal:String.equal ->
        Some source
    | _ -> failwith "expected no argument or one additional source fixture"
  in
  let check_source ?(expect_adm = true) ?return_pvar ?(assertions = 1)
      ?(check_bound_pair = false) ?(check_prefix = false) filename =
    if Option.value_map selected_source ~default:true ~f:(String.equal filename)
    then (
      let module Fresh = RCaml.Cgen.Make (struct
        let config = rcaml_config
      end) in
      let problems = Or_error.ok_exn (Fresh.from_ml_file config filename) in
      check
        (filename ^ " has the expected assertion count")
        (List.length problems = assertions);
      List.iter problems ~f:(fun (_, problem) ->
          match problem with
          | RCaml.Problem.PAssertion (_, _, pcsp, _) ->
              let kinds = PCSP.Problem.kind_map_of pcsp in
              let active = PCSP.Problem.senv_of pcsp in
              check
                (filename ^ " has the expected active admissibility obligation")
                (Bool.equal expect_adm
                   (Map.Poly.existsi kinds ~f:(fun ~key ~data ->
                        Map.mem active key && Poly.(data = Kind.Adm Kind.Adm_expectation))));
              Option.iter return_pvar ~f:(fun name ->
                  check
                    (filename
                   ^ " makes its actual returned refinement admissible")
                    (Map.Poly.existsi kinds ~f:(fun ~key ~data ->
                         let actual = Ident.name_of_tvar key in
                         Map.mem active key
                         && Poly.(data = Kind.Adm Kind.Adm_expectation)
                         && (String.equal actual name
                            || String.is_prefix actual ~prefix:(name ^ "@")))));
              (if check_prefix then
                 let formulas = PCSP.Problem.old_formulas_of pcsp in
                 let has name phi =
                   Set.exists (Formula.pvs_of phi) ~f:(fun key ->
                       String.equal (Ident.name_of_pvar key) name)
                 in
                 if
                   String.is_substring filename ~substring:"prefix_constraint"
                   || String.is_substring filename ~substring:"group_constraint"
                   || String.is_substring filename ~substring:"group_reversed"
                 then
                   check
                     (filename ^ " retains its original marker fact")
                     (Set.exists formulas ~f:(fun phi ->
                          String.equal (Formula.str_of phi) "marker[:0] 1"))
                 else
                   check
                     (filename ^ " retains its original shared constraint")
                     (Set.exists formulas ~f:(fun phi ->
                          has "shared[:0]" phi && has "shared[:1]" phi)));
              if check_bound_pair then (
                let adm =
                  Map.Poly.filteri kinds ~f:(fun ~key ~data ->
                      Map.mem active key && Poly.(data = Kind.Adm Kind.Adm_expectation))
                  |> Map.Poly.keys
                in
                let returned =
                  List.filter adm ~f:(fun key ->
                      String.is_prefix (Ident.name_of_tvar key) ~prefix:"run")
                in
                let scalar =
                  List.filter adm ~f:(fun key ->
                      String.is_prefix (Ident.name_of_tvar key) ~prefix:"#pvar")
                in
                check
                  (filename ^ " retains both active admissible conjuncts")
                  (List.length adm = 2
                  && List.length returned = 1
                  && List.length scalar = 1);
                check
                  (filename ^ " keeps both predicates in the bound clause")
                  (Set.exists (PCSP.Problem.old_formulas_of pcsp) ~f:(fun phi ->
                       String.is_substring (Formula.str_of phi)
                         ~substring:"real(1)"
                       && List.length adm = 2
                       && List.for_all adm ~f:(fun key ->
                           Set.mem (Formula.pvs_of phi) (Ident.tvar_to_pvar key)))))
          | _ -> check "expected an assertion problem" false))
  in
  check_source
    "benchmarks/QHFL/simple/deferred_assert_false_unsat.ml";
  check_source
    "benchmarks/QHFL/simple/deferred_assert_true_sat.ml";
  check_source
    "benchmarks/QHFL/simple/deferred_alias_false_unsat.ml";
  check_source
    "benchmarks/QHFL/simple/deferred_single_alias_false_unsat.ml";
  check_source "benchmarks/QHFL/simple/deferred_alias_true_sat.ml";
  check_source ~return_pvar:"b[:2]"
    "benchmarks/QHFL/simple/partial_annotation_identity_false_unsat.ml";
  check_source ~return_pvar:"b[:2]"
    "benchmarks/QHFL/simple/full_annotation_identity_false_unsat.ml";
  check_source ~return_pvar:"b[:2]"
    "benchmarks/QHFL/simple/partial_annotation_identity_true_sat.ml";
  check_source ~expect_adm:false
    "benchmarks/QHFL/simple/ignored_recursive_argument_true_sat.ml";
  check_source ~expect_adm:false
    "benchmarks/QHFL/simple/ignored_recursive_argument_false_unsat.ml";
  check_source ~expect_adm:false
    "benchmarks/QHFL/simple/ocaml_recursive_identity_sat.ml";
  if Option.is_some selected_source then (
    check_source ~expect_adm:false
      "benchmarks/QHFL/simple/generic_identity_true_sat.ml";
    check_source ~expect_adm:false
      "benchmarks/QHFL/simple/generic_identity_false_unsat.ml";
    check_source ~return_pvar:"b[:2]"
      "benchmarks/QHFL/simple/recursive_identity_false_unsat.ml";
    check_source ~return_pvar:"b[:2]"
      "benchmarks/QHFL/simple/recursive_identity_true_sat.ml";
    check_source ~expect_adm:false
      "benchmarks/QHFL/simple/generic_identity_ordinary_true_sat.ml";
    check_source ~expect_adm:false
      "benchmarks/QHFL/simple/generic_identity_ordinary_false_unsat.ml";
    check_source ~check_bound_pair:true
      "benchmarks/QHFL/simple/recursive_generic_identity_call_true_sat.ml";
    check_source ~check_bound_pair:true
      "benchmarks/QHFL/simple/recursive_generic_identity_call_false_unsat.ml";
    check_source ~assertions:2 ~check_bound_pair:true
      "benchmarks/QHFL/simple/recursive_identity_two_calls_true_sat.ml";
    check_source ~check_bound_pair:true ~check_prefix:true
      "benchmarks/QHFL/simple/recursive_identity_prefix_constraint_true_sat.ml";
    check_source ~check_bound_pair:true ~check_prefix:true
      "benchmarks/QHFL/simple/recursive_identity_prefix_constraint_false_unsat.ml";
    check_source ~check_bound_pair:true ~check_prefix:true
      "benchmarks/QHFL/simple/recursive_identity_shared_weak_true_sat.ml";
    check_source ~check_bound_pair:true ~check_prefix:true
      "benchmarks/QHFL/simple/recursive_identity_shared_weak_false_unsat.ml";
    check_source ~check_bound_pair:true ~check_prefix:true
      "benchmarks/QHFL/simple/recursive_identity_group_constraint_true_sat.ml";
    check_source ~check_bound_pair:true ~check_prefix:true
      "benchmarks/QHFL/simple/recursive_identity_group_constraint_false_unsat.ml";
    check_source ~check_bound_pair:true ~check_prefix:true
      "benchmarks/QHFL/simple/recursive_identity_group_reversed_true_sat.ml";
    check_source
      "benchmarks/QHFL/simple/recursive_identity_group_two_applications_true_sat.ml";
    check_source
      "benchmarks/QHFL/simple/recursive_identity_group_two_applications_false_unsat.ml";
    check_source
      "benchmarks/QHFL/simple/recursive_identity_group_two_applications_reversed_true_sat.ml";
    check_source
      "benchmarks/QHFL/simple/recursive_identity_group_two_applications_reversed_false_unsat.ml");
  ignore
    (Or_error.ok_exn
       (Cgen.from_ml_string config ~filename:"variance_a.ml"
          "type +'a leaked = Leaked of 'a\n"));
  check "a visible declaration records its covariance"
    (Poly.(Cgen.invisible_param_polarities "leaked" 1 = [ (true, false) ]));
  ignore
    (Or_error.ok_exn
       (Cgen.from_ml_string config ~filename:"variance_b.ml" ""));
  check "a later program does not inherit an earlier datatype variance"
    (Poly.(Cgen.invisible_param_polarities "leaked" 1 = [ (true, true) ]));
  printf "rcaml_adm_instance: %d ok, %d violations\n" !passed !failed;
  if !failed > 0 then exit 1
