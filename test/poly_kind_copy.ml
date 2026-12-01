(* Does instantiating a predicate-polymorphic refinement type give every copy
   of an unknown the original's kind, however many times it is instantiated?

   A generalised function's type [forall P. ...] is instantiated afresh at
   each use: its unknowns are renamed, the constraints of the definition are
   renamed with them, and the kind map must be extended so that each copy has
   the original's kind.  When the entry was moved instead of copied, only the
   first use received the kind and every later copy was an ordinary unknown;
   for an admissible unknown in a recursive expectation function's return
   refinement, the ordinary copy took [false] as its least solution and
   every bound on that use held vacuously.

   Checked: three successive instantiations of [forall P Q. {v:real | P v /\ Q v}]
   with [P] admissible and [Q] ordinary give three distinct copies of each, the
   copies of [P] all admissible, the copies of [Q] without an entry, and the
   original entry kept.  Prints a tally and exits 1 on any failure. *)
open Core
open Ast
open Ast.LogicOld

let config : Rtype.config =
  {
    depend_on_func_args = false;
    depend_on_ref_args = false;
    depend_on_unit_args = false;
    gen_ref_pred_for_type_vars = false;
    share_ref_pred_with_same_type_vars = false;
    gen_ref_pred_for_fun_types = false;
    gen_ref_pred_for_ref_types = false;
    gen_ref_pred_for_tup_elems = false;
    gen_ref_pred_for_dt_params = false;
    constructor_field_refinement = Simple_fields;
    never_fail = false;
    can_fail_only_at_total_apps = false;
    can_cause_temp_eff_only_at_total_apps = false;
    enable_temp_eff = false;
    enable_pred_poly_for_constructors = false;
    enable_pred_poly_for_ref_types = false;
    instantiate_svars_to_int = false;
    fresh_pred_for_cont_composition = true;
    generic_constructor_instantiation = true;
    (* the copying encoding is the one whose kind copies are checked here *)
    pred_poly_encoding = Copying;
    sort_polymorphic_check_once = false;
    function_field_refinement = Like_other_fields;
    polymorphic_recursion_check_once = false;
    per_operation_polymorphism = false;
    op_poly_resumed_value_in_scope = false;
    op_poly_instances_in_scope = false;
    dependency_by_scope = false;
    op_poly_bound_by_entry = false;
    generalize_nonvalue_bindings = false;
    functor_dependency_sets = Whole_signature;
    external_determinism = Rtype.External_determinism.Oracle;
    external_return = Rtype.External_return.May_not_return;
    external_exceptions = Rtype.External_exceptions.No_exceptions;
    external_calls = Rtype.External_calls.External_havoc_arguments;
  }

let passed = ref 0
let failed = ref 0

let check label b =
  if b then incr passed
  else (
    incr failed;
    printf "FAIL %s\n" label)

let () =
  let p = Ident.Pvar "P_adm" and q = Ident.Pvar "Q_ord" in
  let v = Ident.Tvar "v" in
  let app pv =
    Formula.mk_atom
    @@ Atom.mk_pvar_app pv [ T_real.SReal ] [ Term.mk_var v T_real.SReal ]
  in
  let body = Rtype.mk_rbase T_real.SReal (v, Formula.mk_and (app p) (app q)) in
  let ty =
    Rtype.RForall
      ( Map.Poly.of_alist_exn [ (p, [ T_real.SReal ]); (q, [ T_real.SReal ]) ],
        Set.Poly.empty,
        Rtype.pure_comp_of_val ~config body )
  in
  let kind_map0 = Map.Poly.singleton (Ident.pvar_to_tvar p) (Kind.Adm Kind.Adm_expectation) in
  let instantiate kind_map =
    Rtype.instantiate_val
      ~print:(fun _ -> ())
      ~config [] kind_map
      (Map.Poly.empty, Map.Poly.empty)
      (ty, T_real.SReal)
  in
  let kind_map, copies =
    List.fold (List.init 3 ~f:Fn.id) ~init:(kind_map0, [])
      ~f:(fun (kind_map, copies) _ ->
        let t, _constrs, kind_map = instantiate kind_map in
        (kind_map, Set.to_list (Rtype.pvs_of_val t) :: copies))
  in
  let all = List.concat copies in
  check "three instances, two unknowns each"
    (List.for_all copies ~f:(fun c -> List.length c = 2));
  check "all copies distinct and fresh"
    (List.length (List.dedup_and_sort all ~compare:Ident.pvar_compare) = 6
    && not
         (List.exists all ~f:(fun x ->
              Ident.pvar_equal x p || Ident.pvar_equal x q)));
  let is_copy_of base x =
    String.is_prefix (Ident.name_of_pvar x)
      ~prefix:(Ident.name_of_pvar base ^ "@")
  in
  List.iteri (List.rev copies) ~f:(fun i c ->
      List.iter c ~f:(fun x ->
          let kind = Map.Poly.find kind_map (Ident.pvar_to_tvar x) in
          if is_copy_of p x then
            check
              (sprintf
                 "instance %d: copy %s of the admissible unknown is admissible"
                 (i + 1) (Ident.name_of_pvar x))
              (match kind with Some k -> Kind.is_adm k | None -> false)
          else if is_copy_of q x then
            check
              (sprintf
                 "instance %d: copy %s of the ordinary unknown has no entry"
                 (i + 1) (Ident.name_of_pvar x))
              (Option.is_none kind)
          else
            check (sprintf "unexpected unknown %s" (Ident.name_of_pvar x)) false));
  check "the original entry is kept"
    (match Map.Poly.find kind_map (Ident.pvar_to_tvar p) with
    | Some k -> Kind.is_adm k
    | None -> false);
  printf "poly kind copy: %d passed, %d failed\n" !passed !failed;
  if !failed > 0 then exit 1
