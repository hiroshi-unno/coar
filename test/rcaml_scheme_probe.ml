(* Compare compiler generalization with a stored top-level refinement scheme. *)
open Core
module CompilerIdent = Ident
open Ast
open Ast.LogicOld

let trace_ownership =
  Array.exists (Sys.get_argv ()) ~f:(String.equal "--trace-ownership")

let rcaml_config =
  let config =
    match Yojson.Safe.from_file "config/solver/rcaml.json" with
    | `List [ _; json ] -> Result.ok_or_failwith (RCaml.Config.of_yojson json)
    | _ -> failwith "expected RCaml configuration"
  in
  if trace_ownership then { config with verbose = true } else config

module Cgen = RCaml.Cgen.Make (struct
  let config = rcaml_config
end)

let vars_of_type env ty =
  let visited = Hash_set.Poly.create () in
  let vars = ref Map.Poly.empty in
  let rec visit ty =
    let repr = Types.Transient_expr.repr ty in
    if not (Hash_set.mem visited repr.id) then (
      Hash_set.add visited repr.id;
      match repr.desc with
      | Types.Tvar _ -> (
          match Cgen.MBcgen.sort_of_type_expr ~env (get_dtenv ()) ty with
          | Sort.SVar sv ->
              vars :=
                Map.Poly.set !vars ~key:sv
                  ~data:
                    (Types.get_level (Types.Transient_expr.type_expr repr)
                    = Btype.generic_level)
          | _ -> ())
      | _ -> Btype.iter_type_expr visit ty)
  in
  visit ty;
  !vars

let str_svs svs =
  String.concat ~sep:"," (List.map (Set.to_list svs) ~f:Ident.name_of_svar)

let () =
  let filename, binding, replay_callers =
    match Array.to_list (Sys.get_argv ()) with
    | [ _; filename; binding ] -> (filename, binding, false)
    | [ _; filename; binding; ("--check-retained-false-group" | "--check-shadow-refusal" | "--check-retained-shadow-group" | "--check-function-sibling-group" | "--check-alias-sibling-group" | "--check-conditional-sibling-group") ] ->
        (filename, binding, false)
    | [ _; filename; binding; "--replay-callers" ] ->
        (filename, binding, true)
    | [ _; filename; binding; "--check-group-gate" ] ->
        (filename, binding, false)
    | [ _; filename; binding; "--check-application-group" ] ->
        (filename, binding, false)
    | [ _; filename; binding; "--check-prefix-gate" ] ->
        (filename, binding, false)
    | [ _; filename; binding; "--check-own-bound-scheme" ] ->
        (filename, binding, false)
    | [ _; filename; binding; "--check-recursive-group" ] ->
        (filename, binding, false)
    | [ _; filename; binding; "--trace-ownership" ] ->
        (filename, binding, false)
    | _ ->
        failwith
          "usage: rcaml_scheme_probe <source.ml> <binding> \
           [--replay-callers|--check-prefix-gate|--check-own-bound-scheme|--check-recursive-group|--check-group-gate|--check-application-group|--trace-ownership|--check-retained-false-group|--check-shadow-refusal|--check-retained-shadow-group|--check-function-sibling-group|--check-alias-sibling-group|--check-conditional-sibling-group]"
  in
  let lexbuf = Lexing.from_string (In_channel.read_all filename) in
  Lexing.set_filename lexbuf filename;
  Compmisc.init_path ();
  let parsed = Parse.implementation lexbuf in
  let typed, _, _, _, _ =
    Typemod.type_structure (Compmisc.initial_env ()) parsed
  in
  ignore (Or_error.ok_exn (Cgen.top_level ~config:rcaml_config.cgen_config []));
  let initial =
    Cgen.
      {
        mode = OCaml;
        constrs = Set.Poly.empty;
        exi_senv = Map.Poly.empty;
        kind_map = Map.Poly.empty;
        fenv = get_fenv ();
        lifted_universals = Map.Poly.empty;
        dtenv = get_dtenv ();
        renv = Rtype.Env.mk_empty ();
        eff_schemes = Map.Poly.empty;
      }
  in
  let rec find envs = function
    | [] -> failwith ("binding not found: " ^ binding)
    | item :: rest -> (
        let next, _ =
          Cgen.of_struct_item ~config:rcaml_config.cgen_config envs item
        in
        match item.Typedtree.str_desc with
        | Typedtree.Tstr_value (_, vbs) -> (
            match
              List.find vbs ~f:(fun vb ->
                  match vb.Typedtree.vb_pat.pat_desc with
                  | Typedtree.Tpat_var (id, _, _) ->
                      String.equal (CompilerIdent.name id) binding
                  | _ -> false)
            with
            | Some vb -> (envs, next, vb, rest, List.length vbs, vbs)
            | None -> find next rest)
        | _ -> find next rest)
  in
  let before, after, vb, remaining, group_size, group =
    find initial typed.str_items
  in
  if
    Array.exists (Sys.get_argv ()) ~f:(String.equal "--check-application-group")
  then (
    let checks = ref [] in
    let check name ok = checks := (name, ok) :: !checks in
    check "two application members" (group_size = 2);
    let members =
      List.map group ~f:(fun vb ->
          let name =
            match vb.Typedtree.vb_pat.pat_desc with
            | Typedtree.Tpat_var (_, name, _) -> name.txt
            | _ -> failwith "application group expects variable patterns"
          in
          let ty = Rtype.Env.look_up_exn after.renv (Ident.Tvar name) in
          let compiler = vars_of_type vb.vb_pat.pat_env vb.vb_pat.pat_type in
          let generic = Map.Poly.key_set (Map.Poly.filter compiler ~f:Fn.id) in
          let weak =
            Map.Poly.key_set (Map.Poly.filter compiler ~f:(Fn.non Fn.id))
          in
          let stored, body = Rtype.let_type_poly ty in
          let penv, bounds, monotype = Rtype.let_pred_poly body in
          check
            (name ^ " quantifies exactly its compiler result")
            (Set.length generic = 1 && Set.equal generic stored);
          check
            (name ^ " preserves unquantified weak arguments")
            (Set.are_disjoint stored weak);
          check (name ^ " copies no sibling bound") (Set.is_empty bounds);
          check
            (name ^ " preserves the terminal result rank")
            (Set.equal generic
               (Term.svs_of_sort
                  (Rtype.sort_of_val (Rtype.ret_of_val monotype))));
          (name, generic, weak, monotype, penv))
    in
    List.iter members ~f:(fun (name, _, _, _, penv) ->
        let sibling_pvs =
          Set.Poly.union_list
          @@ List.filter_map members ~f:(fun (other, _, _, ty, _) ->
              if String.equal name other then None
              else Some (Rtype.pvs_of_val ty))
        in
        check
          (name ^ " does not abstract sibling predicates")
          (Set.are_disjoint sibling_pvs (Map.Poly.key_set penv)));
    (match members with
    | [ (_, first, weak1, ty1, _); (_, second, weak2, ty2, _) ] ->
        check "distinct generic results" (Set.are_disjoint first second);
        let shared = Set.inter weak1 weak2 in
        check "shared weak argument remains in both schemes"
          ((not (Set.is_empty shared))
          && Set.is_subset shared
               ~of_:(Term.svs_of_sort (Rtype.sort_of_val ty1))
          && Set.is_subset shared
               ~of_:(Term.svs_of_sort (Rtype.sort_of_val ty2)))
    | _ -> ());
    let cases = List.rev !checks in
    List.iter cases ~f:(fun (name, ok) ->
        printf "application_group %s=%b\n" name ok);
    let failures = List.count cases ~f:(fun (_, ok) -> not ok) in
    printf "application_group_checks=%d failures=%d\n" (List.length cases)
      failures;
    Stdlib.exit (if failures = 0 then 0 else 1));
  let ty =
    Option.value_exn (Rtype.Env.look_up after.renv (Ident.Tvar binding))
  in
  let compiler = vars_of_type vb.vb_pat.pat_env vb.vb_pat.pat_type in
  let generic = Map.Poly.key_set (Map.Poly.filter compiler ~f:Fn.id) in
  let weak = Map.Poly.key_set (Map.Poly.filter compiler ~f:(Fn.non Fn.id)) in
  let stored, stored_body = Rtype.let_type_poly ty in
  let _, stored_bounds, monotype = Rtype.let_pred_poly stored_body in
  printf
    "binding=%s compiler_generic={%s} compiler_weak={%s} stored_poly={%s}\n"
    binding (str_svs generic) (str_svs weak) (str_svs stored);
  printf "stored_type=%s\n"
    (Rtype.str_of_val ~config:rcaml_config.cgen_config ty);
  let expected_generic =
    Set.inter generic (Term.svs_of_sort (Rtype.sort_of_val monotype))
  in
  let environment_svs = Rtype.Env.svs_of before.renv in
  let added_constraints = Set.diff after.constrs before.constrs in
  printf
    "binding_context group_size=%d syntactic_pure=%b prefix_constraints=%d \
     accumulated_constraints=%d new_residual_constraints=%d mu=%d nu=%d\n"
    group_size
    (Cgen.MBcgen.is_pure vb.vb_expr.exp_desc)
    (Set.length before.constrs)
    (Set.length after.constrs)
    (Set.length added_constraints)
    (Map.length !Cgen.mu_preds)
    (Map.length !Cgen.nu_preds);
  printf "compiler_generic_in_environment={%s}\n"
    (str_svs (Set.inter expected_generic environment_svs));
  printf "compiler_weak_in_environment={%s}\n"
    (str_svs (Set.inter weak environment_svs));
  let prefix_svs =
    Set.Poly.union_list
    @@ List.map (Set.to_list before.constrs) ~f:Formula.svs_of
  in
  let prefix_pvs =
    Set.Poly.union_list
    @@ List.map (Set.to_list before.constrs) ~f:Formula.pvs_of
  in
  printf
    "shallow_compiler_generic_in_prefix={%s} binding_predicates_in_prefix={%s}\n"
    (str_svs (Set.inter expected_generic prefix_svs))
    (String.concat ~sep:","
       (List.map
          (Set.to_list (Set.inter (Rtype.pvs_of_val monotype) prefix_pvs))
          ~f:Ident.name_of_pvar));
  printf "stored_scheme_constraints=%d\n" (Set.length stored_bounds);
  printf "supported_independent_prefix=%b\n"
    (Set.length expected_generic = 1
    && Set.for_all before.constrs
         ~f:
           (Cgen.prefix_constraint_independent
              (Set.choose_exn expected_generic)
              (Rtype.pvs_of_val monotype)));
  if
    Array.exists (Sys.get_argv ()) ~f:(String.equal "--check-recursive-group")
  then (
    (* An application bound in a [let rec] group. Whether a member reads the
       candidate is decided here by identifier identity, independently of the
       production test, which compares names; the candidate is expected to be
       generalized exactly when no member reads it and its own right-hand side
       reads no member. *)
    let checks = ref [] in
    let check name ok = checks := (name, ok) :: !checks in
    let recursive =
      List.exists typed.str_items ~f:(fun item ->
          match item.Typedtree.str_desc with
          | Typedtree.Tstr_value (Asttypes.Recursive, vbs) ->
              List.exists vbs ~f:(fun other -> phys_equal other vb)
          | _ -> false)
    in
    check "binding is in a recursive group" recursive;
    let id_of other =
      match other.Typedtree.vb_pat.pat_desc with
      | Typedtree.Tpat_var (id, _, _) -> id
      | _ -> failwith "recursive group expects variable patterns"
    in
    let reads ids expr =
      let found = ref false in
      let iterator =
        {
          Tast_iterator.default_iterator with
          expr =
            (fun self expr ->
              (match expr.Typedtree.exp_desc with
              | Typedtree.Texp_ident (Path.Pident id, _, _)
                when List.exists ids ~f:(CompilerIdent.same id) ->
                  found := true
              | _ -> ());
              Tast_iterator.default_iterator.expr self expr);
        }
      in
      iterator.expr iterator expr;
      !found
    in
    let members = List.map group ~f:id_of in
    let own_reads = reads members vb.vb_expr in
    check "production test agrees on the candidate's right-hand side"
      (Bool.equal own_reads (Cgen.mentions_group_member group vb));
    let siblings = List.filter group ~f:(fun other -> not (phys_equal other vb)) in
    let dependent =
      List.filter siblings ~f:(fun other -> reads [ id_of vb ] other.vb_expr)
    in
    List.iter siblings ~f:(fun other ->
        check
          ("production test agrees on member "
          ^ CompilerIdent.name (id_of other))
          (Bool.equal
             (reads [ id_of vb ] other.vb_expr)
             (Cgen.mentions_group_member [ vb ] other)));
    let expect_generalized = (not own_reads) && List.is_empty dependent in
    printf "recursive_group dependent_members=%d expect_generalized=%b\n"
      (List.length dependent) expect_generalized;
    if expect_generalized then (
      check "one compiler generic result" (Set.length expected_generic = 1);
      check "stored result matches compiler" (Set.equal stored expected_generic);
      check "weak arguments stay unquantified" (Set.are_disjoint stored weak);
      check "scheme bounds stay in the enclosing problem"
        (Set.is_subset stored_bounds ~of_:after.constrs);
      let penv, _, _ = Rtype.let_pred_poly stored_body in
      let context_pvs =
        Rtype.Env.pvs_of (Rtype.Env.remove after.renv (Ident.Tvar binding))
      in
      check "quantified predicates are absent from the context"
        (Set.are_disjoint (Map.Poly.key_set penv) context_pvs);
      check "members other than the candidate stay monomorphic"
        (List.for_all siblings ~f:(fun other ->
             match
               Rtype.Env.look_up after.renv
                 (Ident.Tvar (CompilerIdent.name (id_of other)))
             with
             | Some sibling -> Set.is_empty (fst (Rtype.let_type_poly sibling))
             | None -> false));
      let uses = ref [] in
      let iterator =
        {
          Tast_iterator.default_iterator with
          expr =
            (fun self expr ->
              (match expr.Typedtree.exp_desc with
              | Typedtree.Texp_ident (Path.Pident id, _, _)
                when CompilerIdent.same id (id_of vb) ->
                  uses := expr :: !uses
              | _ -> ());
              Tast_iterator.default_iterator.expr self expr);
        }
      in
      List.iter remaining ~f:(iterator.structure_item iterator);
      check "a use after the group" (not (List.is_empty !uses));
      check "every use after the group instantiates the stored scheme"
        (List.for_all !uses ~f:(fun expr ->
             let target = Cgen.MBcgen.sort_of_expr after.dtenv expr in
             match
               Rtype.instantiate_val
                 ~print:(fun _ -> ())
                 ~config:rcaml_config.cgen_config [] after.kind_map
                 (Map.Poly.empty, Map.Poly.empty)
                 (ty, target)
             with
             | _ -> true
             | exception Failure _ -> false)))
    else check "candidate stays monomorphic" (Set.is_empty stored);
    let cases = List.rev !checks in
    List.iter cases ~f:(fun (name, ok) -> printf "recursive_group %s=%b\n" name ok);
    let failures = List.count cases ~f:(fun (_, ok) -> not ok) in
    printf "recursive_group_checks=%d failures=%d\n" (List.length cases) failures;
    Stdlib.exit (if failures = 0 then 0 else 1));
  if
    Array.exists (Sys.get_argv ()) ~f:(String.equal "--check-own-bound-scheme")
  then (
    (* The production stored scheme of an application whose own extracted
       bounds are nonempty: the bounds are in the scheme over its predicates,
       still in the enclosing problem on the original predicates, and every
       use instantiates them on fresh copies. *)
    let checks = ref [] in
    let check name ok = checks := (name, ok) :: !checks in
    let key = Ident.Tvar binding in
    let penv, _, _ = Rtype.let_pred_poly stored_body in
    let scheme_pvs = Map.Poly.key_set penv in
    let context_pvs = Rtype.Env.pvs_of (Rtype.Env.remove after.renv key) in
    check "one compiler generic result" (Set.length expected_generic = 1);
    check "actual stored result matches compiler"
      (Set.equal stored expected_generic);
    check "weak arguments stay unquantified" (Set.are_disjoint stored weak);
    check "own bounds are in the scheme" (not (Set.is_empty stored_bounds));
    check "scheme bounds are the binding's own extracted bounds"
      (Set.is_subset stored_bounds ~of_:added_constraints
      && (group_size > 1 || Set.equal stored_bounds added_constraints));
    check "scheme bounds mention a quantified predicate"
      (Set.exists stored_bounds ~f:(fun phi ->
           not (Set.are_disjoint (Formula.pvs_of phi) scheme_pvs)));
    check "scheme bounds mention only scheme or context predicates"
      (Set.for_all stored_bounds ~f:(fun phi ->
           Set.is_subset (Formula.pvs_of phi)
             ~of_:(Set.union scheme_pvs context_pvs)));
    check "quantified predicates are absent from the context"
      (Set.are_disjoint scheme_pvs context_pvs);
    check "bounds stay in the enclosing problem on the original predicates"
      (Set.is_subset stored_bounds ~of_:after.constrs);
    let binding_id =
      match vb.vb_pat.pat_desc with
      | Typedtree.Tpat_var (id, _, _) -> id
      | _ -> failwith "expected a variable binding"
    in
    let uses = ref [] in
    let iterator =
      {
        Tast_iterator.default_iterator with
        expr =
          (fun self expr ->
            (match expr.Typedtree.exp_desc with
            | Typedtree.Texp_ident (Path.Pident id, _, _)
              when CompilerIdent.same id binding_id ->
                uses := expr :: !uses
            | _ -> ());
            Tast_iterator.default_iterator.expr self expr);
      }
    in
    iterator.structure iterator typed;
    check "at least one use" (not (List.is_empty !uses));
    let copies =
      List.map (List.rev !uses) ~f:(fun expr ->
          let target = Cgen.MBcgen.sort_of_expr after.dtenv expr in
          match
            Rtype.instantiate_val
              ~print:(fun _ -> ())
              ~config:rcaml_config.cgen_config [] after.kind_map
              (Map.Poly.empty, Map.Poly.empty)
              (ty, target)
          with
          | instantiated, constrs, _ -> Some (instantiated, constrs)
          | exception Failure _ -> None)
    in
    check "every use instantiates the stored scheme"
      (List.for_all copies ~f:Option.is_some);
    let copies = List.filter_opt copies in
    let copy_pvs (instantiated, constrs) =
      Set.diff
        (Set.union (Rtype.pvs_of_val instantiated)
           (Set.Poly.union_list (List.map (Set.to_list constrs) ~f:Formula.pvs_of)))
        context_pvs
    in
    check "every instance carries a copy of every bound"
      (List.for_all copies ~f:(fun (_, constrs) ->
           Set.length constrs >= Set.length stored_bounds));
    check "instances use fresh predicates"
      (List.for_all copies ~f:(fun copy ->
           Set.are_disjoint (copy_pvs copy) scheme_pvs));
    check "instances do not share predicates"
      (List.for_alli copies ~f:(fun i copy ->
           List.for_alli copies ~f:(fun j other ->
               i >= j || Set.are_disjoint (copy_pvs copy) (copy_pvs other))));
    let cases = List.rev !checks in
    List.iter cases ~f:(fun (name, ok) -> printf "own_bound %s=%b\n" name ok);
    let failures = List.count cases ~f:(fun (_, ok) -> not ok) in
    printf "own_bound_checks=%d failures=%d\n" (List.length cases) failures;
    Stdlib.exit (if failures = 0 then 0 else 1));
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--check-group-gate") then (
    if group_size <> 2 then failwith "group gate expects two variable bindings";
    let key_of vb =
      match vb.Typedtree.vb_pat.pat_desc with
      | Typedtree.Tpat_var (_, name, _) -> Ident.Tvar name.txt
      | _ -> failwith "group gate expects variable patterns"
    in
    let key = Ident.Tvar binding in
    let sibling = List.find_exn group ~f:(fun vb -> Poly.(key_of vb <> key)) in
    let sibling_key = key_of sibling in
    let sibling_ty = Rtype.Env.look_up_exn after.renv sibling_key in
    let renv = Rtype.Env.set_ty after.renv key monotype in
    (* These are explicit guard inputs. Actual extracted ownership is separately
       observed by --trace-ownership, rather than inferred from this difference. *)
    let ownership own other =
      List.map group ~f:(fun vb ->
          if Poly.(key_of vb = key) then own else other)
    in
    let empty = Set.Poly.empty in
    let apply envs is_rec bounds shadow_map renv =
      Cgen.generalize_application_group ~config:rcaml_config.cgen_config envs
        is_rec group bounds shadow_map renv
    in
    let accepted =
      apply before false (ownership empty added_constraints) Map.Poly.empty renv
    in
    let accepted_ty = Rtype.Env.look_up_exn accepted key in
    let quantifiers, body = Rtype.let_type_poly accepted_ty in
    let penv, bounds, _ = Rtype.let_pred_poly body in
    let refuses envs is_rec bounds shadow_map renv =
      let result = apply envs is_rec bounds shadow_map renv in
      Set.is_empty
        (fst (Rtype.let_type_poly (Rtype.Env.look_up_exn result key)))
    in
    let sv = Set.choose_exn expected_generic in
    let sort_overlap =
      Formula.mk_atom
        (Atom.mk_pvar_app (Ident.Pvar "group_result") [ Sort.SVar sv ]
           [ Term.mk_var (Ident.Tvar "group_result") (Sort.SVar sv) ])
    in
    let args, _ = Rtype.args_ret_of_val monotype in
    let predicate_overlap = snd (Rtype.pred_of_val (snd (List.hd_exn args))) in
    let unsupported =
      Formula.eq
        (Term.mk_var (Ident.Tvar "group_ref") (T_ref.SRef (Sort.SVar sv)))
        (Term.mk_var (Ident.Tvar "group_ref") (T_ref.SRef (Sort.SVar sv)))
    in
    let sibling_pvs = Rtype.pvs_of_val sibling_ty in
    let independent_arrow =
      Rtype.subst_sorts_val ~config:rcaml_config.cgen_config
        (Map.Poly.singleton sv (Sort.SVar (Ident.mk_fresh_svar ())))
        monotype
      |> Rtype.map_formula_val ~f:(fun _ -> Formula.mk_true ())
    in
    let independent ty =
      Cgen.application_sibling_independent ~config:rcaml_config.cgen_config sv
        (Rtype.pvs_of_val monotype)
        ty
    in
    let arrow_with_formula phi =
      match independent_arrow with
      | Rtype.RArrow (x, arg, comp, (v, _)) ->
          Rtype.RArrow (x, arg, comp, (v, phi))
      | _ -> failwith "expected an arrow fixture"
    in
    let effectful_arrow =
      match independent_arrow with
      | Rtype.RArrow (x, arg, comp, pred) ->
          Rtype.RArrow
            ( x,
              arg,
              { comp with cont_eff = Rtype.EVar (Ident.mk_fresh_evar ()) },
              pred )
      | _ -> failwith "expected an arrow fixture"
    in
    let constrained_arrow = Rtype.Env.set_ty renv sibling_key independent_arrow in
    let int_var name = Term.mk_var (Ident.Tvar name) T_int.SInt in
    let result_var name = Term.mk_var (Ident.Tvar name) (Sort.SVar sv) in
    let arith_bound =
      Formula.leq (T_int.mk_add (int_var "gate_x") (T_int.mk_int Z.one))
        (int_var "gate_y")
    in
    let result_equality = Formula.eq (result_var "gate_r") (result_var "gate_s") in
    let quantified_independent =
      Formula.forall [ (Ident.Tvar "gate_q", T_int.SInt) ]
        (Formula.eq (int_var "gate_q") (int_var "gate_q"))
    in
    let quantified_result =
      (* Built with mk_bind: forall drops a binder its body does not use. *)
      Formula.mk_bind Formula.Forall [ (Ident.Tvar "gate_q", Sort.SVar sv) ]
        (Formula.mk_atom
           (Atom.mk_pvar_app (Ident.Pvar "gate_independent") [ T_int.SInt ]
              [ int_var "gate_y" ]))
    in
    let tuple_sel sorts =
      Formula.eq
        (T_tuple.mk_tuple_sel sorts
           (Term.mk_var (Ident.Tvar "gate_pair") (T_tuple.STuple sorts))
           1)
        (int_var "gate_y")
    in
    let tuple_result = tuple_sel [ Sort.SVar sv; T_int.SInt ] in
    let tuple_independent = tuple_sel [ T_bool.SBool; T_int.SInt ] in
    let independent_bound =
      Formula.mk_atom
        (Atom.mk_pvar_app (Ident.Pvar "independent_sibling_bound") [ T_int.SInt ]
           [ Term.mk_var (Ident.Tvar "sibling_argument") T_int.SInt ])
    in
    let admits_arrow bound =
      let result =
        apply before false
          (ownership empty (Set.Poly.singleton bound))
          Map.Poly.empty constrained_arrow
      in
      Set.equal
        (fst (Rtype.let_type_poly (Rtype.Env.look_up_exn result key)))
        expected_generic
    in
    let shadow_before =
      { before with renv = Rtype.Env.set_ty before.renv sibling_key sibling_ty }
    in
    let shadow_renv, shadow_map =
      Rtype.Env.update_with ~config:rcaml_config.cgen_config shadow_before.renv
        (Rtype.Env.of_list [ (key, monotype); (sibling_key, sibling_ty) ])
    in
    let shadow_admitted =
      not
        (refuses shadow_before false
           (ownership empty added_constraints)
           shadow_map shadow_renv)
    in
    let old_key = Map.Poly.find_exn shadow_map sibling_key in
    let old_term_bound key =
      Formula.mk_atom
        (Atom.mk_pvar_app (Ident.Pvar "old_scalar_constraint") [ T_int.SInt ]
           [ Term.mk_var key T_int.SInt ])
    in
    let old_bound = old_term_bound sibling_key in
    let retained_bound = old_term_bound old_key in
    let prefix_shadow = { shadow_before with constrs = Set.Poly.singleton old_bound } in
    let retained_prefix =
      { shadow_before with constrs = Set.Poly.singleton retained_bound }
    in
    let cross_sort_renv =
      Rtype.Env.set_ty shadow_renv sibling_key
        (Rtype.simple_val_of_sort ~config:rcaml_config.cgen_config T_bool.SBool)
    in
    let dependent_before =
      { shadow_before with
        renv = Rtype.Env.set_ty shadow_before.renv
                 (Ident.Tvar "prior_dependent_arrow")
                 (arrow_with_formula old_bound) }
    in
    let mapped_prior =
      Rtype.RForall
        (Map.Poly.singleton (Ident.Pvar "prior_map_predicate") [ T_int.SInt ],
         Set.Poly.singleton old_bound,
         Rtype.pure_comp_of_val ~config:rcaml_config.cgen_config independent_arrow)
    in
    let rebuilt_prior =
      Rtype.rename_val ~config:rcaml_config.cgen_config Map.Poly.empty mapped_prior
    in
    let renamed_prior =
      Rtype.rename_val ~config:rcaml_config.cgen_config shadow_map mapped_prior
    in
    let mapped_before =
      { shadow_before with renv =
          Rtype.Env.set_ty shadow_before.renv (Ident.Tvar "prior_map_arrow") mapped_prior }
    in
    let cases =
      [
        ( "map-bearing exact retention compares without closure exception",
          Cgen.retained_type_equal mapped_prior rebuilt_prior );
        ( "map-bearing bound change refused",
          not (Cgen.retained_type_equal mapped_prior renamed_prior) );
        ( "map-bearing renamed prior dependency accepted",
          not (refuses mapped_before false (ownership empty added_constraints)
                 shadow_map
                 (Rtype.Env.set_ty shadow_renv (Ident.Tvar "prior_map_arrow") renamed_prior)) );
        ("retained scalar shadow accepted", shadow_admitted);
        ( "cross-sort scalar shadow accepted without old references",
          not (refuses shadow_before false (ownership empty added_constraints)
                 shadow_map cross_sort_renv) );
        ( "old scalar prefix reference refused",
          refuses prefix_shadow false (ownership empty added_constraints)
            shadow_map shadow_renv );
        ( "old scalar local reference refused",
          refuses shadow_before false (ownership empty (Set.Poly.singleton old_bound))
            shadow_map shadow_renv );
        ( "retained fresh scalar prefix reference accepted",
          not (refuses retained_prefix false (ownership empty added_constraints)
                 shadow_map shadow_renv) );
        ( "prior dependent refinement refused",
          refuses dependent_before false (ownership empty added_constraints)
            shadow_map shadow_renv );
        ( "preserved renamed prior refinement accepted",
          not (refuses dependent_before false (ownership empty added_constraints)
                 shadow_map
                 (Rtype.Env.set_ty shadow_renv (Ident.Tvar "prior_dependent_arrow")
                    (Rtype.rename_val ~config:rcaml_config.cgen_config shadow_map
                       (arrow_with_formula old_bound)))) );
        ( "lost shadow provenance refused",
          refuses shadow_before false
            (ownership empty added_constraints)
            shadow_map (Rtype.Env.remove shadow_renv old_key) );
        ( "shadow target collision refused",
          refuses shadow_before false
            (ownership empty added_constraints)
            (Map.Poly.singleton sibling_key key) shadow_renv );
        ("independent constrained arrow accepted", admits_arrow independent_bound);
        ( "constrained arrow result overlap refused",
          not (admits_arrow sort_overlap) );
        ( "constrained arrow predicate overlap refused",
          not (admits_arrow predicate_overlap) );
        ( "constrained arrow unsupported bound refused",
          not (admits_arrow unsupported) );
        ("independent raw arrow accepted", independent independent_arrow);
        ( "shared result rank refused",
          not
            (independent
               (Rtype.map_formula_val monotype ~f:(fun _ -> Formula.mk_true ())))
        );
        ( "formula-only result overlap refused",
          not (independent (arrow_with_formula sort_overlap)) );
        ( "formula-only predicate overlap refused",
          not (independent (arrow_with_formula predicate_overlap)) );
        ( "unsupported refined arrow formula refused",
          not (independent (arrow_with_formula unsupported)) );
        ("effectful arrow refused", not (independent effectful_arrow));
        ( "polymorphic sibling over its own rank accepted",
          independent
            (Rtype.mk_type_poly ~config:rcaml_config.cgen_config
               (Set.Poly.singleton (Ident.mk_fresh_svar ()))
               (Rtype.pure_comp_of_val ~config:rcaml_config.cgen_config
                  independent_arrow)) );
        ( "polymorphic sibling binding the result rank refused",
          not
            (independent
               (Rtype.mk_type_poly ~config:rcaml_config.cgen_config
                  (Set.Poly.singleton sv)
                  (Rtype.pure_comp_of_val ~config:rcaml_config.cgen_config
                     independent_arrow))) );
        ( "predicate-polymorphic sibling with its own predicates accepted",
          independent
            (Rtype.RForall
               ( Map.Poly.singleton (Ident.Pvar "sibling_own_predicate")
                   [ T_int.SInt ],
                 Set.Poly.singleton independent_bound,
                 Rtype.pure_comp_of_val ~config:rcaml_config.cgen_config
                   independent_arrow )) );
        ( "predicate-polymorphic sibling binding a candidate predicate refused",
          not
            (independent
               (Rtype.RForall
                  ( Map.Poly.of_alist_exn
                      (List.map (Set.to_list (Rtype.pvs_of_val monotype))
                         ~f:(fun pv -> (pv, [ T_int.SInt ]))),
                    Set.Poly.empty,
                    Rtype.pure_comp_of_val ~config:rcaml_config.cgen_config
                      independent_arrow ))) );
        ( "predicate-polymorphic sibling with an independent unused signature accepted",
          independent
            (Rtype.RForall
               ( Map.Poly.singleton (Ident.Pvar "sibling_unused_predicate")
                   [ T_int.SInt; T_bool.SBool ],
                 Set.Poly.empty,
                 Rtype.pure_comp_of_val ~config:rcaml_config.cgen_config
                   independent_arrow )) );
        ( "predicate-polymorphic sibling whose unused signature names the result rank refused",
          not
            (independent
               (Rtype.RForall
                  ( Map.Poly.singleton (Ident.Pvar "sibling_unused_predicate")
                      [ Sort.SVar sv ],
                    Set.Poly.empty,
                    Rtype.pure_comp_of_val ~config:rcaml_config.cgen_config
                      independent_arrow ))) );
        ( "predicate-polymorphic sibling bound over the result rank refused",
          not
            (independent
               (Rtype.RForall
                  ( Map.Poly.singleton (Ident.Pvar "sibling_own_predicate")
                      [ T_int.SInt ],
                    Set.Poly.singleton sort_overlap,
                    Rtype.pure_comp_of_val ~config:rcaml_config.cgen_config
                      independent_arrow ))) );
        ( "arithmetic comparison over independent terms accepted",
          independent (arrow_with_formula arith_bound) );
        ( "equality over the result rank refused",
          not (independent (arrow_with_formula result_equality)) );
        ( "quantified independent bound accepted",
          independent (arrow_with_formula quantified_independent) );
        ( "quantifier over the result rank refused",
          not (independent (arrow_with_formula quantified_result)) );
        ( "tuple selector over the result rank refused",
          not (independent (arrow_with_formula tuple_result)) );
        ( "tuple selector over independent sorts accepted",
          independent (arrow_with_formula tuple_independent) );
        ( "tuple sibling of independent sorts accepted",
          independent
            (Rtype.RTuple
               ( [ Rtype.simple_val_of_sort ~config:rcaml_config.cgen_config
                     T_int.SInt;
                   Rtype.simple_val_of_sort ~config:rcaml_config.cgen_config
                     T_bool.SBool ],
                 Rtype.mk_fresh_trivial_pred () )) );
        ( "tuple sibling with a result-rank component refused",
          not
            (independent
               (Rtype.RTuple
                  ( [ Rtype.mk_rbase (Sort.SVar sv)
                        (Rtype.mk_fresh_trivial_pred ()) ],
                    Rtype.mk_fresh_trivial_pred () ))) );
        ( "reference sibling over the result rank refused",
          not
            (independent
               (Rtype.RRef
                  ( Rtype.mk_rbase (Sort.SVar sv) (Rtype.mk_fresh_trivial_pred ()),
                    Rtype.mk_fresh_trivial_pred () ))) );
        ("scalar sibling accepted", Set.equal quantifiers expected_generic);
        ("weak arguments not quantified", Set.are_disjoint quantifiers weak);
        ("sibling bounds not copied", Set.is_empty bounds);
        ( "sibling type unchanged",
          Poly.(Rtype.Env.look_up_exn accepted sibling_key = sibling_ty) );
        ( "sibling predicates not abstracted",
          Set.are_disjoint sibling_pvs (Map.Poly.key_set penv) );
        ( "own bounds over own predicates moved into the scheme",
          let own = snd (Rtype.pred_of_val (snd (List.hd_exn args))) in
          let result =
            apply before false (ownership (Set.Poly.singleton own) empty)
              Map.Poly.empty renv
          in
          let quantifiers, body =
            Rtype.let_type_poly (Rtype.Env.look_up_exn result key)
          in
          let penv, bounds, _ = Rtype.let_pred_poly body in
          Set.equal quantifiers expected_generic
          && Set.equal bounds (Set.Poly.singleton own)
          && Set.is_subset (Formula.pvs_of own) ~of_:(Map.Poly.key_set penv) );
        ( "own bounds over a foreign predicate refused",
          refuses before false
            (ownership
               (Set.Poly.singleton
                  (Formula.mk_atom
                     (Atom.mk_pvar_app (Ident.Pvar "group_foreign") [ T_int.SInt ]
                        [ T_int.zero () ])))
               empty)
            Map.Poly.empty renv );
        ( "own bounds over a sibling predicate keep it shared",
          (* A sibling's predicate is fixed by the enclosing problem, like a
             predicate of the preceding environment: the scheme keeps it
             free, so every instance refers to the same one. *)
          let sibling_bound = snd (Rtype.pred_of_val sibling_ty) in
          Set.is_empty sibling_pvs
          ||
          let result =
            apply before false
              (ownership (Set.Poly.singleton sibling_bound) empty)
              Map.Poly.empty renv
          in
          let quantifiers, body =
            Rtype.let_type_poly (Rtype.Env.look_up_exn result key)
          in
          let penv, bounds, _ = Rtype.let_pred_poly body in
          Set.equal quantifiers expected_generic
          && Set.equal bounds (Set.Poly.singleton sibling_bound)
          && Set.are_disjoint sibling_pvs (Map.Poly.key_set penv) );
        ( "sibling result-sort overlap refused",
          refuses before false
            (ownership empty (Set.Poly.singleton sort_overlap))
            Map.Poly.empty renv );
        ( "sibling predicate overlap refused",
          refuses before false
            (ownership empty (Set.Poly.singleton predicate_overlap))
            Map.Poly.empty renv );
        ( "unsupported sibling constraint refused",
          refuses before false
            (ownership empty (Set.Poly.singleton unsupported))
            Map.Poly.empty renv );
        ( "higher-order sibling refused",
          refuses before false (ownership empty empty) Map.Poly.empty
            (Rtype.Env.set_ty renv sibling_key monotype) );
        ( "weak scalar sibling refused",
          refuses before false (ownership empty empty) Map.Poly.empty
            (Rtype.Env.set_ty renv sibling_key
               (Rtype.mk_rbase (Sort.SVar sv) (Rtype.mk_fresh_trivial_pred ())))
        );
        ( "recursive group with an independent candidate accepted",
          not
            (refuses before true
               (ownership empty added_constraints)
               Map.Poly.empty renv) );
        ( "shadow map refused",
          refuses before false
            (ownership empty added_constraints)
            (Map.Poly.singleton sibling_key (Ident.Tvar "old_marker"))
            renv );
        ( "shadowed preceding key refused",
          refuses
            {
              before with
              renv = Rtype.Env.set_ty before.renv sibling_key sibling_ty;
            }
            false
            (ownership empty added_constraints)
            Map.Poly.empty renv );
        ( "environment formulas refused",
          refuses before false
            (ownership empty added_constraints)
            Map.Poly.empty
            (Rtype.Env.add_phi renv (Formula.mk_true ())) );
        ( "ownership arity mismatch refused",
          refuses before false [] Map.Poly.empty renv );
      ]
    in
    List.iter cases ~f:(fun (name, ok) -> printf "group_gate %s=%b\n" name ok);
    let failures = List.count cases ~f:(fun (_, ok) -> not ok) in
    printf "group_gate_checks=%d failures=%d\n" (List.length cases) failures;
    Stdlib.exit (if failures = 0 then 0 else 1));
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--check-prefix-gate") then (
    let renv = Rtype.Env.set_ty after.renv (Ident.Tvar binding) monotype in
    let apply envs constrs =
      Cgen.generalize_application_result ~config:rcaml_config.cgen_config envs
        false [ vb ] constrs renv
      |> fun env ->
      Option.value_exn (Rtype.Env.look_up env (Ident.Tvar binding))
    in
    let accepted = apply before Set.Poly.empty in
    let quantifiers, body = Rtype.let_type_poly accepted in
    let _, bounds, _ = Rtype.let_pred_poly body in
    let args, _ = Rtype.args_ret_of_val monotype in
    let _, first_arg = List.hd_exn args in
    let predicate_overlap = snd (Rtype.pred_of_val first_arg) in
    if
      not (Set.are_disjoint expected_generic (Formula.svs_of predicate_overlap))
    then failwith "predicate-overlap control also mentions the generic result";
    let sv = Set.choose_exn expected_generic in
    let term = Term.mk_var (Ident.Tvar "prefix_result") (Sort.SVar sv) in
    let sort_overlap =
      Formula.mk_atom
        (Atom.mk_pvar_app (Ident.Pvar "prefix_sort") [ Sort.SVar sv ] [ term ])
    in
    if not (Set.mem (Formula.svs_of sort_overlap) sv) then
      failwith "sort-overlap control lost its generic result sort";
    if
      not
        (Set.are_disjoint
           (Formula.pvs_of sort_overlap)
           (Rtype.pvs_of_val monotype))
    then failwith "sort-overlap control also mentions a binding predicate";
    let nested =
      Term.mk_var (Ident.Tvar "prefix_nested") (T_ref.SRef (Sort.SVar sv))
    in
    let compound_overlap = Formula.eq nested nested in
    let numeric = Term.mk_fsym_app (T_num.Value ("0", sv)) [] in
    let numeric_overlap = Formula.eq numeric numeric in
    let misses phi = not (Set.mem (Formula.svs_of phi) sv) in
    printf "shallow_svs_misses_compound=%b shallow_svs_misses_numeric=%b\n"
      (misses compound_overlap) (misses numeric_overlap);
    if not (misses compound_overlap && misses numeric_overlap) then
      failwith "shallow collector controls no longer reproduce its omissions";
    let refuses phi =
      let result =
        apply
          { before with constrs = Set.add before.constrs phi }
          Set.Poly.empty
      in
      Set.is_empty (fst (Rtype.let_type_poly result))
    in
    let cases =
      [
        ("independent prefix accepted", Set.equal quantifiers expected_generic);
        ("prefix bounds not copied", Set.is_empty bounds);
        ("weak arguments not quantified", Set.are_disjoint quantifiers weak);
        ("prefix predicate overlap refused", refuses predicate_overlap);
        ("prefix result-sort overlap refused", refuses sort_overlap);
        ("compound prefix rank refused", refuses compound_overlap);
        ("numeric-symbol prefix rank refused", refuses numeric_overlap);
        ( "local bounds over own predicates moved into the scheme",
          let quantifiers, body =
            Rtype.let_type_poly
              (apply before (Set.Poly.singleton predicate_overlap))
          in
          let _, bounds, _ = Rtype.let_pred_poly body in
          Set.equal quantifiers expected_generic
          && Set.equal bounds (Set.Poly.singleton predicate_overlap) );
        ( "local bounds over a foreign predicate refused",
          Set.is_empty
            (fst
               (Rtype.let_type_poly
                  (apply before
                     (Set.Poly.singleton
                        (Formula.mk_atom
                           (Atom.mk_pvar_app (Ident.Pvar "prefix_foreign")
                              [ T_int.SInt ] [ T_int.zero () ])))))) );
        ( "local bounds mixing own and foreign predicates refused",
          Set.is_empty
            (fst
               (Rtype.let_type_poly
                  (apply before
                     (Set.Poly.singleton
                        (Formula.mk_or predicate_overlap
                           (Formula.mk_atom
                              (Atom.mk_pvar_app (Ident.Pvar "prefix_foreign")
                                 [ T_int.SInt ] [ T_int.zero () ]))))))) );
      ]
    in
    List.iter cases ~f:(fun (name, ok) -> printf "prefix_gate %s=%b\n" name ok);
    let failures = List.count cases ~f:(fun (_, ok) -> not ok) in
    printf "prefix_gate_checks=%d failures=%d\n" (List.length cases) failures;
    Stdlib.exit (if failures = 0 then 0 else 1));
  Set.iter before.constrs ~f:(fun phi ->
      printf "prefix_constraint=%s\n" (Formula.str_of phi));
  Set.iter added_constraints ~f:(fun phi ->
      printf "new_residual_constraint=%s\n" (Formula.str_of phi));
  let check_alias_sibling =
    Array.exists (Sys.get_argv ()) ~f:(String.equal "--check-alias-sibling-group")
  in
  let check_conditional_sibling =
    Array.exists (Sys.get_argv ()) ~f:(String.equal "--check-conditional-sibling-group")
  in
  if check_alias_sibling || check_conditional_sibling
     || Array.exists (Sys.get_argv ()) ~f:(String.equal "--check-function-sibling-group") then (
    let checks = ref [] in
    let check name ok = checks := (name, ok) :: !checks in
    check "one compiler generic result" (Set.length expected_generic = 1);
    check "actual stored result matches compiler" (Set.equal stored expected_generic);
    check "weak arguments stay unquantified" (Set.are_disjoint stored weak);
    check "stored scheme has no copied bounds" (Set.is_empty stored_bounds);
    let functions = List.filter group ~f:(fun sibling ->
        match sibling.Typedtree.vb_expr.exp_desc with
        | Typedtree.Texp_ident (Path.Pident _, _, _) when check_alias_sibling -> true
        | Typedtree.Texp_ifthenelse _ when check_conditional_sibling -> true
        | Typedtree.Texp_function _ when not check_alias_sibling && not check_conditional_sibling -> true
        | _ -> false) in
    check "exactly one selected sibling" (List.length functions = 1);
    let sibling = List.hd_exn functions in
    let sibling_key = match sibling.Typedtree.vb_pat.pat_desc with
      | Typedtree.Tpat_var (_, name, _) -> Ident.Tvar name.txt
      | _ -> failwith "function sibling expects a variable binding" in
    let sibling_ty = Rtype.Env.look_up_exn after.renv sibling_key in
    let sibling_pvs = Rtype.pvs_of_val sibling_ty in
    if check_conditional_sibling then (
      let monomorphic = Rtype.Env.set_ty after.renv (Ident.Tvar binding) monotype in
      let ownership own other = List.map group ~f:(fun vb ->
        match vb.Typedtree.vb_pat.pat_desc with
        | Typedtree.Tpat_var (_, name, _) when String.equal name.txt binding -> own
        | _ -> other) in
      let apply own other env =
        Cgen.generalize_application_group ~config:rcaml_config.cgen_config before
          false group (ownership own other) Map.Poly.empty env
        |> fun env -> fst (Rtype.let_type_poly
             (Rtype.Env.look_up_exn env (Ident.Tvar binding))) in
      let empty = Set.Poly.empty in
      check "conditional guard accepts actual complete sibling bounds"
        (Set.equal (apply empty added_constraints monomorphic) expected_generic);
      let sv = Set.choose_exn expected_generic in
      let overlap = Formula.mk_atom (Atom.mk_pvar_app
        (Ident.Pvar "conditional_rank_overlap") [ Sort.SVar sv ]
        [ Term.mk_var (Ident.Tvar "conditional_rank_argument") (Sort.SVar sv) ]) in
      check "conditional guard refuses sibling result rank overlap"
        (Set.is_empty (apply empty (Set.add added_constraints overlap) monomorphic));
      let args, _ = Rtype.args_ret_of_val monotype in
      let overlap = snd (Rtype.pred_of_val (snd (List.hd_exn args))) in
      check "conditional guard refuses sibling candidate predicate overlap"
        (Set.is_empty (apply empty (Set.add added_constraints overlap) monomorphic));
      (* Bounds owned by the candidate go into its scheme; the sibling
         predicates they mention are fixed by the enclosing problem and stay
         unquantified, shared by every instance. *)
      check "conditional guard keeps sibling predicates of candidate bounds shared"
        (Set.equal (apply added_constraints added_constraints monomorphic)
           expected_generic
        &&
        let env =
          Cgen.generalize_application_group ~config:rcaml_config.cgen_config
            before false group (ownership added_constraints added_constraints)
            Map.Poly.empty monomorphic
        in
        let _, body =
          Rtype.let_type_poly (Rtype.Env.look_up_exn env (Ident.Tvar binding))
        in
        let penv, bounds, _ = Rtype.let_pred_poly body in
        Set.equal bounds added_constraints
        && Set.are_disjoint sibling_pvs (Map.Poly.key_set penv));
      let effectful = match sibling_ty with
        | Rtype.RArrow (x, arg, comp, pred) ->
            Rtype.RArrow (x, arg,
              { comp with cont_eff = Rtype.EVar (Ident.mk_fresh_evar ()) }, pred)
        | _ -> failwith "conditional fixture expects raw arrow" in
      check "conditional guard refuses latent effect"
        (Set.is_empty (apply empty added_constraints
          (Rtype.Env.set_ty monomorphic sibling_key effectful)));
      let has_false_bound = Set.exists added_constraints ~f:(function
        | Formula.UnaryOp (Formula.Not,
            Formula.Atom (Atom.App (Predicate.Var _, _, _), _), _) -> true
        | _ -> false) in
      check "only selected false branch creates unconditional failure obligation"
        (Bool.equal has_false_bound
          (String.is_substring filename ~substring:"false_unsat")));
    if check_alias_sibling then (
      let origin = match sibling.Typedtree.vb_expr.exp_desc with
        | Typedtree.Texp_ident (path, _, _) -> Ident.Tvar (Path.name path)
        | _ -> failwith "alias fixture expects a local identifier" in
      let monomorphic = Rtype.Env.set_ty after.renv (Ident.Tvar binding) monotype in
      let ownership bound = List.map group ~f:(fun vb ->
        match vb.Typedtree.vb_pat.pat_desc with
        | Typedtree.Tpat_var (_, name, _) when String.equal name.txt binding -> Set.Poly.empty
        | _ -> bound) in
      let apply envs bound =
        Cgen.generalize_application_group ~config:rcaml_config.cgen_config envs
          false group (ownership bound) Map.Poly.empty monomorphic
        |> fun env -> fst (Rtype.let_type_poly
             (Rtype.Env.look_up_exn env (Ident.Tvar binding))) in
      check "alias guard accepts actual independent bounds"
        (Set.equal (apply before added_constraints) expected_generic);
      let sv = Set.choose_exn expected_generic in
      let overlap = Formula.mk_atom (Atom.mk_pvar_app
        (Ident.Pvar "alias_rank_overlap") [ Sort.SVar sv ]
        [ Term.mk_var (Ident.Tvar "alias_rank_argument") (Sort.SVar sv) ]) in
      check "alias guard refuses sibling result rank overlap"
        (Set.is_empty (apply before (Set.add added_constraints overlap)));
      let args, _ = Rtype.args_ret_of_val monotype in
      let overlap = snd (Rtype.pred_of_val (snd (List.hd_exn args))) in
      check "alias guard refuses sibling candidate predicate overlap"
        (Set.is_empty (apply before (Set.add added_constraints overlap)));
      check "alias guard refuses missing preceding binding"
        (Set.is_empty (apply { before with renv = Rtype.Env.remove before.renv origin }
          added_constraints)));
    let penv, _, _ = Rtype.let_pred_poly stored_body in
    check "candidate does not abstract sibling predicates"
      (Set.are_disjoint sibling_pvs (Map.Poly.key_set penv));
    check "sibling extracted bounds stay in enclosing problem" (not (Set.is_empty added_constraints));
    check "retained bounds mention only sibling predicates"
      (Set.for_all added_constraints ~f:(fun phi ->
           Set.is_subset (Formula.pvs_of phi) ~of_:sibling_pvs));
    check "retained bounds exclude candidate rank and predicates"
      (Set.length expected_generic = 1 && Set.for_all added_constraints
        ~f:(Cgen.prefix_constraint_independent (Set.choose_exn expected_generic)
          (Rtype.pvs_of_val monotype)));
    (try
       let problems = Cgen.top_level_aux ~config:rcaml_config.cgen_config after remaining in
       check "one actual caller assertion" (List.length problems = 1);
       List.iter problems ~f:(function
         | _, RCaml.Problem.PAssertion (_, _, pcsp, _) ->
             let formulas = PCSP.Problem.old_formulas_of pcsp in
             let active = PCSP.Problem.senv_of pcsp in
             let active_adm = Map.Poly.filteri (PCSP.Problem.kind_map_of pcsp)
               ~f:(fun ~key ~data -> Map.Poly.mem active key && Poly.(data = Kind.Adm Kind.Adm_expectation)) in
             (* Clause conversion freshens universally scoped variables. For
                these one-variable Int fixtures compare the complete disjunction
                after an injective variable rename, retaining every atom/sign. *)
             let same_sibling_clause expected actual =
               match Set.to_list (Formula.term_sort_env_of expected),
                     Set.to_list (Formula.term_sort_env_of actual) with
               | [ (x, T_int.SInt) ], [ (y, T_int.SInt) ] ->
                   let actual = Formula.rename (Map.Poly.singleton y x) actual in
                   Set.equal (Formula.disjuncts_of expected)
                     (Formula.disjuncts_of actual)
               | _ -> false
             in
             check "bound comparator rejects a dropped disjunct"
               (Set.exists added_constraints ~f:(fun expected ->
                    let disjuncts = Set.to_list (Formula.disjuncts_of expected) in
                    match disjuncts with
                    | _ :: rest ->
                        not (same_sibling_clause expected (Formula.or_of rest))
                    | _ -> false));
             Set.iter added_constraints ~f:(fun expected ->
                 printf "sibling_bound_expected=%s\n" (Formula.str_of expected));
             Set.iter formulas ~f:(fun actual ->
                 let pvs = Formula.pvs_of actual in
                 if not (Set.is_empty pvs)
                    && Set.is_subset pvs ~of_:sibling_pvs then
                   printf "sibling_bound_actual=%s\n" (Formula.str_of actual));
             check "actual caller retains alpha-equivalent complete sibling bounds"
               (Set.for_all added_constraints ~f:(fun expected ->
                    Set.exists formulas ~f:(same_sibling_clause expected)));
             (* A nonreturning alias's result predicate may be unused after
                conversion. Every predicate of its retained obligation must
                still be declared; do not require unused type predicates. *)
             let required_pvs =
               if check_alias_sibling || check_conditional_sibling then
                 Set.fold added_constraints ~init:Set.Poly.empty
                   ~f:(fun pvs phi -> Set.union pvs (Formula.pvs_of phi))
               else sibling_pvs
             in
             check "required sibling predicates stay declared in actual caller"
               (Set.for_all required_pvs ~f:(fun pv -> Map.Poly.mem active (Ident.pvar_to_tvar pv)));
             check "actual caller has returned admissibility"
               (Map.Poly.existsi active_adm ~f:(fun ~key ~data:_ ->
                    String.is_prefix (Ident.name_of_tvar key) ~prefix:"run"));
             check "returned admissibility guards the real bound clause"
               (Set.exists formulas ~f:(fun phi ->
                    let disjuncts = Formula.disjuncts_of phi in
                    Set.exists disjuncts ~f:(function
                      | Formula.Atom (Atom.App (Predicate.Psym T_real.RLeq,
                          [ _; Term.FunApp (T_real.Real q, [], _) ], _), _) -> Q.equal q Q.one
                      | _ -> false)
                    && Set.exists disjuncts ~f:(function
                      | Formula.UnaryOp (Formula.Not,
                          Formula.Atom (Atom.App (Predicate.Var (pv, _), _, _), _), _) ->
                          let key = Ident.pvar_to_tvar pv in
                          Map.Poly.mem active_adm key
                          && String.is_prefix (Ident.name_of_tvar key) ~prefix:"run"
                      | _ -> false)))
         | _ -> check "actual caller is an assertion" false)
     with exn when not (Common.Timer.is_async exn) ->
       printf "actual_caller_exception=%s\n" (Exn.to_string exn);
       check "actual caller generation completes" false);
    let cases = List.rev !checks in
    let label = if check_alias_sibling then "alias_sibling"
      else if check_conditional_sibling then "conditional_sibling" else "function_sibling" in
    List.iter cases ~f:(fun (name, ok) -> printf "%s %s=%b\n" label name ok);
    let failures = List.count cases ~f:(fun (_, ok) -> not ok) in
    printf "%s_checks=%d failures=%d synthetic_scheme_used=false\n"
      label (List.length cases) failures;
    Stdlib.exit (if failures = 0 then 0 else 1));
  let check_false_group =
    Array.exists (Sys.get_argv ()) ~f:(String.equal "--check-retained-false-group")
  in
  let check_shadow_refusal =
    Array.exists (Sys.get_argv ()) ~f:(String.equal "--check-shadow-refusal")
  in
  let check_retained_shadow =
    Array.exists (Sys.get_argv ()) ~f:(String.equal "--check-retained-shadow-group")
  in
  if check_false_group || check_shadow_refusal || check_retained_shadow then (
    let checks = ref [] in
    let check name ok = checks := (name, ok) :: !checks in
    check "one compiler generic result" (Set.length expected_generic = 1);
    check "weak arguments stay unquantified" (Set.are_disjoint stored weak);
    check "stored scheme has no copied bounds" (Set.is_empty stored_bounds);
    if check_false_group then (
      check "actual stored result matches compiler"
        (Set.equal stored expected_generic);
      check "extracted false bound retained"
        (Set.exists added_constraints ~f:Formula.is_false))
    else (
      (if check_retained_shadow then
         check "actual stored shadow result matches compiler"
           (Set.equal stored expected_generic)
       else
         check "actual shadow remains conservatively unquantified" (Set.is_empty stored));
      check "old scalar prefix constraints retained" (not (Set.is_empty before.constrs)));
    (* Replay the actual environment. No synthetic selective scheme is installed. *)
    (try
    let problems = Cgen.top_level_aux ~config:rcaml_config.cgen_config after remaining in
    check "one actual caller assertion" (List.length problems = 1);
    List.iter problems ~f:(function
      | _, RCaml.Problem.PAssertion (_, _, pcsp, _) ->
          let active = PCSP.Problem.senv_of pcsp in
          let active_adm =
            Map.Poly.filteri (PCSP.Problem.kind_map_of pcsp)
              ~f:(fun ~key ~data -> Map.Poly.mem active key && Poly.(data = Kind.Adm Kind.Adm_expectation))
          in
          check "actual caller has active admissibility" (not (Map.Poly.is_empty active_adm));
          if check_retained_shadow then (
            let formulas = PCSP.Problem.old_formulas_of pcsp in
            check "old scalar marker fact retains value ten"
              (Set.exists formulas ~f:(function
                | Formula.Atom
                    (Atom.App (Predicate.Var (pv, [ T_int.SInt ]),
                       [ Term.FunApp (T_int.Int n, [], _) ], _), _) ->
                    String.equal (Ident.name_of_pvar pv) "marker[:0]"
                    && Z.equal n (Z.of_int 10)
                | _ -> false));
            let adm = Map.Poly.keys active_adm in
            check "both returned and scalar admissibility predicates stay active"
              (List.length adm = 2
               && List.count adm ~f:(fun key ->
                    String.is_prefix (Ident.name_of_tvar key) ~prefix:"run") = 1
               && List.count adm ~f:(fun key ->
                    String.is_prefix (Ident.name_of_tvar key) ~prefix:"#pvar") = 1);
            check "both admissible premises remain in the real bound clause"
              (List.length adm = 2
               && Set.exists formulas ~f:(fun phi ->
                    let disjuncts = Formula.disjuncts_of phi in
                    Set.exists disjuncts ~f:(function
                      | Formula.Atom
                          (Atom.App (Predicate.Psym T_real.RLeq,
                             [ _; Term.FunApp (T_real.Real q, [], _) ], _), _) ->
                          Q.equal q Q.one
                      | _ -> false)
                    && List.for_all adm ~f:(fun key ->
                         Set.exists disjuncts ~f:(function
                           | Formula.UnaryOp
                               (Formula.Not,
                                Formula.Atom
                                  (Atom.App (Predicate.Var (pv, _), _, _), _), _) ->
                               Poly.(pv = Ident.tvar_to_pvar key)
                           | _ -> false)))));
          if check_false_group then
            check "actual caller retains false clause"
              (Set.exists (PCSP.Problem.old_formulas_of pcsp) ~f:Formula.is_false)
      | _ -> check "actual caller is an assertion" false)
    with exn when not (Common.Timer.is_async exn) ->
      printf "actual_caller_exception=%s\n" (Exn.to_string exn);
      check "actual caller generation completes" false);
    let cases = List.rev !checks in
    List.iter cases ~f:(fun (name, ok) -> printf "retained_group %s=%b\n" name ok);
    let failures = List.count cases ~f:(fun (_, ok) -> not ok) in
    printf "retained_group_checks=%d failures=%d synthetic_scheme_used=false\n"
      (List.length cases) failures;
    Stdlib.exit (if failures = 0 then 0 else 1));
  if trace_ownership then (
    List.iter group ~f:(fun vb ->
        match vb.Typedtree.vb_pat.pat_desc with
        | Typedtree.Tpat_var (_, name, _) ->
            let key = Ident.Tvar name.txt in
            let compiler = vars_of_type vb.vb_pat.pat_env vb.vb_pat.pat_type in
            let generic =
              Map.Poly.key_set (Map.Poly.filter compiler ~f:Fn.id)
            in
            let weak =
              Map.Poly.key_set (Map.Poly.filter compiler ~f:(Fn.non Fn.id))
            in
            let ty = Rtype.Env.look_up_exn after.renv key in
            printf
              "ownership_member=%s compiler_generic={%s} compiler_weak={%s} \
               stored_poly={%s} shadows=%b\n"
              name.txt (str_svs generic) (str_svs weak)
              (str_svs (fst (Rtype.let_type_poly ty)))
              (Option.is_some (Rtype.Env.look_up before.renv key));
            printf "ownership_member_type=%s\n"
              (Rtype.str_of_val ~config:rcaml_config.cgen_config ty)
        | _ -> printf "ownership_member=non-variable-pattern\n");
    printf "ownership_trace_only=true\n";
    Stdlib.exit 0);
  let replay scheme =
    let envs =
      {
        after with
        renv = Rtype.Env.set_ty after.renv (Ident.Tvar binding) scheme;
      }
    in
    (* Run before synthetic instantiations mutate recursive-result provenance. *)
    let problems =
      Cgen.top_level_aux ~config:rcaml_config.cgen_config envs remaining
    in
    printf "caller_replay_assertions=%d\n" (List.length problems);
    List.iteri problems ~f:(fun i (info, problem) ->
        match problem with
        | RCaml.Problem.PAssertion (mu, nu, pcsp, _) ->
            let active = PCSP.Problem.senv_of pcsp in
            let kinds = PCSP.Problem.kind_map_of pcsp in
            let active_adm =
              Map.Poly.filteri kinds ~f:(fun ~key ~data ->
                  Map.mem active key && Poly.(data = Kind.Adm Kind.Adm_expectation))
            in
            printf "assertion=%d info=%s mu=%d nu=%d active_adm={%s}\n%s\n" i
              info (Map.length mu) (Map.length nu)
              (String.concat ~sep:","
                 (List.map (Map.keys active_adm) ~f:Ident.name_of_tvar))
              (PCSP.Problem.str_of pcsp)
        | _ -> failwith "caller replay expects assertion problems");
    Stdlib.exit 0
  in
  if Set.is_empty expected_generic || Set.is_subset expected_generic ~of_:stored
  then (
    printf "selective_candidate=not-needed\n";
    if replay_callers then replay ty)
  else
    let generalized =
      Cgen.generalize ~config:rcaml_config.cgen_config before.renv
        (Map.Poly.singleton (Ident.Tvar binding) ty)
        after.constrs
      |> fun env -> Map.Poly.find_exn env (Ident.Tvar binding)
    in
    let available, body = Rtype.let_type_poly generalized in
    let _, scheme_constraints, _ = Rtype.let_pred_poly body in
    printf "generalize_available={%s} copied_scheme_constraints=%d\n"
      (str_svs available)
      (Set.length scheme_constraints);
    let selective =
      Rtype.mk_type_poly ~config:rcaml_config.cgen_config expected_generic
        (Rtype.pure_comp_of_val ~config:rcaml_config.cgen_config body)
    in
    let bound, _ = Rtype.let_type_poly selective in
    if not (Set.are_disjoint bound weak) then
      failwith "candidate generalized a weak variable";
    printf "selective_candidate_poly={%s} weak_variables_preserved=true\n"
      (str_svs bound);
    printf "selective_candidate_type=%s\n"
      (Rtype.str_of_val ~config:rcaml_config.cgen_config selective);
    if replay_callers then replay selective;
    let binding_id =
      match vb.vb_pat.pat_desc with
      | Typedtree.Tpat_var (id, _, _) -> id
      | _ -> failwith "expected a variable binding"
    in
    let uses = ref [] in
    let iterator =
      {
        Tast_iterator.default_iterator with
        expr =
          (fun self expr ->
            (match expr.Typedtree.exp_desc with
            | Typedtree.Texp_ident (Path.Pident id, _, _)
              when CompilerIdent.same id binding_id ->
                uses := expr :: !uses
            | _ -> ());
            Tast_iterator.default_iterator.expr self expr);
      }
    in
    iterator.structure iterator typed;
    List.iteri (List.rev !uses) ~f:(fun i expr ->
        let target = Cgen.MBcgen.sort_of_expr after.dtenv expr in
        let stored_outcome =
          try
            ignore
              (Rtype.instantiate_val
                 ~print:(fun _ -> ())
                 ~config:rcaml_config.cgen_config [] after.kind_map
                 (Map.Poly.empty, Map.Poly.empty)
                 (ty, target));
            "accepted"
          with Failure msg -> "refused:" ^ msg
        in
        let instantiated, constrs, kinds =
          Rtype.instantiate_val
            ~print:(fun _ -> ())
            ~config:rcaml_config.cgen_config [] after.kind_map
            (Map.Poly.empty, Map.Poly.empty)
            (selective, target)
        in
        let kinds =
          Cgen.adm_kinds_at_instance after.mode ~xty0:selective
            ~xty:instantiated kinds
        in
        if
          not
            (Set.is_subset weak
               ~of_:(Term.svs_of_sort (Rtype.sort_of_val instantiated)))
        then failwith "instance lost a weak variable";
        printf
          "use=%d target=%s stored_instance=%s selective_instance=accepted \
           constraints=%d kinds=%d weak_variables_preserved=true\n"
          i (Term.str_of_sort target) stored_outcome (Set.length constrs)
          (Map.length kinds));
    let args, _ = Rtype.args_ret_of_val (Rtype.mono_type_of_val ty) in
    let real_target =
      Sort.mk_fun
        (List.map args ~f:(fun (_, arg) -> Rtype.sort_of_val arg)
        @ [ T_real.SReal ])
    in
    let real, _, kinds =
      Rtype.instantiate_val
        ~print:(fun _ -> ())
        ~config:rcaml_config.cgen_config [] after.kind_map
        (Map.Poly.empty, Map.Poly.empty)
        (selective, real_target)
    in
    let kinds =
      Cgen.adm_kinds_at_instance after.mode ~xty0:selective ~xty:real kinds
    in
    let result = Rtype.ret_of_val (Rtype.mono_type_of_val real) in
    let result_pvars = Rtype.pred_sort_env_of_val result in
    let adm =
      Set.exists result_pvars ~f:(fun (p, _) ->
          Poly.(
            Map.Poly.find kinds (Ident.pvar_to_tvar p) = Some (Kind.Adm Kind.Adm_expectation)))
    in
    printf "real_instance_result_has_adm=%b result_predicates=%d\n" adm
      (Set.length result_pvars)
