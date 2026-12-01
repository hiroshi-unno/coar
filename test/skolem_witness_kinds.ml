(* A witness's result sort determines its function kind, independently of arity. *)
open Core
open Ast
open Ast.LogicOld

module Q = MuCLP.Qelim.Make (struct
  let config =
    MuCLP.Qelim.Config.
      {
        elimination = MuCLP.Qelim.SkolemFun;
        share_witnesses = No_witness_sharing;
        bool_witness = false;
        keep_pure_exists = false;
        verbose = false;
      }
end)

let passed = ref 0
let failed = ref 0

let check name condition =
  if condition then incr passed
  else (
    incr failed;
    eprintf "FAIL %s\n" name)

let tv name = Ident.Tvar name
let prefix = "witness_kind_"

let encode bounds params body =
  Q.encode_exists_skolem_fun prefix params []
    (Map.Poly.empty, Map.Poly.empty)
    (Formula.mk_exists bounds body)

let witness_name x = Ident.Tvar ("#skolem_" ^ prefix ^ Ident.name_of_tvar x)

let assert_witness name params bound kind =
  let x, sort = bound in
  let body =
    Formula.mk_atom
      (Atom.mk_pvar_app (Ident.Pvar "WitnessBody") [ sort ]
         [ Term.mk_var x sort ])
  in
  let defs, result, (senv, kinds) = encode [ bound ] params body in
  let witness = witness_name x in
  check (name ^ ": no predicate definitions") (List.is_empty defs);
  check
    (name ^ ": original variable eliminated")
    (not (Set.mem (Formula.tvs_of result) x));
  check (name ^ ": result kind")
    (Option.value_map
       (Map.Poly.find kinds witness)
       ~default:false ~f:(Kind.equal kind));
  check
    (name ^ ": declared signature")
    (Option.value_map (Map.Poly.find senv witness) ~default:false
       ~f:(fun actual ->
         Poly.equal actual
           (Logic.Sort.mk_fun
              (List.map
                 (List.map params ~f:snd @ [ sort ])
                 ~f:Logic.ExtTerm.of_old_sort))))

let check_mixed_and_unused () =
  let i, r, b, unused =
    (tv "mixed_i", tv "mixed_r", tv "mixed_b", tv "unused")
  in
  let bounds =
    [
      (i, T_int.SInt);
      (r, T_real.SReal);
      (b, T_bool.SBool);
      (unused, T_real.SReal);
    ]
  in
  let sorts = [ T_int.SInt; T_real.SReal; T_bool.SBool ] in
  let body =
    Formula.mk_atom
      (Atom.mk_pvar_app (Ident.Pvar "MixedWitnessBody") sorts
         [
           Term.mk_var i T_int.SInt;
           Term.mk_var r T_real.SReal;
           Term.mk_var b T_bool.SBool;
         ])
  in
  let _, result, (senv, kinds) = encode bounds [] body in
  check "mixed: only numeric witnesses registered" (Map.length senv = 2);
  check "mixed: Int kind"
    (Kind.equal (Map.Poly.find_exn kinds (witness_name i)) Kind.IntFun);
  check "mixed: Real kind"
    (Kind.equal (Map.Poly.find_exn kinds (witness_name r)) Kind.RealFun);
  check "mixed: unused Real binder creates no witness"
    (not (Map.Poly.mem senv (witness_name unused)));
  check "mixed: Bool binder creates no witness"
    (not (Map.Poly.mem senv (witness_name b)));
  check "mixed: all original binders eliminated"
    (Set.is_empty
       (Set.inter (Formula.tvs_of result)
          (Set.Poly.of_list [ i; r; b; unused ])));
  let _, result, (senv, kinds) =
    encode [ (unused, T_real.SReal) ] [] (Formula.mk_true ())
  in
  check "unused-only: no function declarations"
    (Map.is_empty senv && Map.is_empty kinds);
  check "unused-only: body preserved" (Poly.equal result (Formula.mk_true ()))

let check_problem_factory name args result_sort expected_kind =
  let saved_dt = get_dtenv () and saved_fn = get_fenv () in
  Fun.protect
    ~finally:(fun () ->
      set_dtenv saved_dt;
      set_fenv saved_fn)
    (fun () ->
      let p = Ident.Pvar "FactoryWitnessBody" in
      let x = tv "factory_x" in
      let sorts = result_sort :: List.map args ~f:snd in
      let predicate_sort =
        Logic.Sort.mk_fun
          (List.map (sorts @ [ T_bool.SBool ]) ~f:Logic.ExtTerm.of_old_sort)
      in
      let env : SMT.Problem.envs =
        {
          decl_reading = Synthesize;
          uni_sort = Set.Poly.empty;
          uni_senv = Map.Poly.empty;
          exi_senv =
            Map.Poly.singleton (Ident.pvar_to_tvar p)
              (Logic.ExtTerm.to_old_sort predicate_sort);
          dep_map = Map.Poly.empty;
          kind_map = Map.Poly.empty;
          fenv = Map.Poly.empty;
          dtenv = DTEnv.mk_empty ();
          lifted_universals = Map.Poly.empty;
          candidates = Map.Poly.empty;
        }
      in
      let body =
        Formula.mk_atom
          (Atom.mk_pvar_app p sorts
             (Term.mk_var x result_sort :: Term.of_sort_env args))
      in
      let pcsp =
        PCSP.Problem.make [ Formula.mk_exists [ (x, result_sort) ] body ] env
      in
      let functions =
        Map.Poly.filter (PCSP.Problem.kind_map_of pcsp) ~f:(fun kind ->
            Kind.is_int_fun kind || Kind.is_real_fun kind)
      in
      check (name ^ ": one function witness") (Map.length functions = 1);
      check (name ^ ": result kind")
        (List.for_all (Map.data functions) ~f:(Kind.equal expected_kind)
        && not (Map.is_empty functions));
      check
        (name ^ ": declared signature")
        (List.for_all (Map.keys functions) ~f:(fun key ->
             Poly.equal
               (Map.Poly.find_exn (PCSP.Problem.senv_of pcsp) key)
               (Logic.Sort.mk_fun
                  (List.map
                     (List.map args ~f:snd @ [ result_sort ])
                     ~f:Logic.ExtTerm.of_old_sort)))
        && not (Map.is_empty functions)))

(* Quantified Boolean variables also have a nullary predicate representation.
   Enumerating the two values is the oracle here; an open output cannot stand
   for either closed quantified query. *)
let check_boolean_alias_bounds () =
  let module S = MuCLP.Qelim.Make (struct
    let config =
      MuCLP.Qelim.Config.
        {
          elimination = SkolemPred;
          share_witnesses = No_witness_sharing;
          bool_witness = false;
          keep_pure_exists = false;
          verbose = false;
        }
  end) in
  let b = tv "alias_b" in
  let alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar "alias_b") [] []) in
  let bounds = [ (b, T_bool.SBool) ] in
  let unknowns = (Map.Poly.empty, Map.Poly.empty) in
  let values = [ false; true ] in
  check "old term-only filter loses the bound alias"
    (Set.is_empty (Formula.tvs_of alias));
  check "finite existential oracle is true" (List.exists values ~f:Fn.id);
  check "finite universal oracle is false" (not (List.for_all values ~f:Fn.id));
  check "old open alias disagrees with existential oracle at false"
    (not (Bool.equal false (List.exists values ~f:Fn.id)));
  check "old open alias disagrees with universal oracle at true"
    (not (Bool.equal true (List.for_all values ~f:Fn.id)));
  let existential_encoders =
    [
      ("function", Q.encode_exists_skolem_fun);
      ("predicate", S.encode_exists_skolem_pred);
    ]
  in
  List.iter existential_encoders ~f:(fun (name, encoder) ->
      List.iter
        [ ("positive", alias); ("negative", Formula.mk_neg alias) ]
        ~f:(fun (polarity, body) ->
          let _, result, (senv, kinds) =
            encoder "bool_alias_" [] [] unknowns (Formula.mk_exists bounds body)
          in
          check
            (name ^ " " ^ polarity ^ ": existential oracle is true")
            (Formula.is_true result);
          check
            (name ^ " " ^ polarity ^ ": no free Boolean alias")
            (Set.is_empty (Formula.pvs_of result));
          check
            (name ^ " " ^ polarity ^ ": no synthetic witness")
            (Map.is_empty senv && Map.is_empty kinds)));
  List.iter
    [ ("positive", alias); ("negative", Formula.mk_neg alias) ]
    ~f:(fun (polarity, body) ->
      let _, result, _, _ =
        S.encode_exists ~conv_forall:true "bool_alias_" [] [] unknowns
          (Formula.mk_forall bounds body)
      in
      check (polarity ^ ": universal oracle is false") (Formula.is_false result);
      check
        (polarity ^ ": universal output has no free Boolean alias")
        (Set.is_empty (Formula.pvs_of result)));
  let relation =
    Formula.mk_atom
      (Atom.mk_pvar_app (Ident.Pvar "alias_b") [ T_int.SInt ] [ T_int.zero () ])
  in
  List.iter existential_encoders ~f:(fun (name, encoder) ->
      let _, result, _ =
        encoder "bool_alias_" [] [] unknowns (Formula.mk_exists bounds relation)
      in
      check
        (name ^ ": independent positive-arity predicate is preserved")
        (Poly.equal result relation))

(* Generated witness names belong to the encoding, never to an input scalar
   or to another independently quantified occurrence. *)
let check_generated_witness_names () =
  let x = tv "prefix_x" and outer = tv "#exists_prefix_x" in
  let body =
    Formula.neq (Term.mk_var x T_bool.SBool) (Term.mk_var outer T_bool.SBool)
  in
  let renamed, result =
    Q.add_prefix_to_tvars "#exists_" [ (x, T_bool.SBool) ] body
  in
  let renamed_x = fst (List.hd_exn renamed) in
  check "prefix: existential Bool oracle has a witness at either outer value"
    (List.for_all [ false; true ] ~f:(fun outer ->
         List.exists [ false; true ] ~f:(fun x -> not (Bool.equal x outer))));
  check "prefix: fresh parameter differs from outer"
    (not (Poly.equal renamed_x outer));
  let eval x_value outer_value =
    Evaluator.simplify
      (Formula.subst
         (Map.Poly.of_alist_exn
            [
              ( renamed_x,
                if x_value then T_bool.mk_true () else T_bool.mk_false () );
              ( outer,
                if outer_value then T_bool.mk_true () else T_bool.mk_false () );
            ])
         result)
  in
  if not (Poly.equal renamed_x outer) then
    check "prefix: renamed formula retains both Boolean witnesses"
      (List.for_all [ false; true ] ~f:(fun outer ->
           List.exists [ false; true ] ~f:(fun x ->
               Formula.is_true (eval x outer))))
  else check "prefix: renamed formula retains both Boolean witnesses" false;
  let module S = MuCLP.Qelim.Make (struct
    let config =
      MuCLP.Qelim.Config.
        {
          elimination = SkolemPred;
          share_witnesses = No_witness_sharing;
          bool_witness = false;
          keep_pure_exists = false;
          verbose = false;
        }
  end) in
  let arithmetic_body =
    Formula.neq (Term.mk_var x T_int.SInt) (Term.mk_var outer T_int.SInt)
  in
  let _, encoded, _ =
    S.encode_exists_skolem_pred "prefix_integration_"
      [ (outer, T_int.SInt) ]
      []
      (Map.Poly.empty, Map.Poly.empty)
      (Formula.mk_exists [ (x, T_int.SInt) ] arithmetic_body)
  in
  check "SkolemPred: outer parameter remains free after inner encoding"
    (Set.mem (Formula.tvs_of encoded) outer);
  check "SkolemPred: original inner parameter is removed"
    (not (Set.mem (Formula.tvs_of encoded) x));
  let reserved = tv "#exists_unused" in
  let renamed, _ =
    Q.add_prefix_to_tvars_reserved ~reserved:[ reserved ] "#exists_"
      [ (tv "unused", T_int.SInt) ]
      (Formula.mk_true ())
  in
  check "prefix: unused surrounding parameter is reserved"
    (not (Poly.equal (fst (List.hd_exn renamed)) reserved));
  let prefix = "sibling_" and x = tv "x" in
  let exists n =
    Formula.mk_exists
      [ (x, T_int.SInt) ]
      (Formula.eq (Term.mk_var x T_int.SInt) (T_int.mk_int (Z.of_int n)))
  in
  let input = Formula.mk_and (exists 0) (exists 1) in
  let _, result, _, (senv, _) =
    Q.encode_exists prefix [] [] (Map.Poly.empty, Map.Poly.empty) input
  in
  let first = tv "#skolem_sibling_x" and second = tv "#skolem_sibling_x_1" in
  check "siblings: two independent witness declarations" (Map.length senv = 2);
  check "siblings: separate witnesses satisfy the transformed conjunction"
    (Formula.is_true
       (Evaluator.simplify
          (Formula.subst_funcs
             (Map.Poly.of_alist_exn
                [ (first, ([], T_int.zero ())); (second, ([], T_int.one ())) ])
             result)));
  check "siblings: shared-witness mutant is false for both oracle values"
    (List.for_all [ 0; 1 ] ~f:(fun k -> not (k = 0 && k = 1)));
  let independent = tv "#skolem_sibling_x" in
  let free_sibling =
    Formula.eq (Term.mk_var independent T_int.SInt) (T_int.one ())
  in
  let _, result, _, (senv, _) =
    Q.encode_exists prefix [] []
      (Map.Poly.empty, Map.Poly.empty)
      (Formula.mk_and (exists 0) free_sibling)
  in
  check "later sibling: input scalar is not registered as a witness"
    (not (Map.Poly.mem senv independent));
  check "later sibling: independent scalar and witness satisfy result"
    (Formula.is_true
       (Evaluator.simplify
          (Formula.subst
             (Map.Poly.singleton independent (T_int.one ()))
             (Formula.subst_funcs
                (Map.Poly.singleton second ([], T_int.zero ()))
                result))));
  let _, result, (senv, _) =
    Q.encode_exists_skolem_fun prefix []
      [ Ident.tvar_to_pvar first ]
      (Map.Poly.empty, Map.Poly.empty)
      (exists 0)
  in
  check "unused bound predicate: preferred witness name stays unoccupied"
    (not (Map.Poly.mem senv first));
  check "unused bound predicate: renamed witness still satisfies body"
    (Formula.is_true
       (Evaluator.simplify
          (Formula.subst_funcs
             (Map.Poly.singleton second ([], T_int.zero ()))
             result)))

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") then (
    check_boolean_alias_bounds ();
    check_generated_witness_names ();
    printf "skolem Boolean scope: %d ok, %d failed\n" !passed !failed;
    exit (if !failed = 0 then 0 else 1));
  assert_witness "nullary Int" [] (tv "i", T_int.SInt) Kind.IntFun;
  assert_witness "nullary Real" [] (tv "r", T_real.SReal) Kind.RealFun;
  assert_witness "Real argument, Int result"
    [ (tv "a", T_real.SReal) ]
    (tv "i", T_int.SInt)
    Kind.IntFun;
  assert_witness "Int argument, Real result"
    [ (tv "a", T_int.SInt) ]
    (tv "r", T_real.SReal)
    Kind.RealFun;
  check_mixed_and_unused ();
  check_boolean_alias_bounds ();
  check_generated_witness_names ();
  check_problem_factory "factory nullary Int" [] T_int.SInt Kind.IntFun;
  check_problem_factory "factory nullary Real" [] T_real.SReal Kind.RealFun;
  check_problem_factory "factory Real argument, Int result"
    [ (tv "factory_a", T_real.SReal) ]
    T_int.SInt Kind.IntFun;
  check_problem_factory "factory Int argument, Real result"
    [ (tv "factory_a", T_int.SInt) ]
    T_real.SReal Kind.RealFun;
  printf "skolem_witness_kinds: %d ok, %d failed\n" !passed !failed;
  if !failed <> 0 then exit 1
