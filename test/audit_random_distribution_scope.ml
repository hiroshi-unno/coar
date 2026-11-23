(* Distribution parameters have outer scope, independently of draw names. *)
open Core
open Ast
open Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check label condition =
  if condition then incr passed
  else (
    incr failed;
    eprintf "FAIL: %s\n%!" label)

let x = Ident.Tvar "distribution_outer_x"
let y = Ident.Tvar "distribution_draw_y"
let vars xs = Set.Poly.of_list xs

let () =
  List.iter
    [
      ("Uniform", Rand.mk_uniform, T_real.SReal);
      ("Gauss", Rand.mk_gauss, T_real.SReal);
      ("IntUniform", Rand.mk_int_uniform, T_int.SInt);
    ]
    ~f:(fun (name, make, sort) ->
      let xt = Term.mk_var x sort and yt = Term.mk_var y sort in
      let body = Formula.eq yt yt in
      let dist = make xt xt in
      let phi = Formula.mk_random dist [ (y, sort) ] body in
      let scope = Formula.mk_random dist [ (x, sort) ] (Formula.eq xt xt) in
      let c label = check (name ^ ": " ^ label) in
      let rewritten =
        Formula.map_term phi ~f:(fun t -> if Stdlib.(t = xt) then yt else t)
      in
      c "full term mapper enters distribution"
        (match rewritten with
        | Formula.Bind (Formula.Random d, _, _, _) ->
            List.for_all (Rand.terms_of d) ~f:(fun t -> Stdlib.(t = yt))
        | _ -> false);
      c "binder-aware term mapper leaves bound formula intact"
        Stdlib.(Formula.map_term_no_binders ~f:(fun _ -> yt) phi = phi);

      c "distribution variable remains free"
        (Set.equal (Formula.tvs_of phi) (vars [ x ]));
      c "draw does not bind its own distribution"
        (Set.equal (Formula.tvs_of scope) (vars [ x ]));
      c "free variable definition agrees"
        (Set.equal (Formula.fvs_of phi) (vars [ x ]));
      c "distribution prevents ground classification"
        (not (Formula.is_ground phi));
      c "distribution rank retained"
        (Set.equal (Formula.term_sort_env_of phi) (vars [ (x, sort) ]));
      c "rank retains outer shadow"
        (Set.equal (Formula.term_sort_env_of scope) (vars [ (x, sort) ]));
      c "outer bvs respected"
        (Set.is_empty (Formula.term_sort_env_of ~bvs:(vars [ x ]) phi));
      c "path expressions include outer variable"
        (Set.mem (Formula.pathexps_of phi) xt);
      c "term inventory includes distribution"
        (Set.mem (Formula.terms_of phi) xt);
      c "filtered inventory includes distribution"
        (Set.mem (Formula.filtered_terms_of ~f:(fun _ -> true) phi) xt);
      c "filtered inventory does not remove outer shadow"
        (Set.mem (Formula.filtered_terms_of ~f:(fun _ -> true) scope) xt);
      List.iter [ Formula.mk_forall; Formula.mk_exists ] ~f:(fun bind ->
          let closed = bind [ (x, sort) ] phi in
          c "outer quantifier closes distribution"
            (Set.is_empty (Formula.tvs_of closed));
          c "needed outer quantifier retained"
            (match Formula.elim_redundant_quantifiers closed with
            | Formula.Bind (_, [ (v, _) ], _, _) -> Stdlib.(v = x)
            | _ -> false));
      let fn = Ident.Tvar ("distribution_fn_" ^ name) in
      let app = Term.mk_fvar_app fn [ sort ] sort [ xt ] in
      let app_phi = Formula.mk_random (make app app) [ (y, sort) ] body in
      c "function applications in support retained"
        (Set.mem (Formula.fvar_apps_of app_phi) app);
      c "function symbols in support retained"
        (Set.is_subset (Term.funsyms_of app) ~of_:(Formula.funsyms_of app_phi));
      c "bodyless random still mentions distribution"
        (Set.equal
           (Formula.tvs_of
              (Formula.mk_random dist [ (y, sort) ] (Formula.mk_true ())))
           (vars [ x ])));
  let p = Ident.Pvar "distribution_predicate" in
  let pred = Formula.mk_atom (Atom.mk_pvar_app p [] []) in
  let condition = T_bool.of_formula pred in
  let choose = Ident.Tvar "distribution_choose" in
  let zero = T_real.mk_real Q.zero in
  let payload =
    Term.mk_fvar_app choose
      [ T_bool.SBool; T_real.SReal ]
      T_real.SReal [ condition; zero ]
  in
  let phi =
    Formula.mk_random
      (Rand.mk_uniform payload zero)
      [ (y, T_real.SReal) ]
      (Formula.mk_true ())
  in
  check "predicate variables inside distribution"
    (Set.mem (Formula.pvs_of phi) p);
  check "predicate ranks inside distribution"
    (Set.is_subset
       (Term.pred_sort_env_of payload)
       ~of_:(Formula.pred_sort_env_of phi));
  check "predicate symbols inside distribution"
    (Set.is_subset (Term.predsyms_of payload) ~of_:(Formula.predsyms_of phi));
  let svar = Ident.Svar "distribution_parameter_sort" in
  let unresolved = Term.mk_var x (Sort.SVar svar) in
  let phi =
    Formula.mk_random
      (Rand.mk_uniform unresolved unresolved)
      [ (y, T_real.SReal) ]
      (Formula.mk_true ())
  in
  check "pre-inference distribution sort variables"
    (Set.mem (Formula.svs_of phi) svar);
  let renamed_p = Ident.Pvar "distribution_predicate_copy" in
  List.iter
    [
      ("Uniform", Rand.mk_uniform, T_real.SReal);
      ("Gauss", Rand.mk_gauss, T_real.SReal);
      ("IntUniform", Rand.mk_int_uniform, T_int.SInt);
    ]
    ~f:(fun (name, make, sort) ->
      let number n =
        match sort with
        | T_int.SInt -> T_int.mk_int (Z.of_int n)
        | _ -> T_real.mk_real (Q.of_int n)
      in
      let parameter = T_bool.mk_if_then_else condition (number 0) (number 1) in
      let bound =
        Formula.mk_random
          (make parameter (number 2))
          [ (y, sort) ]
          (Formula.mk_true ())
      in
      let expected = Set.Poly.singleton renamed_p in
      check
        (name ^ ": predicate renaming enters distribution")
        (Set.equal
           (Formula.pvs_of
              (Formula.rename_pvars (Map.Poly.singleton p renamed_p) bound))
           expected);
      check
        (name ^ ": sorted predicate renaming enters distribution")
        (Set.equal
           (Formula.pvs_of
              (Formula.rename_sorted_pvars
                 (Map.Poly.singleton (Ident.name_of_pvar p, []) renamed_p)
                 bound))
           expected);
      check
        (name ^ ": predicate substitution enters distribution")
        (Set.is_empty
           (Formula.pvs_of
              (Formula.subst_preds
                 (Map.Poly.singleton p ([], Formula.mk_true ()))
                 bound)));
      let fn = Ident.Tvar ("substituted_distribution_fn_" ^ name) in
      let app = Term.mk_fvar_app fn [] sort [] in
      let with_function =
        Formula.mk_random
          (make app (number 2))
          [ (y, sort) ]
          (Formula.mk_true ())
      in
      check
        (name ^ ": function substitution enters distribution")
        (Set.is_empty
           (Formula.fvar_apps_of
              (Formula.subst_funcs
                 (Map.Poly.singleton fn ([], number 0))
                 with_function)));
      let draw = Term.mk_var y sort in
      let shadowed =
        Formula.mk_random
          (make draw (number 2))
          [ (y, sort) ]
          (Formula.eq draw (number 1))
      in
      check
        (name ^ ": function substitution respects distribution/body scopes")
        (match
           Formula.subst_funcs (Map.Poly.singleton y ([], number 0)) shadowed
         with
        | Formula.Bind (Formula.Random rand, _, body, _) ->
            Set.is_empty (Term.tvs_of (List.hd_exn (Rand.terms_of rand)))
            && Set.mem (Formula.tvs_of body) y
        | _ -> false);
      let with_outer_let =
        Formula.mk_let_formula x sort (number 0)
          (Formula.mk_random
             (make (Term.mk_var x sort) (number 2))
             [ (x, sort) ]
             (Formula.eq (Term.mk_var x sort) (number 1)))
      in
      check
        (name ^ ": let renaming preserves closure across shadowing draw")
        (Set.is_empty
           (Formula.tvs_of (Formula.alpha_rename_let with_outer_let)));
      check
        (name ^ ": let elimination preserves closure across shadowing draw")
        (Set.is_empty (Formula.tvs_of (Formula.elim_let with_outer_let)));
      let unknown = Ident.Tvar ("distribution_unknown_" ^ name) in
      let with_unknown_let =
        Formula.mk_let_formula x sort (Term.mk_var unknown sort)
          (Formula.mk_random
             (make (Term.mk_var x sort) (number 2))
             [ (x, sort) ]
             (Formula.eq (Term.mk_var x sort) (number 1)))
      in
      check
        (name ^ ": unknown let elimination preserves free unknown")
        (Set.equal (vars [ unknown ])
           (Formula.tvs_of
              (Formula.elim_let_with_unknowns (vars [ unknown ])
                 with_unknown_let)));
      let incomplete = Term.mk_var x (Sort.SVar svar) in
      let incomplete_formula =
        Formula.mk_forall
          [ (x, sort) ]
          (Formula.mk_random
             (make incomplete (number 2))
             [ (y, sort) ]
             (Formula.eq (Term.mk_var y sort) incomplete))
      in
      check
        (name ^ ": term sort completion enters distribution")
        (Set.is_empty
           (Formula.svs_of
              (Formula.complete_tsort Map.Poly.empty incomplete_formula))));
  List.iter
    [
      ("Uniform", Rand.mk_uniform, T_real.SReal);
      ("Gauss", Rand.mk_gauss, T_real.SReal);
      ("IntUniform", Rand.mk_int_uniform, T_int.SInt);
    ]
    ~f:(fun (name, make, sort) ->
      let number n =
        match sort with
        | T_int.SInt -> T_int.mk_int (Z.of_int n)
        | _ -> T_real.mk_real (Q.of_int n)
      in
      let local = Term.mk_let_term x sort (number 0) (Term.mk_var x sort) in
      let phi =
        Formula.mk_random
          (make local (number 2))
          [ (y, sort) ]
          (Formula.mk_true ())
      in
      check
        (name ^ ": is_let_free sees distribution-local let")
        (not (Formula.is_let_free phi));
      check
        (name ^ ": has_no_let sees distribution-local let")
        (not (Formula.has_no_let phi));
      let fn = Ident.Tvar ("distribution_quantified_fn_" ^ name) in
      let quantified =
        Formula.mk_bind Formula.Exists
          [ (fn, Sort.mk_arrow sort sort) ]
          (Formula.mk_true ())
      in
      let parameter =
        T_bool.mk_if_then_else
          (T_bool.of_formula quantified)
          (number 0) (number 1)
      in
      check
        (name ^ ": function quantifier classifier sees distribution")
        (not
           (Formula.is_fun_quantifier_free
              (Formula.mk_random
                 (make parameter (number 2))
                 [ (y, sort) ]
                 (Formula.mk_true ()))));
      let eliminated = Formula.elim_let phi in
      check
        (name ^ ": eliminated distribution is let-free")
        (Formula.is_let_free eliminated && Formula.has_no_let eliminated));
  List.iter [ Formula.Forall; Formula.Exists ] ~f:(fun outer ->
      List.iter [ Formula.Forall; Formula.Exists ] ~f:(fun inner ->
          let fn = Ident.Tvar "nested_quantified_function" in
          let nested =
            Formula.mk_bind outer
              [ (x, T_int.SInt) ]
              (Formula.mk_bind inner
                 [ (fn, Sort.mk_arrow T_int.SInt T_int.SInt) ]
                 (Formula.mk_true ()))
          in
          check "scalar binder preserves nested function-quantifier rejection"
            (not (Formula.is_fun_quantifier_free nested)));
      check "scalar quantification remains function-quantifier-free"
        (Formula.is_fun_quantifier_free
           (Formula.mk_bind outer [ (x, T_int.SInt) ] (Formula.mk_true ()))));
  printf "audit_random_distribution_scope: %d ok, %d failed\n%!" !passed !failed;
  if !failed <> 0 then exit 1
