(* Function substitution preserves the free variables of replacement bodies
   and respects the term binders it traverses. Native integer/array validity
   checks distinguish capture from harmless changes of bound names. *)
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

let int = T_int.SInt
let x = Ident.Tvar "function_substitution_x"
let y = Ident.Tvar "function_substitution_y"
let z = Ident.Tvar "function_substitution_z"
let f = Ident.Tvar "function_substitution_f"
let var name = Term.mk_var name int
let zero = T_int.mk_int Z.zero
let one = T_int.mk_int Z.one
let app arg = Term.mk_fvar_app f [ int ] int [ arg ]

let substitution =
  Map.Poly.singleton f ([ (x, int) ], T_int.mk_add (var x) (var y))

let validity phi =
  Z3Smt.Z3interface.check_valid ~timeout:(Some 1000) ~fresh_solver:true ~id:None
    Map.Poly.empty phi

let valid phi = match validity phi with `Valid -> true | _ -> false
let invalid phi = match validity phi with `Invalid _ -> true | _ -> false
let equivalent left right = valid (Formula.mk_iff left right)
let equal_terms left right = valid (Formula.eq left right)

let () =
  let original =
    Formula.mk_forall [ (y, int) ] (Formula.eq (app zero) (var y))
  in
  let actual = Formula.subst_funcs substitution original in
  let expected = Formula.mk_forall [ (z, int) ] (Formula.eq (var y) (var z)) in
  check "quantifier substitution retains the free replacement variable"
    (Set.mem (Formula.tvs_of actual) y);
  check "quantifier substitution agrees with independent capture-free formula"
    (equivalent actual expected);
  check "quantifier capture cannot turn a false universal into a validity"
    (invalid actual);
  check "the captured universal control really is valid"
    (valid (Formula.mk_forall [ (y, int) ] (Formula.eq (var y) (var y))));

  let formula_let =
    Formula.mk_let_formula y int one (Formula.eq (app zero) (var y))
  in
  let actual_let = Formula.subst_funcs substitution formula_let in
  check "formula let preserves the outer replacement value"
    (equivalent actual_let (Formula.eq (var y) one));
  check "formula let result is not spuriously valid" (invalid actual_let);

  let term_let = Term.mk_let_term y int one (app zero) in
  let actual_term = Term.subst_funcs substitution term_let in
  check "term let preserves the outer replacement value"
    (equal_terms actual_term (var y));
  check "term let retains replacement free variable"
    (Set.mem (Term.tvs_of actual_term) y);

  let lambda = T_array.mk_lambda (y, int) int (app zero) in
  let actual_lambda = Term.subst_funcs substitution lambda in
  let expected_lambda = T_array.mk_lambda (z, int) int (var y) in
  check "array lambda does not capture replacement free variable"
    (equal_terms actual_lambda expected_lambda);
  check "array lambda retains replacement free variable"
    (Set.mem (Term.tvs_of actual_lambda) y);

  let identity_lambda = T_array.mk_lambda (y, int) int (var y) in
  let shadowing_map = Map.Poly.singleton y ([], zero) in
  check "array lambda masks a substitution for its bound name"
    (equal_terms
       (Term.subst_funcs shadowing_map identity_lambda)
       identity_lambda);
  check "an unrelated function substitution preserves the identity lambda"
    (equal_terms
       (Term.subst_funcs substitution identity_lambda)
       identity_lambda);
  check "a direct application still substitutes its formal argument"
    (equal_terms
       (Term.subst_funcs substitution (app one))
       (T_int.mk_add one (var y)));
  check "empty function substitution preserves the quantified formula"
    (Poly.equal (Formula.subst_funcs Map.Poly.empty original) original);
  let local_name = Ident.Pvar "function_substitution_local" in
  let mask_body = Formula.eq (var y) one in
  let capture_body = Formula.eq (app zero) (var y) in
  let apply_definition (definition : Formula.t Formula.def) =
    match definition.args with
    | [ (argument, _) ] ->
        Formula.subst (Map.Poly.singleton argument one) definition.body
    | _ -> failwith "expected one local formal"
  in
  let fixpoint body =
    Atom.mk_app
      (Predicate.mk_fix Predicate.Mu local_name [ (y, int) ] body)
      [ one ]
  in
  let fixed_definition atom =
    match atom with
    | Atom.App (Predicate.Fixpoint definition, _, _) -> definition
    | _ -> failwith "expected a local fixpoint"
  in
  let fixed_mask =
    fixed_definition (Atom.subst_funcs shadowing_map (fixpoint mask_body))
  in
  check "fixpoint formal masks the function-substitution domain"
    (valid (apply_definition fixed_mask));
  let fixed_capture =
    fixed_definition (Atom.subst_funcs substitution (fixpoint capture_body))
  in
  check "fixpoint formal does not capture a replacement free variable"
    (equivalent (apply_definition fixed_capture) (Formula.eq (var y) one));
  let local_definition body : Formula.t Formula.def =
    { kind = Predicate.Mu; name = local_name; args = [ (y, int) ]; body }
  in
  let local_formula body =
    Formula.mk_letrec
      [ local_definition body ]
      (Formula.mk_atom (Atom.mk_pvar_app local_name [ int ] [ one ]))
  in
  let letrec_definition phi =
    match phi with
    | Formula.LetRec ([ definition ], _, _) -> definition
    | _ -> failwith "expected one local recursive definition"
  in
  let recursive_mask =
    letrec_definition
      (Formula.subst_funcs shadowing_map (local_formula mask_body))
  in
  check "local recursive formal masks the function-substitution domain"
    (valid (apply_definition recursive_mask));
  let recursive_capture =
    letrec_definition
      (Formula.subst_funcs substitution (local_formula capture_body))
  in
  check "local recursive formal does not capture a replacement free variable"
    (equivalent (apply_definition recursive_capture) (Formula.eq (var y) one));
  let random =
    Formula.mk_random (Rand.mk_int_uniform (var y) one) [ (y, int) ] mask_body
  in
  let random' = Formula.subst_funcs shadowing_map random in
  (match random' with
  | Formula.Bind
      (Formula.Random (Rand.IntUniform (lower, upper)), bounds, body, _) ->
      check "random parameters use the outer function substitution"
        (equal_terms lower zero && equal_terms upper one);
      check "random draw masks substitution only in its body"
        (List.equal
           (fun (a, _) (b, _) -> Ident.tvar_equal a b)
           bounds
           [ (y, int) ]
        && equivalent body mask_body)
  | _ ->
      check "random parameters use the outer function substitution" false;
      check "random draw masks substitution only in its body" false);
  let free_predicate = Ident.Pvar "function_substitution_free_predicate" in
  let bool_function = Ident.Tvar "function_substitution_boolean_function" in
  let free_formula = Formula.mk_atom (Atom.mk_pvar_app free_predicate [] []) in
  let bool_call = Term.mk_fvar_app bool_function [] T_bool.SBool [] in
  let predicate_range =
    Map.Poly.singleton bool_function ([], T_bool.of_formula free_formula)
  in
  let false_definition : Formula.t Formula.def =
    {
      kind = Predicate.Mu;
      name = free_predicate;
      args = [];
      body = Formula.mk_false ();
    }
  in
  let local_capture =
    Formula.mk_letrec [ false_definition ] (Formula.of_bool_term bool_call)
  in
  let local_capture' = Formula.subst_funcs predicate_range local_capture in
  check "local predicate group retains the replacement's free predicate"
    (Set.mem (Formula.pvs_of local_capture') free_predicate);
  let close_local_with_false name phi =
    Formula.subst_preds (Map.Poly.singleton name ([], Formula.mk_false ())) phi
  in
  check "local predicate group does not reinterpret the replacement predicate"
    (match local_capture' with
    | Formula.LetRec ([ definition ], body, _) ->
        equivalent (close_local_with_false definition.name body) free_formula
    | _ -> false);
  let local_fixed =
    Atom.mk_app
      (Predicate.mk_fix Predicate.Mu free_predicate []
         (Formula.of_bool_term bool_call))
      []
  in
  let local_fixed' = Atom.subst_funcs predicate_range local_fixed in
  check "local fixpoint retains the replacement's free predicate"
    (Set.mem (Atom.pvs_of local_fixed') free_predicate);
  check "local fixpoint does not capture the replacement predicate"
    (match local_fixed' with
    | Atom.App (Predicate.Fixpoint definition, _, _) ->
        equivalent
          (close_local_with_false definition.name definition.body)
          free_formula
    | _ -> false);
  let g = Ident.Tvar "function_substitution_simultaneous_g" in
  let g_call = Term.mk_fvar_app g [] int [] in
  let simultaneous =
    Map.Poly.of_alist_exn [ (f, ([], g_call)); (g, ([], zero)) ]
  in
  check "inserted function range is not substituted a second time"
    Stdlib.(
      Term.subst_funcs simultaneous (Term.mk_fvar_app f [] int []) = g_call);
  let inner_shadow = Formula.mk_letrec [ false_definition ] free_formula in
  let renamed_free = Ident.Pvar "function_substitution_renamed_free" in
  let local_shadow_means_false phi =
    match phi with
    | Formula.LetRec ([ definition ], body, _) ->
        equivalent
          (close_local_with_false definition.name body)
          (Formula.mk_false ())
    | _ -> false
  in
  let direct_renamed =
    Formula.rename_pvars
      (Map.Poly.singleton free_predicate renamed_free)
      inner_shadow
  in
  check "predicate renaming respects the scope of a local predicate body"
    (Set.is_empty (Formula.pvs_of direct_renamed)
    && local_shadow_means_false direct_renamed);
  let sorted_renamed =
    Formula.rename_sorted_pvars
      (Map.Poly.singleton (Ident.name_of_pvar free_predicate, []) renamed_free)
      inner_shadow
  in
  check "sorted predicate renaming respects a local predicate body"
    (Set.is_empty (Formula.pvs_of sorted_renamed)
    && local_shadow_means_false sorted_renamed);
  let true_definition = { false_definition with body = Formula.mk_true () } in
  let nested_capture =
    Formula.mk_letrec [ true_definition ]
      (Formula.mk_and (Formula.of_bool_term bool_call) inner_shadow)
  in
  let nested_capture' = Formula.subst_funcs predicate_range nested_capture in
  check "function substitution preserves an inner same-name predicate scope"
    (match nested_capture' with
    | Formula.LetRec (_, Formula.BinaryOp (Formula.And, _, inner, _), _) ->
        local_shadow_means_false inner
    | _ -> false);
  check "function substitution still retains its free predicate beside a shadow"
    (Set.mem (Formula.pvs_of nested_capture') free_predicate);
  let bool_name = Ident.Tvar "function_substitution_bound_bool" in
  let bool_predicate = Ident.tvar_to_pvar bool_name in
  let renamed_bool = Ident.Pvar "function_substitution_free_bool" in
  let bool_atom = Formula.mk_atom (Atom.mk_pvar_app bool_predicate [] []) in
  let untyped_map = Map.Poly.singleton bool_predicate renamed_bool in
  let sorted_map =
    Map.Poly.singleton (Ident.name_of_pvar bool_predicate, []) renamed_bool
  in
  let bound_bool =
    Formula.mk_bind Formula.Exists [ (bool_name, T_bool.SBool) ] bool_atom
  in
  List.iter
    [
      ("untyped", Formula.rename_pvars untyped_map);
      ("sorted", Formula.rename_sorted_pvars sorted_map);
    ]
    ~f:(fun (label, rename) ->
      check
        (label ^ ": existential Boolean binder retains its bound predicate")
        (valid (rename bound_bool));
      let local_bool =
        Formula.mk_let_formula bool_name T_bool.SBool (T_bool.mk_false ())
          bool_atom
      in
      check
        (label ^ ": Boolean formula let retains its bound predicate")
        (equivalent
           (Formula.elim_let (rename local_bool))
           (Formula.mk_false ()));
      check
        (label ^ ": free nullary predicate is still renamed")
        (equivalent (rename bool_atom)
           (Formula.mk_atom (Atom.mk_pvar_app renamed_bool [] [])));
      let integer_binder =
        Formula.mk_bind Formula.Exists [ (bool_name, int) ] bool_atom
      in
      check
        (label ^ ": an integer binder does not mask a predicate rename")
        (match rename integer_binder with
        | Formula.Bind
            (_, _, Formula.Atom (Atom.App (Predicate.Var (p, []), [], _), _), _)
          ->
            Ident.pvar_equal p renamed_bool
        | _ -> false));
  let bool_term_let =
    Term.mk_let_term bool_name T_bool.SBool (T_bool.mk_false ())
      (T_bool.of_formula bool_atom)
  in
  check "untyped: Boolean term let retains its bound predicate"
    (equal_terms
       (Term.rename_pvars untyped_map bool_term_let)
       (T_bool.mk_false ()));
  check "sorted: Boolean term let retains its bound predicate"
    (equal_terms
       (Term.rename_sorted_pvars sorted_map bool_term_let)
       (T_bool.mk_false ()));
  let unary =
    Formula.mk_atom (Atom.mk_pvar_app bool_predicate [ int ] [ zero ])
  in
  let unary_map =
    Map.Poly.singleton (Ident.name_of_pvar bool_predicate, [ int ]) renamed_bool
  in
  let unary_under_bool =
    Formula.mk_bind Formula.Exists [ (bool_name, T_bool.SBool) ] unary
  in
  check "sorted: a Boolean binder masks only the nullary signature"
    (match Formula.rename_sorted_pvars unary_map unary_under_bool with
    | Formula.Bind
        (_, _, Formula.Atom (Atom.App (Predicate.Var (p, [ _ ]), _, _), _), _)
      ->
        Ident.pvar_equal p renamed_bool
    | _ -> false);
  let random_bool_shadow =
    Formula.mk_random
      (Rand.mk_int_uniform
         (T_bool.mk_if_then_else (T_bool.of_formula bool_atom) zero one)
         one)
      [ (y, int) ]
      bound_bool
  in
  List.iter
    [
      ("untyped", Formula.rename_pvars untyped_map);
      ("sorted", Formula.rename_sorted_pvars sorted_map);
    ]
    ~f:(fun (label, rename) ->
      check
        (label ^ ": random parameters remain outside an inner Boolean scope")
        (match rename random_bool_shadow with
        | Formula.Bind (Formula.Random rand, _, body, _) ->
            List.for_all (Rand.terms_of rand) ~f:(fun t ->
                not (Set.mem (Term.pvs_of t) bool_predicate))
            && List.exists (Rand.terms_of rand) ~f:(fun t ->
                 Set.mem (Term.pvs_of t) renamed_bool)
            && Set.is_empty (Formula.pvs_of body)
            && (match body with
                | Formula.Bind
                    (Formula.Exists, [ (bound, T_bool.SBool) ],
                     Formula.Atom (Atom.App (Predicate.Var (inside, []), [], _), _), _) ->
                    Ident.tvar_equal bound bool_name
                    && Ident.pvar_equal inside bool_predicate
                | _ -> false)
        | _ -> false));
  let unary_expected =
    Formula.mk_atom (Atom.mk_pvar_app renamed_bool [ int ] [ zero ])
  in
  check "untyped: Boolean quantifier does not mask a free unary predicate"
    (equivalent
       (Formula.rename_pvars untyped_map unary_under_bool)
       unary_expected);
  let mixed_let =
    Formula.mk_let_formula bool_name T_bool.SBool (T_bool.mk_false ()) unary
  in
  check "untyped: Boolean formula let does not mask a free unary predicate"
    (equivalent
       (Formula.elim_let (Formula.rename_pvars untyped_map mixed_let))
       unary_expected);
  let mixed_term_let =
    Term.mk_let_term bool_name T_bool.SBool (T_bool.mk_false ())
      (T_bool.of_formula unary)
  in
  check "untyped: Boolean term let does not mask a free unary predicate"
    (equal_terms
       (Term.rename_pvars untyped_map mixed_term_let)
       (T_bool.of_formula unary_expected));
  let boolean_identity =
    T_array.mk_lambda (bool_name, T_bool.SBool) T_bool.SBool
      (T_bool.of_formula bool_atom)
  in
  List.iter
    [
      ("untyped", Term.rename_pvars untyped_map);
      ("sorted", Term.rename_sorted_pvars sorted_map);
    ]
    ~f:(fun (label, rename) ->
      check
        (label ^ ": Boolean array index binds its nullary predicate spelling")
        (equal_terms (rename boolean_identity) boolean_identity));
  let bool_local = Ident.Pvar "function_substitution_boolean_formal_local" in
  let boolean_formal_definition : Formula.t Formula.def =
    {
      kind = Predicate.Mu;
      name = bool_local;
      args = [ (bool_name, T_bool.SBool) ];
      body = bool_atom;
    }
  in
  let formal_true (definition : Formula.t Formula.def) =
    match definition.args with
    | [ (arg, _) ] ->
        Formula.subst
          (Map.Poly.singleton arg (T_bool.mk_true ()))
          definition.body
    | _ -> failwith "expected one Boolean formal"
  in
  let formal_fix =
    Atom.mk_app (Predicate.Fixpoint boolean_formal_definition)
      [ T_bool.mk_true () ]
  in
  List.iter
    [
      ("untyped", Atom.rename_pvars untyped_map);
      ("sorted", Atom.rename_sorted_pvars sorted_map);
    ]
    ~f:(fun (label, rename) ->
      check
        (label
       ^ ": fixpoint Boolean formal masks its nullary predicate spelling")
        (match rename formal_fix with
        | Atom.App (Predicate.Fixpoint definition, _, _) ->
            valid (formal_true definition)
        | _ -> false));
  let formal_group =
    Formula.mk_letrec
      [ boolean_formal_definition ]
      (Formula.mk_atom
         (Atom.mk_pvar_app bool_local [ T_bool.SBool ] [ T_bool.mk_true () ]))
  in
  List.iter
    [
      ("untyped", Formula.rename_pvars untyped_map);
      ("sorted", Formula.rename_sorted_pvars sorted_map);
    ]
    ~f:(fun (label, rename) ->
      check
        (label ^ ": local recursive Boolean formal masks its predicate spelling")
        (match rename formal_group with
        | Formula.LetRec ([ definition ], _, _) ->
            valid (formal_true definition)
        | _ -> false));
  let same_name_formal : Formula.t Formula.def =
    {
      kind = Predicate.Mu;
      name = free_predicate;
      args = [ (Ident.pvar_to_tvar free_predicate, T_bool.SBool) ];
      body = Formula.mk_and free_formula (Formula.of_bool_term bool_call);
    }
  in
  let captured_formal_fix =
    Atom.mk_app (Predicate.Fixpoint same_name_formal) [ T_bool.mk_true () ]
    |> Atom.subst_funcs predicate_range
  in
  check "function substitution freshening respects Boolean fixpoint formals"
    (match captured_formal_fix with
    | Atom.App (Predicate.Fixpoint definition, _, _) ->
        equivalent (formal_true definition) free_formula
    | _ -> false);
  let captured_formal_group =
    Formula.mk_letrec [ same_name_formal ]
      (Formula.mk_atom
         (Atom.mk_pvar_app free_predicate [ T_bool.SBool ]
            [ T_bool.mk_true () ]))
    |> Formula.subst_funcs predicate_range
  in
  check "function substitution freshening respects local Boolean formals"
    (match captured_formal_group with
    | Formula.LetRec ([ definition ], _, _) ->
        equivalent (formal_true definition) free_formula
    | _ -> false);
  (* Predicate substitution shares only Boolean nullary term binders. *)
  let psub_false =
    Map.Poly.singleton bool_predicate ([], Formula.mk_false ())
  in
  let psub_true = Map.Poly.singleton bool_predicate ([], Formula.mk_true ()) in
  check "predicate substitution masks existential Boolean predicate spelling"
    (valid (Formula.subst_preds psub_false bound_bool));
  let raw_bool = Term.mk_var bool_name T_bool.SBool in
  check "predicate substitution masks existential raw Boolean variable"
    (valid
       (Formula.subst_preds psub_false
          (Formula.mk_exists
             [ (bool_name, T_bool.SBool) ]
             (Formula.of_bool_term raw_bool))));
  check "predicate substitution preserves false Boolean formula let"
    (equivalent
       (Formula.subst_preds psub_true
          (Formula.mk_let_formula bool_name T_bool.SBool (T_bool.mk_false ())
             bool_atom))
       (Formula.mk_false ()));
  check "predicate substitution preserves false Boolean term let"
    (equal_terms
       (Term.subst_preds psub_true
          (Term.mk_let_term bool_name T_bool.SBool (T_bool.mk_false ()) raw_bool))
       (T_bool.mk_false ()));
  let unary_sub =
    Map.Poly.singleton bool_predicate ([ (x, int) ], Formula.mk_false ())
  in
  check
    "Boolean quantifier does not mask same-name unary predicate substitution"
    (equivalent
       (Formula.subst_preds unary_sub
          (Formula.mk_exists [ (bool_name, T_bool.SBool) ] unary))
       (Formula.mk_false ()));
  check "Boolean term let does not mask same-name unary predicate substitution"
    (equal_terms
       (Term.subst_preds unary_sub
          (Term.mk_let_term bool_name T_bool.SBool (T_bool.mk_false ())
             (T_bool.of_formula unary)))
       (T_bool.mk_false ()));
  check "integer binder does not mask same-name nullary predicate substitution"
    (equivalent
       (Formula.subst_preds psub_false
          (Formula.mk_exists [ (bool_name, int) ] bool_atom))
       (Formula.mk_false ()));
  check "integer variable is not replaced by same-spelled Boolean predicate"
    (equal_terms
       (Term.subst_preds psub_true (Term.mk_var bool_name int))
       (Term.mk_var bool_name int));
  let predicate_identity =
    T_array.mk_lambda (bool_name, T_bool.SBool) T_bool.SBool raw_bool
  in
  check "predicate substitution masks a Boolean array lambda index"
    (equal_terms
       (Term.subst_preds psub_false predicate_identity)
       predicate_identity);
  let capture_name = Ident.Pvar "predicate_substitution_capture" in
  let capture_call = Formula.mk_atom (Atom.mk_pvar_app capture_name [] []) in
  let capture_map =
    Map.Poly.singleton capture_name ([], Formula.eq (var y) zero)
  in
  let expected_capture = Formula.eq (var y) zero in
  let captured_quantifier =
    Formula.subst_preds capture_map
      (Formula.mk_exists [ (y, int) ] capture_call)
  in
  check "predicate replacement keeps a free integer across a quantifier"
    (Set.mem (Formula.tvs_of captured_quantifier) y);
  check "predicate replacement quantifier agrees with independent free formula"
    (equivalent captured_quantifier expected_capture);
  check "predicate replacement quantifier is not spuriously valid"
    (invalid captured_quantifier);
  check "predicate replacement formula let avoids capture"
    (equivalent
       (Formula.subst_preds capture_map
          (Formula.mk_let_formula y int one capture_call))
       expected_capture);
  check "predicate replacement term let avoids capture"
    (equal_terms
       (Term.subst_preds capture_map
          (Term.mk_let_term y int one (T_bool.of_formula capture_call)))
       (T_bool.of_formula expected_capture));
  check "predicate replacement array lambda avoids capture"
    (equal_terms
       (Term.subst_preds capture_map
          (T_array.mk_lambda (y, int) T_bool.SBool
             (T_bool.of_formula capture_call)))
       (T_array.mk_lambda (z, int) T_bool.SBool
          (T_bool.of_formula expected_capture)));
  let boolean_range = Map.Poly.singleton capture_name ([], bool_atom) in
  check "predicate-form Boolean free replacement avoids Boolean binder capture"
    (equivalent
       (Formula.subst_preds boolean_range
          (Formula.mk_exists [ (bool_name, T_bool.SBool) ] capture_call))
       bool_atom);
  let raw_range =
    Map.Poly.singleton capture_name ([], Formula.of_bool_term raw_bool)
  in
  check "term-form Boolean free replacement avoids Boolean binder capture"
    (equivalent
       (Formula.subst_preds raw_range
          (Formula.mk_exists [ (bool_name, T_bool.SBool) ] capture_call))
       bool_atom);
  let second_name = Ident.Pvar "predicate_substitution_second" in
  let second_atom = Formula.mk_atom (Atom.mk_pvar_app second_name [] []) in
  let simultaneous =
    Map.Poly.of_alist_exn
      [
        (bool_predicate, ([], second_atom));
        (second_name, ([], Formula.mk_false ()));
      ]
  in
  check "raw Boolean predicate insertion is simultaneous"
    (equal_terms
       (Term.subst_preds simultaneous raw_bool)
       (T_bool.of_formula second_atom));
  check "atomic predicate insertion is simultaneous"
    (equivalent (Formula.subst_preds simultaneous bool_atom) second_atom);
  check "self predicate replacement terminates for raw Boolean variables"
    (equal_terms
       (Term.subst_preds
          (Map.Poly.singleton bool_predicate ([], bool_atom))
          raw_bool)
       raw_bool);
  let integer_formal : Formula.t Formula.def =
    {
      kind = Predicate.Mu;
      name = bool_local;
      args = [ (y, int) ];
      body = capture_call;
    }
  in
  let check_integer_formal label (definition : Formula.t Formula.def) =
    match definition.args with
    | [ (arg, _) ] ->
        check label
          (equivalent
             (Formula.subst (Map.Poly.singleton arg one) definition.body)
             expected_capture)
    | _ -> check label false
  in
  (match
     Atom.subst_preds capture_map
       (Atom.mk_app (Predicate.Fixpoint integer_formal) [ one ])
   with
  | Formula.Atom (Atom.App (Predicate.Fixpoint definition, _, _), _) ->
      check_integer_formal
        "predicate substitution freshens local fixpoint integer formal"
        definition
  | _ ->
      check "predicate substitution freshens local fixpoint integer formal"
        false);
  (match
     Formula.subst_preds capture_map
       (Formula.mk_letrec [ integer_formal ] capture_call)
   with
  | Formula.LetRec ([ definition ], _, _) ->
      check_integer_formal
        "predicate substitution freshens local group integer formal" definition
  | _ ->
      check "predicate substitution freshens local group integer formal" false);
  (match Atom.subst_preds psub_false formal_fix with
  | Formula.Atom (Atom.App (Predicate.Fixpoint definition, _, _), _) ->
      check "predicate substitution masks local Boolean formals"
        (valid (formal_true definition))
  | _ -> check "predicate substitution masks local Boolean formals" false);
  (match
     Formula.subst_preds psub_false
       (Formula.mk_letrec [ boolean_formal_definition ] bool_atom)
   with
  | Formula.LetRec ([ definition ], _, _) ->
      check "predicate substitution masks local-group Boolean formals"
        (valid (formal_true definition))
  | _ -> check "predicate substitution masks local-group Boolean formals" false);
  let random_psub =
    Formula.mk_bind
      (Formula.Random
         (Rand.IntUniform (T_bool.mk_if_then_else raw_bool zero one, one)))
      [ (bool_name, T_bool.SBool) ]
      bool_atom
  in
  (match Formula.subst_preds psub_false random_psub with
  | Formula.Bind (Formula.Random (Rand.IntUniform (lower, _)), _, body, _) ->
      check "predicate substitution Random distribution uses outer scope"
        (equal_terms lower one);
      check "predicate substitution Random body retains Boolean draw scope"
        (equivalent body bool_atom)
  | _ ->
      check "predicate substitution Random distribution uses outer scope" false;
      check "predicate substitution Random body retains Boolean draw scope"
        false);
  let separate_y_predicate =
    Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar y) [] [])
  in
  let mixed_original =
    Formula.mk_exists
      [ (y, int) ]
      (Formula.mk_and capture_call separate_y_predicate)
  in
  let mixed_expected = Formula.mk_and expected_capture separate_y_predicate in
  let mixed_actual = Formula.subst_preds capture_map mixed_original in
  let close_separate_bool =
    Formula.subst_preds
      (Map.Poly.singleton (Ident.tvar_to_pvar y) ([], Formula.mk_true ()))
  in
  check "integer alpha freshening retains separate Boolean predicate occurrence"
    (Set.mem (Formula.pvs_of mixed_actual) (Ident.tvar_to_pvar y));
  check
    "integer alpha freshening preserves a separate same-name Boolean predicate"
    (equivalent
       (close_separate_bool mixed_actual)
       (close_separate_bool mixed_expected));
  check
    "integer term substitution does not rewrite a same-name Boolean predicate"
    (equivalent
       (Formula.subst (Map.Poly.singleton y zero) separate_y_predicate)
       separate_y_predicate);
  let mixed_rank_body = Formula.mk_and bool_atom unary in
  check "mixed-rank Boolean binder masks only the bound nullary occurrence"
    (equivalent
       (Formula.subst_preds unary_sub
          (Formula.mk_exists [ (bool_name, T_bool.SBool) ] mixed_rank_body))
       (Formula.mk_false ()));
  check
    "mixed-rank Boolean binder retains bound Boolean when unary becomes true"
    (valid
       (Formula.subst_preds
          (Map.Poly.singleton bool_predicate ([ (x, int) ], Formula.mk_true ()))
          (Formula.mk_exists [ (bool_name, T_bool.SBool) ] mixed_rank_body)));
  check "mixed-rank Boolean let preserves its bound nullary occurrence"
    (equivalent
       (Formula.subst_preds
          (Map.Poly.singleton bool_predicate ([ (x, int) ], Formula.mk_true ()))
          (Formula.mk_let_formula bool_name T_bool.SBool (T_bool.mk_false ())
             mixed_rank_body))
       (Formula.mk_false ()));
  (* Freshening a local predicate affects its original occurrences, never
     the free predicate introduced by a simultaneous replacement. *)
  let pred_free_range = Map.Poly.singleton capture_name ([], free_formula) in
  let pred_group = Formula.mk_letrec [ false_definition ] capture_call in
  let pred_group' = Formula.subst_preds pred_free_range pred_group in
  check "predicate replacement keeps its free predicate outside a local group"
    (Set.mem (Formula.pvs_of pred_group') free_predicate);
  check
    "predicate replacement is not reinterpreted by local predicate definition"
    (match pred_group' with
    | Formula.LetRec ([ definition ], body, _) ->
        equivalent (close_local_with_false definition.name body) free_formula
    | _ -> false);
  let pred_fix =
    Atom.mk_app
      (Predicate.mk_fix Predicate.Mu free_predicate [] capture_call)
      []
  in
  let pred_fix' = Atom.subst_preds pred_free_range pred_fix in
  check
    "predicate replacement keeps its free predicate outside a local fixpoint"
    (Set.mem (Formula.pvs_of pred_fix') free_predicate);
  check "fixpoint name freshening leaves the inserted predicate free"
    (match pred_fix' with
    | Formula.Atom (Atom.App (Predicate.Fixpoint definition, _, _), _) ->
        equivalent
          (close_local_with_false definition.name definition.body)
          free_formula
    | _ -> false);
  let bool_named_local : Formula.t Formula.def =
    { same_name_formal with body = Formula.mk_and free_formula capture_call }
  in
  let bool_named_group' =
    Formula.subst_preds pred_free_range
      (Formula.mk_letrec [ bool_named_local ] capture_call)
  in
  check "local predicate alpha change preserves same-name Boolean formal"
    (match bool_named_group' with
    | Formula.LetRec ([ definition ], _, _) ->
        equivalent (formal_true definition) free_formula
    | _ -> false);
  let unary_free =
    Formula.mk_atom (Atom.mk_pvar_app free_predicate [ int ] [ zero ])
  in
  let formal_spelled_like_free = Ident.pvar_to_tvar free_predicate in
  let unary_range =
    Map.Poly.singleton capture_name
      ([ (formal_spelled_like_free, int) ], unary_free)
  in
  let unary_capture_call =
    Formula.mk_atom (Atom.mk_pvar_app capture_name [ int ] [ one ])
  in
  let unary_group' =
    Formula.subst_preds unary_range
      (Formula.mk_letrec [ false_definition ] unary_capture_call)
  in
  check
    "replacement formal spelling does not hide its free predicate at another \
     rank"
    (match unary_group' with
    | Formula.LetRec ([ definition ], body, _) ->
        (not Stdlib.(definition.name = free_predicate))
        && equivalent body unary_free
    | _ -> false);
  let masked_range =
    Map.Poly.singleton free_predicate ([], Formula.mk_true ())
  in
  check "local predicate still masks the original substitution domain"
    (match
       Formula.subst_preds masked_range
         (Formula.mk_letrec [ false_definition ] free_formula)
     with
    | Formula.LetRec ([ definition ], body, _) ->
        equivalent
          (close_local_with_false definition.name body)
          (Formula.mk_false ())
    | _ -> false);
  let collision_domain =
    Map.Poly.of_alist_exn
      [
        (capture_name, ([], free_formula));
        (Ident.Pvar "x1", ([], Formula.mk_false ()));
        (Ident.Pvar "x2", ([], Formula.mk_false ()));
      ]
  in
  let generated_renaming =
    Formula.pred_subst_pred_renaming collision_domain [ free_predicate ]
      [ capture_call ]
  in
  check "fresh local predicate names avoid every retained substitution domain"
    (Map.Poly.for_all generated_renaming ~f:(fun name ->
         not (Map.Poly.mem collision_domain name)));
  let inner_predicate = Ident.Pvar "predicate_substitution_inner_rank" in
  let inner_rank_definition : Formula.t Formula.def =
    {
      kind = Predicate.Mu;
      name = inner_predicate;
      args = [ (Ident.pvar_to_tvar free_predicate, T_bool.SBool) ];
      body = unary_free;
    }
  in
  let inner_rank_group =
    Formula.mk_letrec [ inner_rank_definition ]
      (Formula.mk_atom
         (Atom.mk_pvar_app inner_predicate [ T_bool.SBool ]
            [ T_bool.mk_true () ]))
  in
  let check_nested_rank_range label range =
    let result =
      Formula.subst_preds
        (Map.Poly.singleton capture_name ([], range))
        (Formula.mk_letrec [ false_definition ] capture_call)
    in
    check label
      (match result with
      | Formula.LetRec ([ definition ], body, _) ->
          Stdlib.(definition.name <> free_predicate)
          && Set.mem (Formula.pred_sort_env_of body) (free_predicate, [ int ])
      | _ -> false)
  in
  check_nested_rank_range
    "nested local Boolean formal does not hide a free unary replacement \
     predicate"
    inner_rank_group;
  let inner_rank_fix =
    Formula.mk_atom
      (Atom.mk_app (Predicate.Fixpoint inner_rank_definition)
         [ T_bool.mk_true () ])
  in
  check_nested_rank_range
    "nested fixpoint Boolean formal does not hide a free unary replacement \
     predicate"
    inner_rank_fix;
  (* Function formals bind term variables, not predicates at other ranks. *)
  let function_scalar_formal = Ident.pvar_to_tvar free_predicate in
  let mixed_function_range =
    Map.Poly.singleton bool_function
      ([ (function_scalar_formal, int) ], T_bool.of_formula free_formula)
  in
  let mixed_function_call =
    Term.mk_fvar_app bool_function [ int ] T_bool.SBool [ zero ]
    |> Formula.of_bool_term
  in
  let free_bool_bound =
    Formula.mk_exists
      [ (function_scalar_formal, T_bool.SBool) ]
      mixed_function_call
  in
  let free_bool_actual =
    Formula.subst_funcs mixed_function_range free_bool_bound
  in
  check
    "integer function formal does not hide free nullary predicate at Boolean \
     binder"
    (equivalent free_bool_actual free_formula);
  check
    "function replacement does not make free Boolean predicate spuriously valid"
    (invalid free_bool_actual);
  check "integer function formal does not hide free predicate at Boolean let"
    (equivalent
       (Formula.subst_funcs mixed_function_range
          (Formula.mk_let_formula function_scalar_formal T_bool.SBool
             (T_bool.mk_false ()) mixed_function_call))
       free_formula);
  let unary_local_definition : Formula.t Formula.def =
    { false_definition with args = [ (x, int) ] }
  in
  let unary_function_range =
    Map.Poly.singleton bool_function
      ([ (function_scalar_formal, int) ], T_bool.of_formula unary_free)
  in
  let unary_function_group =
    Formula.subst_funcs unary_function_range
      (Formula.mk_letrec [ unary_local_definition ] mixed_function_call)
  in
  check
    "integer function formal does not hide free unary predicate at local group"
    (match unary_function_group with
    | Formula.LetRec ([ definition ], body, _) ->
        Stdlib.(definition.name <> free_predicate) && equivalent body unary_free
    | _ -> false);
  let unary_function_fix =
    Atom.mk_app
      (Predicate.Fixpoint
         { unary_local_definition with body = mixed_function_call })
      [ one ]
    |> Atom.subst_funcs unary_function_range
  in
  check "integer function formal does not hide free unary predicate at fixpoint"
    (match unary_function_fix with
    | Atom.App (Predicate.Fixpoint definition, _, _) ->
        Stdlib.(definition.name <> free_predicate)
        && equivalent definition.body unary_free
    | _ -> false);
  let nested_function_range =
    Map.Poly.singleton bool_function ([], T_bool.of_formula inner_rank_group)
  in
  let nested_function_group =
    Formula.subst_funcs nested_function_range
      (Formula.mk_letrec [ unary_local_definition ]
         (Formula.of_bool_term bool_call))
  in
  check
    "nested Boolean formal does not hide free unary function-range predicate"
    (match nested_function_group with
    | Formula.LetRec ([ definition ], body, _) ->
        Stdlib.(definition.name <> free_predicate)
        && Set.mem (Formula.pred_sort_env_of body) (free_predicate, [ int ])
    | _ -> false);
  let function_domains =
    Map.Poly.of_alist_exn
      [
        (bool_function, ([], T_bool.of_formula free_formula));
        (Ident.Tvar "x1", ([], zero));
        (Ident.Tvar "x2", ([], one));
      ]
  in
  let function_name_renaming =
    Formula.func_subst_pred_renaming function_domains [ free_predicate ]
      [ mixed_function_call ]
  in
  check "fresh local predicates avoid every function substitution domain"
    (Map.Poly.for_all function_name_renaming ~f:(fun name ->
         not (Map.Poly.mem function_domains (Ident.pvar_to_tvar name))));
  let separate_bool_at_int_binder =
    Formula.mk_exists [ (function_scalar_formal, int) ] mixed_function_call
  in
  check
    "integer caller binder does not bind replacement's same-name Boolean \
     predicate"
    (match
       Formula.subst_funcs mixed_function_range separate_bool_at_int_binder
     with
    | Formula.Bind (_, [ (arg, sort) ], body, _) ->
        Stdlib.(arg = function_scalar_formal && sort = int)
        && equivalent body free_formula
    | _ -> false);
  (* Detached MuCLP predicate formals are binders just like Formula.Bind. *)
  let mu_pred =
    MuCLP.Pred.make Predicate.Mu (Ident.Pvar "mu_scope_pred")
      [ (y, int) ]
      ~arg_original_names:[ Ident.Tvar "source_argument" ]
      (Formula.eq (var x) (var y))
  in
  let mu_actual = MuCLP.Pred.subst (Map.Poly.singleton x (var y)) mu_pred in
  let mu_closed = Formula.mk_forall mu_actual.args mu_actual.body in
  let mu_expected =
    Formula.mk_forall [ (z, int) ] (Formula.eq (var y) (var z))
  in
  check "MuCLP substitution freshens a conflicting formal"
    (match mu_actual.args with
    | [ (formal, sort) ] -> Stdlib.(formal <> y && sort = int)
    | _ -> false);
  check "MuCLP substitution retains the replacement free variable"
    (Set.mem (Formula.tvs_of mu_closed) y);
  check "MuCLP substitution agrees with independently freshened universal"
    (equivalent mu_closed mu_expected);
  check "MuCLP substitution cannot make false universal valid"
    (invalid mu_closed);
  check "MuCLP substitution preserves declaration metadata"
    Stdlib.(
      mu_actual.kind = mu_pred.kind
      && mu_actual.name = mu_pred.name
      && mu_actual.arg_original_names = mu_pred.arg_original_names);
  let mu_masked = MuCLP.Pred.subst (Map.Poly.singleton y one) mu_pred in
  check "MuCLP formals mask substitution domains"
    Stdlib.(mu_masked.args = mu_pred.args && mu_masked.body = mu_pred.body);
  let mu_empty = { mu_pred with args = []; body = Formula.eq (var x) one } in
  let mu_empty_actual = MuCLP.Pred.subst (Map.Poly.singleton x zero) mu_empty in
  check "MuCLP empty argument list still substitutes free terms"
    (List.is_empty mu_empty_actual.args
    && equivalent mu_empty_actual.body (Formula.eq zero one));
  let bx = Ident.Tvar "mu_scope_bool_x" in
  let by = Ident.Tvar "mu_scope_bool_y" in
  let bz = Ident.Tvar "mu_scope_bool_z" in
  let bool_var name = Term.mk_var name T_bool.SBool in
  let bool_pred name =
    T_bool.of_formula
      (Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar name) [] []))
  in
  let mu_bool =
    MuCLP.Pred.make Predicate.Nu (Ident.Pvar "mu_scope_bool_pred")
      [ (by, T_bool.SBool) ]
      (Formula.eq (bool_var bx) (bool_pred by))
  in
  let mu_bool_actual =
    MuCLP.Pred.subst (Map.Poly.singleton bx (bool_var by)) mu_bool
  in
  let mu_bool_closed =
    Formula.mk_forall mu_bool_actual.args mu_bool_actual.body
  in
  check "MuCLP Boolean formal renames its predicate encoding too"
    (equivalent mu_bool_closed
       (Formula.mk_forall
          [ (bz, T_bool.SBool) ]
          (Formula.eq (bool_var by) (bool_pred bz))));
  check "MuCLP Boolean alias capture cannot make universal valid"
    (invalid mu_bool_closed);
  let real_var name = Term.mk_var name T_real.SReal in
  let real_zero = T_real.mk_real Q.zero in
  let qfl_pred =
    QFL.Pred.make Predicate.Mu (Ident.Tvar "qfl_scope_pred")
      [ (y, T_real.SReal) ]
      ~annots:[ Formula.eq (real_var y) real_zero ]
      ~arg_constrs:[ Formula.eq (real_var x) (real_var y) ]
      (T_real.mk_radd (real_var x) (real_var y))
  in
  let qfl_actual =
    QFL.Pred.subst (Map.Poly.singleton x (real_var y)) qfl_pred
  in
  let qfl_expected = T_real.mk_radd (real_var y) (real_var z) in
  check "QFL substitution freshens formal and preserves free replacement"
    (match qfl_actual.args with
    | [ (formal, _) ] ->
        Stdlib.(formal <> y)
        && Set.mem (Term.tvs_of qfl_actual.body) y
        && equal_terms
             (Term.subst
                (Map.Poly.singleton formal (real_var z))
                qfl_actual.body)
             qfl_expected
    | _ -> false);
  check "QFL annotation follows only formal alpha-renaming"
    (match (qfl_actual.args, qfl_actual.annots) with
    | [ (formal, _) ], [ annot ] ->
        equivalent annot (Formula.eq (real_var formal) real_zero)
    | _ -> false);
  check "QFL constraint retains free variable while following alpha-renaming"
    (match (qfl_actual.args, qfl_actual.arg_constrs) with
    | [ (formal, _) ], [ constr ] ->
        equivalent constr (Formula.eq (real_var x) (real_var formal))
        && Set.mem (Formula.tvs_of constr) x
    | _ -> false);
  let qfl_masked = QFL.Pred.subst (Map.Poly.singleton y real_zero) qfl_pred in
  check "QFL formal masks domain without changing metadata"
    Stdlib.(qfl_masked = qfl_pred);
  let qfl_constant = QFL.Pred.subst (Map.Poly.singleton x real_zero) qfl_pred in
  check "QFL constant substitution leaves metadata untouched"
    (equal_terms qfl_constant.body (T_real.mk_radd real_zero (real_var y))
    && Stdlib.(
         qfl_constant.args = qfl_pred.args
         && qfl_constant.annots = qfl_pred.annots
         && qfl_constant.arg_constrs = qfl_pred.arg_constrs));
  check "QFL empty substitution preserves entire declaration"
    (Poly.equal (QFL.Pred.subst Map.Poly.empty qfl_pred) qfl_pred);
  let qfl_empty = { qfl_pred with args = []; body = real_var x } in
  let qfl_empty_actual =
    QFL.Pred.subst (Map.Poly.singleton x real_zero) qfl_empty
  in
  check "QFL empty formal scope still substitutes body alone"
    (List.is_empty qfl_empty_actual.args
    && equal_terms qfl_empty_actual.body real_zero
    && Stdlib.(
         qfl_empty_actual.annots = qfl_empty.annots
         && qfl_empty_actual.arg_constrs = qfl_empty.arg_constrs));
  let qfl_bool =
    QFL.Pred.make Predicate.Nu (Ident.Tvar "qfl_scope_bool_pred")
      [ (by, T_bool.SBool) ]
      (T_bool.mk_if_then_else
         (T_bool.of_formula (Formula.eq (bool_var bx) (bool_pred by)))
         (T_real.mk_real Q.one) real_zero)
  in
  let qfl_bool_actual =
    QFL.Pred.subst (Map.Poly.singleton bx (bool_var by)) qfl_bool
  in
  check "QFL Boolean formal renames predicate alias with its raw occurrences"
    (match qfl_bool_actual.args with
    | [ (formal, _) ] ->
        Stdlib.(formal <> by)
        && equal_terms qfl_bool_actual.body
             (T_bool.mk_if_then_else
                (T_bool.of_formula
                   (Formula.eq (bool_var by) (bool_pred formal)))
                (T_real.mk_real Q.one) real_zero)
    | _ -> false);
  let qfl_function = Ident.Tvar "qfl_scope_function" in
  let qfl_call = Term.mk_fvar_app qfl_function [] T_real.SReal [] in
  let qfl_function_pred =
    { qfl_pred with body = T_real.mk_radd qfl_call (real_var y) }
  in
  let qfl_fsub = Map.Poly.singleton qfl_function ([], real_var y) in
  let qfl_function_actual = QFL.Pred.subst_funcs qfl_fsub qfl_function_pred in
  check "QFL function substitution freshens detached formal"
    (match qfl_function_actual.args with
    | [ (formal, _) ] ->
        Stdlib.(formal <> y)
        && equal_terms qfl_function_actual.body
             (T_real.mk_radd (real_var y) (real_var formal))
    | _ -> false);
  check "QFL function substitution preserves free range variable"
    (Set.mem (QFL.Pred.fvs_of qfl_function_actual) y);
  check "QFL function substitution alpha-renames annotation"
    (match (qfl_function_actual.args, qfl_function_actual.annots) with
    | [ (formal, _) ], [ annot ] ->
        equivalent annot (Formula.eq (real_var formal) real_zero)
    | _ -> false);
  check "QFL function substitution does not substitute annotation functions"
    (let pred =
       { qfl_function_pred with annots = [ Formula.eq qfl_call (real_var y) ] }
     in
     let actual = QFL.Pred.subst_funcs qfl_fsub pred in
     match (actual.args, actual.annots) with
     | [ (formal, _) ], [ annot ] ->
         equivalent annot (Formula.eq qfl_call (real_var formal))
     | _ -> false);
  check "QFL function substitution preserves self domain masking"
    (Poly.equal
       (QFL.Pred.subst_funcs
          (Map.Poly.singleton qfl_function_pred.name ([], real_zero))
          qfl_function_pred)
       qfl_function_pred);
  check "QFL function substitution masks formal domain"
    (Poly.equal
       (QFL.Pred.subst_funcs (Map.Poly.singleton y ([], real_zero)) qfl_pred)
       qfl_pred);
  check "QFL empty function substitution is identity"
    (Poly.equal (QFL.Pred.subst_funcs Map.Poly.empty qfl_pred) qfl_pred);
  let qfl_function_bool =
    { qfl_bool with body = T_real.mk_radd qfl_call qfl_bool.body }
  in
  let bool_range =
    T_bool.mk_if_then_else (bool_pred by) (T_real.mk_real Q.one) real_zero
  in
  let qfl_function_bool_actual =
    QFL.Pred.subst_funcs
      (Map.Poly.singleton qfl_function ([], bool_range))
      qfl_function_bool
  in
  check "QFL function substitution protects free Boolean predicate alias"
    (match qfl_function_bool_actual.args with
    | [ (formal, _) ] ->
        Stdlib.(formal <> by)
        && equal_terms qfl_function_bool_actual.body
             (T_real.mk_radd bool_range
                (T_bool.mk_if_then_else
                   (T_bool.of_formula
                      (Formula.eq (bool_var bx) (bool_pred formal)))
                   (T_real.mk_real Q.one) real_zero))
    | _ -> false);
  let qfl_recursive_call =
    Term.mk_fvar_app qfl_pred.name [ T_real.SReal ] T_real.SReal [ real_var y ]
  in
  let qfl_recursive_pred =
    { qfl_pred with body = T_real.mk_radd qfl_recursive_call qfl_call }
  in
  let qfl_definition =
    QFL.Pred.make Predicate.Mu qfl_function [] (real_var y)
  in
  let qfl_unfold_input =
    QFL.Problem.make
      [ qfl_recursive_pred; qfl_definition ]
      (QFL.Problem.Check
         {
           eparams = [];
           econstr = Formula.mk_true ();
           params = [];
           left = None;
           kind = QFL.Problem.UB;
           name = qfl_pred.name;
           args = [ real_zero ];
           bound = real_zero;
           strict = false;
         })
  in
  let _, qfl_unfold_actual = QFL.Problem.unfold qfl_unfold_input in
  check "QFL production unfolding keeps recursive declaration"
    (match qfl_unfold_actual.preds with
    | [ pred ] -> Poly.equal pred.name qfl_pred.name
    | _ -> false);
  check "QFL production unfolding preserves free definition-site variable"
    (match qfl_unfold_actual.preds with
    | [ pred ] -> (
        Set.mem (QFL.Pred.fvs_of pred) y
        &&
        match pred.args with
        | [ (formal, _) ] -> Stdlib.(formal <> y)
        | _ -> false)
    | _ -> false);
  (* Alpha-renaming term binders must preserve independent predicate ranks. *)
  let unary_by =
    T_bool.of_formula
      (Formula.mk_atom
         (Atom.mk_pvar_app (Ident.tvar_to_pvar by) [ int ] [ zero ]))
  in
  let int_body = T_bool.mk_if_then_else unary_by (var x) zero in
  let int_sub = Map.Poly.singleton x (var by) in
  let int_lambda = T_array.mk_lambda (by, int) int int_body in
  let int_lambda_expected =
    T_array.mk_lambda (z, int) int
      (T_bool.mk_if_then_else unary_by (var by) zero)
  in
  let int_lambda_actual = Term.subst int_sub int_lambda in
  check "term substitution Int lambda retains independent unary predicate"
    (equal_terms int_lambda_actual int_lambda_expected);
  check "term substitution Int lambda retains predicate signature"
    (Set.mem
       (Term.pred_sort_env_of int_lambda_actual)
       (Ident.tvar_to_pvar by, [ int ]));
  let int_let_actual =
    Term.subst int_sub (Term.mk_let_term by int one int_body)
  in
  check "term substitution Int let retains independent unary predicate"
    (equal_terms int_let_actual (T_bool.mk_if_then_else unary_by (var by) zero));
  let bool_body =
    T_bool.mk_if_then_else unary_by (bool_var bx) (bool_pred by)
  in
  let bool_sub = Map.Poly.singleton bx (bool_var by) in
  let bool_lambda_actual =
    Term.subst bool_sub
      (T_array.mk_lambda (by, T_bool.SBool) T_bool.SBool bool_body)
  in
  check "term substitution Bool lambda changes alias but preserves unary rank"
    (equal_terms bool_lambda_actual
       (T_array.mk_lambda (bz, T_bool.SBool) T_bool.SBool
          (T_bool.mk_if_then_else unary_by (bool_var by) (bool_pred bz))));
  let bool_let_actual =
    Term.subst bool_sub
      (Term.mk_let_term by T_bool.SBool (T_bool.mk_false ()) bool_body)
  in
  check "term substitution Bool let changes alias but preserves unary rank"
    (equal_terms bool_let_actual
       (T_bool.mk_if_then_else unary_by (bool_var by) (T_bool.mk_false ())));
  (* The same typed alpha boundary applies to formula binders and local formals. *)
  let unary_formula = Formula.of_bool_term unary_by in
  let scoped_body = Formula.mk_and unary_formula (Formula.eq (var x) zero) in
  let scoped_expected =
    Formula.mk_and unary_formula (Formula.eq (var by) zero)
  in
  check "term substitution quantifier preserves independent predicate rank"
    (equivalent
       (Formula.subst int_sub (Formula.mk_forall [ (by, int) ] scoped_body))
       scoped_expected);
  check "term substitution formula let preserves independent predicate rank"
    (equivalent
       (Formula.subst int_sub (Formula.mk_let_formula by int one scoped_body))
       scoped_expected);
  let scoped_def =
    {
      Formula.kind = Predicate.MuOrNu;
      name = Ident.Pvar "typed_alpha_local";
      args = [ (by, int) ];
      body = scoped_body;
    }
  in
  check
    "term substitution local fixpoint formals preserve other predicate ranks"
    (match
       Atom.subst int_sub (Atom.mk_app (Predicate.Fixpoint scoped_def) [ zero ])
     with
    | Atom.App (Predicate.Fixpoint def, _, _) ->
        equivalent def.body scoped_expected
    | _ -> false);
  check
    "term substitution recursive-group formals preserve other predicate ranks"
    (match
       Formula.subst int_sub
         (Formula.mk_letrec [ scoped_def ] (Formula.mk_true ()))
     with
    | Formula.LetRec ([ def ], _, _) -> equivalent def.body scoped_expected
    | _ -> false);
  let bool_scoped_body =
    Formula.mk_or unary_formula (Formula.eq (bool_var bx) (bool_pred by))
  in
  check "term substitution Boolean quantifier changes only its nullary alias"
    (equivalent
       (Formula.subst bool_sub
          (Formula.mk_forall [ (by, T_bool.SBool) ] bool_scoped_body))
       (Formula.mk_forall
          [ (bz, T_bool.SBool) ]
          (Formula.mk_or unary_formula
             (Formula.eq (bool_var by) (bool_pred bz)))));
  printf "function_substitution_scope: %d ok, %d failed\n%!" !passed !failed;
  if !failed > 0 then exit 1
