open Core
open Ast
open Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check label ok =
  if ok then incr passed
  else (
    incr failed;
    eprintf "FAIL: %s\n%!" label)

let p = Ident.Pvar "complement_p"
let q = Ident.Pvar "complement_q"
let z = Ident.Tvar "complement_local"
let p_formula = Formula.mk_atom (Atom.mk_pvar_app p [] [])
let p_term = T_bool.of_formula p_formula
let q_arg = Ident.Tvar "complement_q_arg"

let eval phi b =
  let psub =
    Map.Poly.of_alist_exn
      [
        (p, ([], if b then Formula.mk_true () else Formula.mk_false ()));
        ( q,
          ( [ (q_arg, T_bool.SBool) ],
            Formula.of_bool_term (Term.mk_var q_arg T_bool.SBool) ) );
      ]
  in
  let value = Evaluator.simplify (Formula.subst_preds psub phi) in
  if Formula.is_true value then Some true
  else if Formula.is_false value then Some false
  else None

let int = T_int.SInt
let x = Ident.Tvar "complement_scope_argument"
let zero = T_int.mk_int Z.zero
let one = T_int.mk_int Z.one

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 1000) ~fresh_solver:true
      ~id:None Map.Poly.empty phi
  with
  | `Valid -> true
  | _ -> false

let equivalent left right = valid (Formula.mk_iff left right)
let equal_terms left right = valid (Formula.eq left right)

let () =
  let equality = Formula.eq p_term (T_bool.mk_true ()) in
  let local =
    Formula.mk_let_formula z T_bool.SBool p_term
      (Formula.eq (Term.mk_var z T_bool.SBool) (T_bool.mk_true ()))
  in
  let term_local =
    Formula.eq
      (Term.mk_let_term z T_bool.SBool p_term (Term.mk_var z T_bool.SBool))
      (T_bool.mk_true ())
  in
  List.iter
    [
      ("single", Formula.subst_neg p);
      ("set", Formula.subst_negs (Set.Poly.singleton p));
    ]
    ~f:(fun (name, complement) ->
      List.iter
        [
          ("Boolean argument", equality);
          ("formula let", local);
          ("term let", term_local);
        ]
        ~f:(fun (shape, phi) ->
          List.iter [ false; true ] ~f:(fun b ->
              check
                (name ^ ": " ^ shape)
                Poly.(eval (complement phi) b = Some (not b)))));
  let outer =
    Formula.mk_atom (Atom.mk_pvar_app q [ T_bool.SBool ] [ p_term ])
  in
  List.iter
    [ ([ p ], false); ([ q ], false); ([ p; q ], true) ]
    ~f:(fun (targets, identity) ->
      List.iter [ false; true ] ~f:(fun b ->
          check "outer predicate and embedded argument are complemented once"
            Poly.(
              eval (Formula.subst_negs (Set.Poly.of_list targets) outer) b
              = Some (if identity then b else not b))));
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
      let endpoint = T_bool.mk_if_then_else p_term (number 0) (number 1) in
      let phi =
        Formula.mk_random
          (make endpoint (number 2))
          [ (z, sort) ]
          (Formula.mk_true ())
      in
      List.iter
        [ Formula.subst_neg p; Formula.subst_negs (Set.Poly.singleton p) ]
        ~f:(fun complement ->
          match complement phi with
          | Formula.Bind (Formula.Random rand, _, _, _) ->
              let endpoint = List.hd_exn (Rand.terms_of rand) in
              List.iter [ false; true ] ~f:(fun b ->
                  check
                    (name ^ ": complemented distribution endpoint")
                    Poly.(
                      eval (Formula.eq endpoint (number 0)) b = Some (not b)))
          | _ -> check (name ^ ": Random binder retained") false));
  List.iter
    [
      ("single", Formula.subst_neg p, Term.subst_neg p);
      ( "set",
        Formula.subst_negs (Set.Poly.singleton p),
        Term.subst_negs (Set.Poly.singleton p) );
    ]
    ~f:(fun (name, complement_formula, complement_term) ->
      List.iter [ false; true ] ~f:(fun use_outer ->
          let definition = if use_outer then p_term else T_bool.mk_true () in
          let binder = Ident.pvar_to_tvar p in
          let formula =
            Formula.mk_let_formula binder T_bool.SBool definition p_formula
          in
          let term = Term.mk_let_term binder T_bool.SBool definition p_term in
          let formula = Formula.elim_let (complement_formula formula) in
          let term =
            Formula.of_bool_term (Term.elim_let (complement_term term))
          in
          List.iter [ false; true ] ~f:(fun b ->
              let expected = Some (if use_outer then not b else true) in
              check
                (name ^ ": formula let masks bound predicate alias")
                Poly.(eval formula b = expected);
              check
                (name ^ ": term let masks bound predicate alias")
                Poly.(eval term b = expected))));
  let original =
    MuCLP.Problem.make
      [ MuCLP.Pred.make Predicate.Mu p [] (Formula.mk_true ()) ]
      equality
  in
  let dual = MuCLP.Util.get_dual original in
  check "original closed definition makes query true"
    Poly.(eval original.query true = Some true);
  check "dual flips the definition kind"
    Poly.((List.hd_exn dual.preds).kind = Predicate.Nu);
  check "dual defining body becomes false"
    (Formula.is_false (Evaluator.simplify (List.hd_exn dual.preds).body));
  check "dual query is false under its closed definition"
    Poly.(eval dual.query false = Some false);
  (* Complementation targets free predicates, not first-order Boolean aliases.
     Exercise both public entry points; raw Boolean terms keep their established
     term-variable meaning throughout. *)
  let cp = Ident.Pvar "complement_scope_p" in
  let ct = Ident.pvar_to_tvar cp in
  let cq = Ident.Pvar "complement_scope_q" in
  let cp0 = Formula.mk_atom (Atom.mk_pvar_app cp [] []) in
  let cp1 = Formula.mk_atom (Atom.mk_pvar_app cp [ int ] [ zero ]) in
  let craw = Term.mk_var ct T_bool.SBool in
  let ceq = Formula.eq (T_bool.of_formula cp0) craw in
  let close_cp1 =
    Formula.subst_preds
      (Map.Poly.singleton cp ([ (x, int) ], Formula.mk_true ()))
  in
  let close_cp0 =
    Formula.subst_preds (Map.Poly.singleton cp ([], Formula.mk_true ()))
  in
  List.iter
    [
      ("single", Formula.subst_neg cp, Term.subst_neg cp);
      ( "batch",
        Formula.subst_negs (Set.Poly.singleton cp),
        Term.subst_negs (Set.Poly.singleton cp) );
    ]
    ~f:(fun (label, complement, complement_term) ->
      let test name result = check (label ^ " complement: " ^ name) result in
      test "Boolean quantifier preserves predicate/raw alias equality"
        (valid (complement (Formula.mk_forall [ (ct, T_bool.SBool) ] ceq)));
      let mixed =
        Formula.mk_exists [ (ct, T_bool.SBool) ] (Formula.mk_and cp0 cp1)
      in
      test "Boolean quantifier still complements free unary same-name predicate"
        (equivalent (close_cp1 (complement mixed)) (Formula.mk_false ()));
      test "integer quantifier does not mask free nullary predicate"
        (equivalent
           (close_cp0 (complement (Formula.mk_exists [ (ct, int) ] cp0)))
           (Formula.mk_false ()));
      test "integer formula let does not mask free unary predicate"
        (equivalent
           (close_cp1 (complement (Formula.mk_let_formula ct int zero cp1)))
           (Formula.mk_false ()));
      test "integer term let does not mask free unary predicate"
        (equivalent
           (close_cp1
              (Formula.of_bool_term
                 (complement_term
                    (Term.mk_let_term ct int zero (T_bool.of_formula cp1)))))
           (Formula.mk_false ()));
      test "Boolean formula let masks nullary but complements unary rank"
        (equivalent
           (close_cp1
              (complement
                 (Formula.mk_let_formula ct T_bool.SBool (T_bool.mk_false ())
                    (Formula.mk_or cp0 cp1))))
           (Formula.mk_false ()));
      test "Boolean term let masks nullary but complements unary rank"
        (equivalent
           (close_cp1
              (Formula.of_bool_term
                 (complement_term
                    (Term.mk_let_term ct T_bool.SBool (T_bool.mk_false ())
                       (T_bool.of_formula (Formula.mk_or cp0 cp1))))))
           (Formula.mk_false ()));
      test "Boolean let definition uses outer predicate scope"
        (equivalent
           (close_cp0
              (complement
                 (Formula.mk_let_formula ct T_bool.SBool (T_bool.of_formula cp0)
                    cp0)))
           (Formula.mk_false ()));
      let lam =
        T_array.mk_lambda (ct, T_bool.SBool) T_bool.SBool
          (T_bool.of_formula cp0)
      in
      test "Boolean array lambda preserves bound predicate alias"
        (equal_terms (complement_term lam) lam);
      let int_lam =
        T_array.mk_lambda (ct, int) T_bool.SBool (T_bool.of_formula cp1)
      in
      test "integer array lambda keeps free predicate selected"
        (equal_terms
           (Term.subst_preds
              (Map.Poly.singleton cp ([ (x, int) ], Formula.mk_true ()))
              (complement_term int_lam))
           (T_array.mk_lambda (ct, int) T_bool.SBool (T_bool.mk_false ())));
      let local : Formula.t Formula.def =
        { kind = Predicate.Mu; name = cp; args = []; body = cp0 }
      in
      test "local fixpoint name masks selected global name"
        (try
           match
             complement
               (Formula.mk_atom (Atom.mk_app (Predicate.Fixpoint local) []))
           with
           | Formula.Atom (Atom.App (Predicate.Fixpoint def, _, _), _) ->
               Poly.equal def.body local.body
           | _ -> false
         with _ -> false);
      test "local predicate group masks selected global name"
        (match complement (Formula.mk_letrec [ local ] cp0) with
        | Formula.LetRec ([ def ], body, _) ->
            Poly.equal def.body cp0 && Poly.equal body cp0
        | _ -> false);
      let formal : Formula.t Formula.def =
        {
          kind = Predicate.Mu;
          name = cq;
          args = [ (ct, T_bool.SBool) ];
          body = ceq;
        }
      in
      let arg = T_bool.of_formula cp0 in
      test
        "fixpoint Boolean formal is bound while actual argument remains outer"
        (match
           complement
             (Formula.mk_atom (Atom.mk_app (Predicate.Fixpoint formal) [ arg ]))
         with
        | Formula.Atom (Atom.App (Predicate.Fixpoint def, [ actual ], _), _) ->
            valid (Formula.mk_forall def.args def.body)
            && equivalent
                 (close_cp0 (Formula.of_bool_term actual))
                 (Formula.mk_false ())
        | _ -> false);
      test "local-group Boolean formal retains its alias equality"
        (match complement (Formula.mk_letrec [ formal ] cp0) with
        | Formula.LetRec ([ def ], body, _) ->
            valid (Formula.mk_forall def.args def.body)
            && equivalent (close_cp0 body) (Formula.mk_false ())
        | _ -> false);
      let random =
        Formula.mk_bind
          (Formula.Random
             (Rand.IntUniform
                (T_bool.mk_if_then_else (T_bool.of_formula cp0) zero one, one)))
          [ (ct, T_bool.SBool) ]
          ceq
      in
      test "Random parameters remain outer and Boolean draw aliases stay bound"
        (match complement random with
        | Formula.Bind
            (Formula.Random (Rand.IntUniform (lower, _)), params, body, _) ->
            valid (Formula.mk_forall params body)
            && equal_terms
                 (Term.subst_preds
                    (Map.Poly.singleton cp ([], Formula.mk_true ()))
                    lower)
                 one
        | _ -> false));
  check "public Predicate complement handles a same-name local fixpoint"
    (let local : Formula.t Formula.def =
       { kind = Predicate.Mu; name = cp; args = []; body = cp0 }
     in
     try
       match Predicate.subst_neg cp (Predicate.Fixpoint local) with
       | Predicate.Fixpoint def -> Poly.equal def.body cp0
       | _ -> false
     with _ -> false);
  (* The top-level MuCLP declaration stores its Boolean formals separately
     from its detached body. A global predicate sharing a formal's spelling
     must not turn that local Boolean alias into a complemented occurrence. *)
  let formal_global = Ident.Pvar "dual_detached_formal_Q" in
  let formal_var = Ident.pvar_to_tvar formal_global in
  let caller = Ident.Pvar "dual_detached_formal_P" in
  let formal_alias = Formula.mk_atom (Atom.mk_pvar_app formal_global [] []) in
  let detached =
    MuCLP.Problem.make
      [
        MuCLP.Pred.make Predicate.Mu formal_global [] (Formula.mk_false ());
        MuCLP.Pred.make Predicate.Mu caller
          [ (formal_var, T_bool.SBool) ]
          formal_alias;
      ]
      (Formula.mk_atom
         (Atom.mk_pvar_app caller [ T_bool.SBool ] [ T_bool.mk_true () ]))
  in
  let eval_detached problem =
    let replacements =
      Map.Poly.of_alist_exn
        (List.map problem.MuCLP.Problem.preds ~f:(fun pred ->
             (pred.MuCLP.Pred.name, (pred.args, pred.body))))
    in
    Evaluator.simplify (Formula.subst_preds replacements problem.query)
  in
  check "detached Boolean formal makes the original query true"
    (Formula.is_true (eval_detached detached));
  let detached_dual = MuCLP.Util.get_dual detached in
  check "duality preserves detached Boolean formal scope"
    (Formula.is_false (eval_detached detached_dual));
  let dual_caller =
    List.find_exn detached_dual.preds ~f:(fun pred ->
        Poly.equal pred.name caller)
  in
  check "dual detached body negates the formal rather than its global namesake"
    (Formula.is_true
       (Evaluator.simplify
          (Formula.subst
             (Map.Poly.singleton formal_var (T_bool.mk_false ()))
             dual_caller.body)));
  check "double dual retains detached Boolean formal semantics"
    (Formula.is_true (eval_detached (MuCLP.Util.get_dual detached_dual)));
  printf "predicate_complement_terms: %d ok, %d failed\n%!" !passed !failed;
  if !failed <> 0 then exit 1
