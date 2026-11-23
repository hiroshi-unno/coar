open Core
open Ast
open Ast.LogicOld
let ok = ref 0
let bad = ref 0
let check name cond = if cond then incr ok else (incr bad; printf "FAIL %s\n" name)
(* Native regressions. No parser/CLI claim: same-spelled raw scalar
   variables and independent unary FVar heads are constructed through typed
   APIs. Pin the background functions at argument 0 independently, instead
   of trusting a model for recursive definitions. *)
let onepoint_function_head_scope_tests check =
  let open Core in
  let open Ast in
  let open Ast.LogicOld in
  let x = Ident.Tvar "audit_point_head_x" in
  let y = Ident.Tvar "audit_point_head_y" in
  let vx = Term.mk_var x T_int.SInt and vy = Term.mk_var y T_int.SInt in
  let app h = Term.mk_fvar_app h [ T_int.SInt ] T_bool.SBool [ T_int.zero () ] in
  let reads_x = Formula.eq (app x) (T_bool.make true) in
  let pins =
    [ Formula.eq (app x) (T_bool.make false);
      Formula.eq (app y) (T_bool.make true) ]
  in
  let result phis =
    Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~fresh_solver:true
      ~id:None (FunEnv.mk_empty ()) phis
  in
  let unsat = function `Unsat -> true | _ -> false in
  let sat = function `Sat _ -> true | _ -> false in
  let original =
    Formula.mk_exists [ (x, T_int.SInt) ]
      (Formula.mk_and (Formula.eq vx vy) reads_x)
  in
  let rewritten = Evaluator.elim_onepoint_and_split_binders original in
  check "onepoint/head: original is false in pinned background"
    (unsat (result (original :: pins)));
  check "onepoint/head: rewrite keeps independent function identity"
    (unsat (result (rewritten :: pins)));
  (* The same bad generic substitution in definition elimination can turn an
     invalid universally closed clause into a valid one. *)
  let clause = Formula.mk_or (Formula.neq vx vy) reads_x in
  let clause_rewritten = Evaluator.subst_var_definitions clause in
  let close phi = Formula.mk_forall [ (x, T_int.SInt); (y, T_int.SInt) ] phi in
  check "definition/head: original universal has a countermodel"
    (sat (result (Formula.mk_neg (close clause) :: pins)));
  check "definition/head: rewritten universal keeps a countermodel"
    (sat (result (Formula.mk_neg (close clause_rewritten) :: pins)));
  (* No FVar collision: ordinary scalar elimination remains useful. *)
  let safe =
    Formula.mk_exists [ (x, T_int.SInt) ]
      (Formula.mk_and (Formula.eq vx vy) (Formula.eq vx (T_int.zero ())))
  in
  check "onepoint/head: ordinary scalar case stays satisfiable"
    (sat (result [ Evaluator.elim_onepoint_and_split_binders safe ]));
  (* Append within onepoint_function_head_scope_tests, after adding a
     semicolon to its preceding check. Old generic substitution tries to
     read the numeral 0 as a function-variable name and raises. Safe refusal
     or an equivalent rewrite must instead preserve the semantic oracle. *)
  let numeral_onepoint =
    Formula.mk_exists [ (x, T_int.SInt) ]
      (Formula.mk_and (Formula.eq vx (T_int.zero ())) reads_x)
  in
  check "onepoint/head: numeral point neither crashes nor changes meaning"
    (try
       let rewritten = Evaluator.elim_onepoint_and_split_binders numeral_onepoint in
       unsat (result (rewritten :: pins))
     with exn when not (Common.Timer.is_async exn) -> false);
  let numeral_clause = Formula.mk_or (Formula.neq vx (T_int.zero ())) reads_x in
  check "definition/head: numeral point neither crashes nor changes validity"
    (try
       let rewritten = Evaluator.subst_var_definitions numeral_clause in
       sat (result (Formula.mk_neg (close rewritten) :: pins))
     with exn when not (Common.Timer.is_async exn) -> false)


(* Proposed API controls, suitable for test/function_substitution_scope.ml's
   check helper. No test/native execution made while preparing this snippet. *)
let pvs_signature_scope_tests () =
  let p = Ident.Tvar "pvs_scope_p" in
  let pp = Ident.tvar_to_pvar p in
  let sb = T_bool.SBool and si = T_int.SInt in
  let zero = T_int.zero () in
  let alias = Formula.mk_atom (Atom.mk_pvar_app pp [] []) in
  let unary = Formula.mk_atom (Atom.mk_pvar_app pp [si] [zero]) in
  let has_p phi = Set.mem (Formula.pvs_of phi) pp in
  let int_let = Formula.mk_let_formula p si zero alias in
  check "Int formula-let preserves independent nullary Boolean predicate"
    (has_p int_let);
  let quantified = Formula.forall [p,sb] int_let in
  check "smart forall retains Boolean binder whose alias is under an Int let"
    (match quantified with Formula.Bind (Formula.Forall,[(x,s)],_,_) ->
       Ident.tvar_equal x p && Term.is_bool_sort s | _ -> false);
  let bool_let = Formula.mk_let_formula p sb (T_bool.mk_false ()) unary in
  check "Bool formula-let preserves independent unary predicate"
    (has_p bool_let);
  check "Bool formula-let binds its own nullary alias"
    (not (has_p (Formula.mk_let_formula p sb (T_bool.mk_false ()) alias)));
  check "Int term-let preserves independent Boolean alias"
    (Set.mem (Term.pvs_of
       (Term.mk_let_term p si zero (Term.mk_fsym_app (T_bool.Formula alias) []))) pp);
  check "Bool term-let preserves independent unary predicate"
    (Set.mem (Term.pvs_of
       (Term.mk_let_term p sb (T_bool.mk_false ())
          (Term.mk_fsym_app (T_bool.Formula unary) []))) pp);
  let local : Formula.t Formula.def =
    {kind=Predicate.MuOrNu;name=Ident.Pvar "pvs_local";args=[p,si];body=unary} in
  check "Int local formal preserves independent unary predicate"
    (has_p (Formula.mk_letrec [local] (Formula.mk_true ())));
  check "Int Fixpoint formal preserves independent unary predicate"
    (Set.mem (Predicate.pvs_of (Predicate.Fixpoint local)) pp);
  let nullary_local : Formula.t Formula.def =
    {kind=Predicate.MuOrNu;name=pp;args=[];body=Formula.mk_true ()} in
  check "nullary local declaration preserves same-named free unary predicate"
    (has_p (Formula.mk_letrec [nullary_local] unary));
  check "nullary local declaration binds matching predicate alias"
    (not (has_p (Formula.mk_letrec [nullary_local] alias)));
  let arrow = Sort.mk_fun [si;sb] in
  check "Arrow binder binds matching unary predicate signature"
    (not (has_p (Formula.mk_bind Formula.Forall [p,arrow] unary)));
  check "Arrow binder preserves independent nullary alias"
    (has_p (Formula.mk_bind Formula.Forall [p,arrow] alias));
  check "Bool binder binds matching nullary alias"
    (not (has_p (Formula.mk_bind Formula.Forall [p,sb] alias)))

let scalar_shadow_domain_scope_tests check =
  let open Core in
  let open Ast in
  let open Ast.LogicOld in
  let x = Ident.Tvar "audit_shadow_domain_x" in
  let p = Ident.tvar_to_pvar x in
  let raw_bool = Term.mk_var x T_bool.SBool in
  let alias = Formula.mk_atom (Atom.mk_pvar_app p [] []) in
  let inner = Formula.mk_let_formula x T_int.SInt (T_int.zero ()) alias in
  let equation = Formula.eq raw_bool (T_bool.make true) in
  let original =
    Formula.mk_exists [ (x, T_bool.SBool) ] (Formula.mk_and equation inner)
  in
  let rewritten = Evaluator.elim_onepoint_and_split_binders original in
  check "shadow domain: onepoint does not leak outer Boolean alias"
    (not (Set.mem (Formula.pvs_of rewritten) p));
  let clause =
    Formula.mk_or (Formula.neq raw_bool (T_bool.make true)) inner
  in
  check "shadow domain: definition admission retains mismatched inner binder"
    (phys_equal clause (Evaluator.subst_var_definitions clause));
  (* Deleting the unused Int let is independent of generic substitution.
     Both expected formulas are Boolean tautologies. *)
  let manual_exists =
    Formula.mk_exists [ (x, T_bool.SBool) ]
      (Formula.mk_and equation alias)
  in
  let manual_clause =
    Formula.mk_forall [ (x, T_bool.SBool) ]
      (Formula.mk_or (Formula.neq raw_bool (T_bool.make true)) alias)
  in
  let valid phi =
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~fresh_solver:true
        ~id:None (FunEnv.mk_empty ()) [ Formula.mk_neg phi ]
    with `Unsat -> true | _ -> false
  in
  check "shadow domain: independent existential oracle is true" (valid manual_exists);
  check "shadow domain: independent clause oracle is valid" (valid manual_clause)

(* Optional counterpart for the complete unfolding guard. The body is closed
   modulo its Bool formal: the inner Int binder does not bind the Bool alias.
   Instantiating true must either preserve that identity or conservatively
   decline, rather than expose a free alias. *)
let unfold_shadow_domain_scope_tests check =
  let open Core in
  let open Ast in
  let open Ast.LogicOld in
  let x = Ident.Tvar "audit_unfold_shadow_domain_x" in
  let f = Ident.Tvar "audit_unfold_shadow_domain_f" in
  let alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar x) [] []) in
  let body =
    Term.mk_fsym_app
      (T_bool.Formula (Formula.mk_forall [ (x, T_int.SInt) ] alias)) []
  in
  let fenv =
    Map.Poly.singleton f
      ([ (x, T_bool.SBool) ], T_bool.SBool, body, false, Formula.mk_true ())
  in
  check "unfold shadow domain: definition legitimately closes the Boolean alias"
    (Evaluator.known_function_body_is_closed [ (x, T_bool.SBool) ] body);
  let query =
    Formula.eq
      (Term.mk_fvar_app f [ T_bool.SBool ] T_bool.SBool [ T_bool.make true ])
      (T_bool.make true)
  in
  check "unfold shadow domain: unsafe masking is declined"
    (Option.is_none (Evaluator.unfold_rec_apps ~fenv query))

let unfold_same_sort_shadow_control check =
  let open Core in
  let open Ast in
  let open Ast.LogicOld in
  let x = Ident.Tvar "audit_unfold_same_sort_x" in
  let f = Ident.Tvar "audit_unfold_same_sort_f" in
  let vx = Term.mk_var x T_int.SInt in
  let body =
    Term.mk_fsym_app
      (T_bool.Formula
         (Formula.mk_forall [ (x, T_int.SInt) ] (Formula.eq vx vx))) []
  in
  let fenv =
    Map.Poly.singleton f
      ([ (x, T_int.SInt) ], T_bool.SBool, body, false, Formula.mk_true ())
  in
  let query =
    Formula.eq
      (Term.mk_fvar_app f [ T_int.SInt ] T_bool.SBool [ T_int.zero () ])
      (T_bool.make true)
  in
  check "unfold shadow domain: safe same-sort shadow still unfolds correctly"
    (match Evaluator.unfold_rec_apps ~fenv query with
     | None -> false
     | Some residual ->
         match
           Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~fresh_solver:true
             ~id:None (FunEnv.mk_empty ()) [ Formula.mk_neg residual ]
         with `Unsat -> true | _ -> false)

let scalar_inline_scope_tests () =
  let si = T_int.SInt in
  let x = Ident.Tvar "audit_inline_head_x"
  and y = Ident.Tvar "audit_inline_head_y" in
  let vx = Term.mk_var x si and vy = Term.mk_var y si in
  let zero = T_int.zero () and one = T_int.one () in
  let app head = Term.mk_fvar_app head [si] si [zero] in
  let expected = app x in
  let pins = [Formula.eq expected one; Formula.eq (app y) zero] in
  let result phis = Z3Smt.Z3interface.check_sat_base
      ~timeout:(Some 1000) ~fresh_solver:true ~id:None (FunEnv.mk_empty ()) phis in
  let unsat = function `Unsat -> true | _ -> false in
  let term = Term.mk_let_term x si vy expected in
  let oracle = Term.elim_let term in
  check "let/head: independent let-elimination oracle preserves the head"
    (Poly.equal oracle expected);
  let mutant = Term.subst (Map.Poly.singleton x vy) expected in
  check "let/head: generic substitution changes the independent head"
    (Poly.equal mutant (app y));
  check "let/head: pinned oracle has value one"
    (unsat (result (Formula.neq oracle one :: pins)));
  check "let/head: pinned mutation does not have value one"
    (unsat (result (Formula.eq mutant one :: pins)));
  let rewritten = Evaluator.simplify_term term in
  check "term let/head: unsafe inlining keeps a let"
    (match rewritten with Term.LetTerm _ -> true | _ -> false);
  check "term let/head: pinned meaning is preserved"
    (unsat (result (Formula.neq (Term.elim_let rewritten) one :: pins)));
  check "term let/head: literal definition does not crash or change the head"
    (try
       let rewritten = Evaluator.simplify_term
           (Term.mk_let_term x si zero expected) in
       unsat (result (Formula.neq (Term.elim_let rewritten) one :: pins))
     with exn when not (Common.Timer.is_async exn) -> false);
  let formula = Formula.mk_let_formula x si vy (Formula.eq expected one) in
  let rewritten_formula = Evaluator.simplify formula in
  check "formula let/head: unsafe inlining keeps a let"
    (match rewritten_formula with Formula.LetFormula _ -> true | _ -> false);
  check "formula let/head: pinned meaning is preserved"
    (unsat (result (Formula.mk_neg (Formula.elim_let rewritten_formula) :: pins)));
  check "formula let/head: literal definition does not crash or change meaning"
    (try
       let rewritten = Evaluator.simplify
           (Formula.mk_let_formula x si zero (Formula.eq expected one)) in
       unsat (result (Formula.mk_neg (Formula.elim_let rewritten) :: pins))
     with exn when not (Common.Timer.is_async exn) -> false);
  let ordinary = Evaluator.simplify_term
      (Term.mk_let_term x si vy (T_int.mk_add vx one)) in
  check "term let/head: ordinary scalar inlining still fires"
    (match ordinary with Term.LetTerm _ -> false | _ -> true);
  check "term let/head: ordinary scalar result stays equivalent"
    (unsat (result [Formula.neq ordinary (T_int.mk_add vy one)]));
  let ordinary_formula = Evaluator.simplify
      (Formula.mk_let_formula x si vy (Formula.geq vx zero)) in
  check "formula let/head: ordinary scalar inlining still fires"
    (match ordinary_formula with Formula.LetFormula _ -> false | _ -> true);
  check "formula let/head: ordinary scalar result stays equivalent"
    (unsat (result [Formula.mk_neg
       (Formula.mk_iff ordinary_formula (Formula.geq vy zero))]));
  let condition = Formula.eq vx zero in
  let unsafe_body = T_bool.ifte condition expected zero in
  check "finite lambda/head: unsafe literal instantiation is refused"
    (Option.is_none (Evaluator.finite_array_of_lambda (x, si) si unsafe_body));
  let safe_body = T_bool.ifte condition (T_int.mk_add vx one) zero in
  (match Evaluator.finite_array_of_lambda (x, si) si safe_body with
  | None -> check "finite lambda/head: ordinary lowering remains active" false
  | Some arr ->
      check "finite lambda/head: ordinary lowering remains active" true;
      check "finite lambda/head: defined cell remains one"
        (unsat (result [Formula.neq (T_array.mk_select si si arr zero) one]));
      check "finite lambda/head: outside cell remains zero"
        (unsat (result [Formula.neq (T_array.mk_select si si arr one) zero])))

let let_refresh_scope_tests () =
  let sb = T_bool.SBool and si = T_int.SInt in
  let zero = T_int.zero () and one = T_int.one () in
  let result phis = Z3Smt.Z3interface.check_sat_base
      ~timeout:(Some 1000) ~fresh_solver:true ~id:None (FunEnv.mk_empty ()) phis in
  let unsat = function `Unsat -> true | _ -> false in
  let sat = function `Sat _ -> true | _ -> false in
  let alias x = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar x) [] []) in
  let alias_term x = T_bool.of_formula (alias x) in
  let fy = Ident.Tvar "let_refresh_bool_y"
  and fz = Ident.Tvar "let_refresh_bool_z" in
  let vy = Term.mk_var fy sb and vz = Term.mk_var fz sb in
  let scope = "#let_formula_refresh_" in
  let occupied = Ident.Tvar (scope ^ "0") in
  let formula_input free = Formula.mk_let_formula fz sb vy
      (Formula.exists [fy, sb]
         (Formula.and_of [Formula.neq vy (alias_term free); Formula.eq vz vz])) in
  let formula_methods =
    [ "ordinary", (fun _ phi -> Formula.elim_let phi);
      "unknown", (fun unknowns phi -> Formula.elim_let_with_unknowns unknowns phi) ] in
  check "let refresh: Boolean opposite witness is independent"
    (List.for_all [false; true] ~f:(fun b ->
         List.exists [false; true] ~f:(fun y -> not (Bool.equal y b))));
  List.iter formula_methods ~f:(fun (label, rewrite) ->
      let output = Ident.with_replayed_fresh_names ~scope (fun () ->
          rewrite (Set.Poly.singleton fy) (formula_input occupied)) in
      check (label ^ " formula let refresh: occupied draw skipped")
        (match output with
        | Formula.Bind (Formula.Exists, (x, _) :: _, _, _) ->
            not (Ident.tvar_equal x occupied)
        | _ -> false);
      check (label ^ " formula let refresh: Boolean meaning preserved")
        (unsat (result [Formula.mk_neg output]));
      check (label ^ " formula let refresh: free alias remains free")
        (Set.mem (Formula.pvs_of output) (Ident.tvar_to_pvar occupied)));
  let bad_bool = Formula.exists [occupied, sb]
      (Formula.neq (Term.mk_var occupied sb) (alias_term occupied)) in
  check "formula let refresh: old captured Boolean mutation is false"
    (unsat (result [bad_bool]));
  let independent = Ident.Tvar "let_refresh_bool_independent" in
  let ordinary_output = Ident.with_replayed_fresh_names ~scope (fun () ->
      Formula.elim_let (formula_input independent)) in
  check "formula let refresh: ordinary first draw retained"
    (match ordinary_output with
    | Formula.Bind (Formula.Exists, (x, _) :: _, _, _) -> Ident.tvar_equal x occupied
    | _ -> false);
  check "formula let refresh: ordinary control remains true"
    (unsat (result [Formula.mk_neg ordinary_output]));
  let hy = Ident.Tvar "let_refresh_head_y"
  and hz = Ident.Tvar "let_refresh_head_z" in
  let hv = Term.mk_var hy si in
  let app x = Term.mk_fvar_app x [si] si [zero] in
  let hscope = "#let_formula_head_" in
  let generated = Ident.Tvar (hscope ^ "0") in
  let head_pins = [Formula.eq (app hy) one; Formula.eq (app generated) zero] in
  let head_input = Formula.mk_let_formula hz si hv
      (Formula.exists [hy, si]
         (Formula.and_of [Formula.geq hv zero; Formula.eq (app hy) one])) in
  check "formula let refresh: independent head pins are consistent"
    (sat (result head_pins));
  List.iter formula_methods ~f:(fun (label, rewrite) ->
      let output = Ident.with_replayed_fresh_names ~scope:hscope (fun () ->
          rewrite (Set.Poly.singleton hy) head_input) in
      check (label ^ " formula let refresh: independent head keeps its value")
        (unsat (result (Formula.mk_neg output :: head_pins)));
      check (label ^ " formula let refresh: independent head is not renamed")
        (Set.exists (Formula.funsyms_of output) ~f:(function
          | FVar (head, _, _) -> Ident.tvar_equal head hy
          | _ -> false)));
  let head_mutant = Formula.exists [generated, si]
      (Formula.and_of [Formula.geq (Term.mk_var generated si) zero;
                      Formula.eq (app generated) one]) in
  check "formula let refresh: old head mutation changes the pinned result"
    (unsat (result (head_mutant :: head_pins)));
  let term_methods =
    [ "ordinary", (fun _ term -> Term.elim_let term);
      "unknown", (fun unknowns term -> Term.elim_let_with_unknowns unknowns term) ] in
  let term_head = Term.mk_let_term hz si hv
      (T_array.mk_lambda (hy, si) si (app hy)) in
  List.iter term_methods ~f:(fun (label, rewrite) ->
      let output = rewrite (Set.Poly.singleton hy) term_head in
      check (label ^ " term let refresh: independent lambda head is unchanged")
        (match output with
        | Term.FunApp (T_array.ALambda _, [body], _) -> Poly.equal body (app hy)
        | _ -> false);
      let pin = Formula.eq (app hy) one in
      check (label ^ " term let refresh: independent lambda value is preserved")
        (unsat (result [pin; Formula.neq (T_array.mk_select si si output zero) one])));
  let term_input free = Term.mk_let_term fz sb vy
      (T_array.mk_lambda (fy, sb) sb
         (T_bool.of_formula (Formula.neq vy (alias_term free)))) in
  List.iter term_methods ~f:(fun (label, rewrite) ->
      let next = Ident.Tvar
          (Ident.default_tvar_prefix ^ Int.to_string (Atomic.get Ident.tvar_count)) in
      let output = rewrite (Set.Poly.singleton fy) (term_input next) in
      check (label ^ " term let refresh: full-name reservation skips free alias")
        (match output with
        | Term.FunApp (T_array.ALambda ((x, _), _), _, _) ->
            not (Ident.tvar_equal x next)
        | _ -> false);
      check (label ^ " term let refresh: free alias survives the lambda")
        (Set.mem (Term.pvs_of output) (Ident.tvar_to_pvar next));
      let index = T_bool.of_formula (Formula.mk_neg (alias next)) in
      check (label ^ " term let refresh: opposite Boolean index reads true")
        (unsat (result [Formula.eq
           (T_array.mk_select sb sb output index) (T_bool.mk_false ())])));
  let next = Ident.Tvar
      (Ident.default_tvar_prefix ^ Int.to_string (Atomic.get Ident.tvar_count)) in
  let output = Term.elim_let (term_input independent) in
  check "term let refresh: ordinary prefixed first draw retained"
    (match output with
    | Term.FunApp (T_array.ALambda ((x, _), _), _, _) -> Ident.tvar_equal x next
    | _ -> false);
  check "term let refresh: ordinary opposite-index control remains true"
    (unsat (result [Formula.eq
       (T_array.mk_select sb sb output
          (T_bool.of_formula (Formula.mk_neg (alias independent))))
       (T_bool.mk_false ())]))

let let_domain_scope_tests () =
  let p = Ident.Tvar "let_domain_p" and q = Ident.Tvar "let_domain_q" in
  let alias x = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar x) [] []) in
  let qv = Term.mk_var q T_bool.SBool in
  let methods =
    ["ordinary", (fun phi -> Formula.elim_let phi);
     "unknown", (fun phi -> Formula.elim_let_with_unknowns (Set.Poly.singleton q) phi)] in
  List.iter methods ~f:(fun (label, rewrite) ->
      let independent = Formula.mk_let_formula p T_int.SInt (Term.mk_var q T_int.SInt) (alias p) in
      check (label ^ " let domains: Int definition preserves independent Bool alias")
        (try Poly.equal (rewrite independent) (alias p)
         with exn when not (Common.Timer.is_async exn) -> false);
      let input = Formula.mk_let_formula p T_bool.SBool qv
          (Formula.mk_exists [p, T_int.SInt] (alias p)) in
      check (label ^ " let domains: Int binder does not mask Bool substitution")
        (try let output = rewrite input in
          Set.mem (Formula.fvs_of output) q
          && not (Set.mem (Formula.pvs_of output) (Ident.tvar_to_pvar p))
         with exn when not (Common.Timer.is_async exn) -> false));
  let result phis = Z3Smt.Z3interface.check_sat_base
      ~timeout:(Some 1000) ~fresh_solver:true ~id:None (FunEnv.mk_empty ()) phis in
  List.iter methods ~f:(fun (label, rewrite) ->
      let output = rewrite (Formula.mk_let_formula p T_bool.SBool qv
          (Formula.mk_exists [p, T_int.SInt] (alias p))) in
      check (label ^ " let domains: false Boolean value stays false")
        (match result [output; Formula.eq qv (T_bool.mk_false ())] with
         | `Unsat -> true | _ -> false);
      check (label ^ " let domains: true Boolean value stays satisfiable")
        (match result [output; Formula.eq qv (T_bool.mk_true ())] with
         | `Sat _ -> true | _ -> false));
  let r = Ident.Tvar "let_domain_inner_r" in
  let nested inner = Formula.mk_let_formula p T_bool.SBool qv
      (Formula.mk_let_formula p T_int.SInt inner (alias p)) in
  let nested_variable = nested (Term.mk_var r T_int.SInt) in
  let nested_outputs =
    [ "ordinary nested", Formula.elim_let nested_variable;
      "unknown nested", Formula.elim_let_with_unknowns
        (Set.Poly.of_list [q; r]) nested_variable;
      "unknown kept", Formula.elim_let_with_unknowns
        (Set.Poly.singleton q) (nested (T_int.zero ())) ] in
  List.iter nested_outputs ~f:(fun (label, output) ->
      check (label ^ " let domains: outer Boolean remains independent")
        (Set.mem (Formula.fvs_of output) q
         && not (Set.mem (Formula.pvs_of output) (Ident.tvar_to_pvar p)));
      check (label ^ " let domains: false outer Boolean remains false")
        (match result [output; Formula.eq qv (T_bool.mk_false ())] with
         | `Unsat -> true | _ -> false));
  let raw = Term.mk_var p T_int.SInt in
  let mixed = Formula.mk_exists [p, T_bool.SBool]
      (Formula.mk_and (alias p) (Formula.eq raw (T_int.zero ()))) in
  let output = Formula.elim_let
      ~map:(Map.Poly.singleton p (T_int.zero ())) mixed in
  check "let domains: Boolean refresh leaves independent Int occurrence substitutable"
    (not (Set.mem (Formula.fvs_of output) p));
  let input = Term.mk_var p T_bool.SBool in
  check "let domains: differently typed raw map entry is ignored"
    (Poly.equal (Term.elim_let ~map:(Map.Poly.singleton p (T_int.zero ())) input) input)

let alpha_let_scope_tests () =
  let p = Ident.Tvar "alpha_let_p" and q = Ident.Tvar "alpha_let_q" in
  let si = T_int.SInt and sb = T_bool.SBool in
  let alias x = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar x) [] []) in
  let result phis = Z3Smt.Z3interface.check_sat_base
      ~timeout:(Some 1000) ~fresh_solver:true ~id:None (FunEnv.mk_empty ()) phis in
  let unsat = function `Unsat -> true | _ -> false in
  (* Int is nonempty: remove only quantifiers whose exact sorted variable
     is absent, so the native encoder need not share a name across domains. *)
  let rec erase_vacuous_int = function
    | Formula.Bind ((Formula.Exists | Formula.Forall) as binder, bounds, body, info) ->
        let body = erase_vacuous_int body in
        let used = Formula.term_sort_env_of body in
        let bounds = List.filter bounds ~f:(fun (x,sort) ->
            not (Poly.equal sort si) || Set.mem used (x,sort)) in
        if List.is_empty bounds then body
        else Formula.mk_bind ~info binder bounds body
    | Formula.UnaryOp (op,body,info) ->
        Formula.mk_unop ~info op (erase_vacuous_int body)
    | Formula.BinaryOp (op,left,right,info) ->
        Formula.mk_binop ~info op (erase_vacuous_int left) (erase_vacuous_int right)
    | phi -> phi in
  let pinned_false expected output =
    try unsat (result [Formula.mk_neg (alias expected); erase_vacuous_int output])
    with exn when not (Common.Timer.is_async exn) -> false in
  let methods =
    [ "formula", (fun phi -> Formula.alpha_rename_let phi);
      "term", (fun phi ->
        let input = match phi with
          | Formula.LetFormula (x,sort,def,body,_) ->
              Term.mk_let_term x sort def (T_bool.of_formula body)
          | _ -> T_bool.of_formula phi in
        T_bool.let_formula (Term.elim_let (Term.alpha_rename_let input))) ] in
  List.iter methods ~f:(fun (label, rename) ->
      let cases =
        [ "independent alias", Formula.mk_let_formula p si (T_int.zero ()) (alias p), p;
          "different-sort binder", Formula.mk_let_formula p sb (Term.mk_var q sb)
            (Formula.mk_exists [p,si] (alias p)), q;
          "nested different-sort let", Formula.mk_let_formula p sb (Term.mk_var q sb)
            (Formula.mk_let_formula p si (T_int.zero ()) (alias p)), q ] in
      List.iter cases ~f:(fun (name, input, expected) ->
          let output = Formula.elim_let (rename input) in
          check (label ^ " alpha let: " ^ name ^ " keeps alias")
            (Set.mem (Formula.pvs_of output) (Ident.tvar_to_pvar expected)
             || Set.mem (Formula.fvs_of output) expected);
          check (label ^ " alpha let: " ^ name ^ " pinned false")
            (pinned_false expected output)));
  let app = Term.mk_fvar_app p [si] si [T_int.zero ()] in
  let output = Formula.alpha_rename_let
      (Formula.mk_let_formula p si (T_int.zero ())
        (Formula.eq app (T_int.zero ()))) in
  check "alpha let: scalar binder preserves independent unary function head"
    (match output with
    | Formula.LetFormula (_,_,_,Formula.Atom
        (Atom.App (_,Term.FunApp (FVar (x,_,_),_,_) :: _,_),_),_) ->
        Ident.tvar_equal x p
    | _ -> false);
  let shadow = Formula.alpha_rename_let
      (Formula.mk_let_formula p sb (T_bool.mk_false ())
        (Formula.mk_exists [p,sb] (alias p))) in
  check "alpha let: matching Boolean binder shadows the outer let"
    (match shadow with
    | Formula.LetFormula (_,_,_,Formula.Bind (_,[(x,_)],body,_),_) ->
        Ident.tvar_equal x p
        && Set.mem (Formula.pvs_of body) (Ident.tvar_to_pvar p)
    | _ -> false);
  let next = Ident.Tvar
      (Ident.default_tvar_prefix ^ Int.to_string (Atomic.get Ident.tvar_count)) in
  let input = Formula.mk_let_formula p sb (T_bool.mk_true ()) (alias next) in
  let output = Formula.alpha_rename_let input in
  check "alpha let: full-name reservation skips independent Boolean alias"
    (match output with Formula.LetFormula (x,_,_,_,_) ->
       not (Ident.tvar_equal x next) | _ -> false);
  check "alpha let: reserved independent Boolean alias stays false"
    (pinned_false next (Formula.elim_let output));
  let next = Ident.Tvar
      (Ident.default_tvar_prefix ^ Int.to_string (Atomic.get Ident.tvar_count)) in
  let output = Formula.alpha_rename_let
      (Formula.mk_let_formula p sb (T_bool.mk_true ()) (alias p)) in
  check "alpha let: noncolliding first fresh draw is preserved"
    (match output with Formula.LetFormula (x,_,_,_,_) ->
       Ident.tvar_equal x next | _ -> false)

let refresh_scope_tests () =
  let x = Ident.Tvar "refresh_scope_x" in
  let si = T_int.SInt and sb = T_bool.SBool in
  let zero = T_int.zero () and one = T_int.one () in
  let raw name = Term.mk_var name si in
  let app name = Term.mk_fvar_app name [si] si [zero] in
  let alias name = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar name) [] []) in
  let input = Formula.eq (T_int.mk_add (raw x) (app x)) zero in
  let senv = Map.Poly.singleton x si in
  let result phis = Z3Smt.Z3interface.check_sat_base
      ~timeout:(Some 1000) ~fresh_solver:true ~id:None (FunEnv.mk_empty ()) phis in
  let unsat phis = try match result phis with `Unsat -> true | _ -> false
    with exn when not (Common.Timer.is_async exn) -> false in
  let sat phis = try match result phis with `Sat _ -> true | _ -> false
    with exn when not (Common.Timer.is_async exn) -> false in
  check "refresh: original active scalar/function fixture is false"
    (unsat [Formula.eq (raw x) zero; Formula.eq (app x) one; input]);
  let methods =
    [ "formula", (fun () -> Formula.refresh_tvar (senv,input));
      "atom", (fun () ->
        let atm = match input with Formula.Atom (atm,_) -> atm | _ -> assert false in
        let env,atm = Atom.refresh_tvar (senv,atm) in env,Formula.mk_atom atm);
      "except", (fun () ->
        (* Known background heads are absent from the scalar refresh set. *)
        let was_defined = Hash_set.mem defined_fvars x in
        Hash_set.add defined_fvars x;
        Exn.protect ~f:(fun () -> Formula.refresh_except Set.Poly.empty input)
          ~finally:(fun () -> if not was_defined then Hash_set.remove defined_fvars x)) ] in
  List.iter methods ~f:(fun (label,rewrite) ->
      let env,output = rewrite () in
      let fresh = fst (List.hd_exn (Map.Poly.to_alist env)) in
      check (label ^ " refresh: independent function head survives")
        (Set.exists (Formula.fvar_apps_of output) ~f:(function
          | Term.FunApp (FVar (name,_,_),_,_) -> Ident.tvar_equal name x
          | _ -> false));
      check (label ^ " refresh: pinned original function remains false")
        (unsat [Formula.eq (raw fresh) zero; Formula.eq (app x) one;
          Formula.eq (app fresh) zero; output]));
  let env,output = Formula.refresh_tvar (senv,Formula.eq (raw x) zero) in
  let fresh = fst (List.hd_exn (Map.Poly.to_alist env)) in
  check "refresh: matching scalar is renamed"
    (Poly.equal output (Formula.eq (raw fresh) zero));
  let scoped = Formula.mk_exists [x,si] (alias x) in
  let _,output = Formula.refresh_tvar (Map.Poly.singleton x sb,scoped) in
  check "refresh: Int binder does not mask free Boolean alias"
    (not (Set.mem (Formula.pvs_of output) (Ident.tvar_to_pvar x)));
  let next = Ident.Tvar
      (Ident.default_tvar_prefix ^ Int.to_string (Atomic.get Ident.tvar_count)) in
  let input = Formula.neq (Term.mk_var x sb) (Term.mk_var next sb) in
  let env,output = Formula.refresh_tvar (Map.Poly.singleton x sb,input) in
  let fresh = fst (List.hd_exn (Map.Poly.to_alist env)) in
  check "refresh: fresh binder avoids independent free scalar"
    (not (Ident.tvar_equal fresh next));
  check "refresh: collision fixture originally satisfiable"
    (sat [Formula.mk_exists [x,sb] input]);
  check "refresh: collision fixture remains satisfiable"
    (sat [Formula.mk_exists [fresh,sb] output]);
  let next = Ident.Tvar
      (Ident.default_tvar_prefix ^ Int.to_string (Atomic.get Ident.tvar_count)) in
  let env,_ = Formula.refresh_tvar (senv,Formula.eq (raw x) zero) in
  check "refresh: noncolliding first draw retained"
    (Ident.tvar_equal (fst (List.hd_exn (Map.Poly.to_alist env))) next)

let insert_let_scope_tests () =
  let x = Ident.Tvar "insert_scope_x" and p = Ident.Tvar "insert_scope_P" in
  let si = T_int.SInt and sb = T_bool.SBool in
  let zero = T_int.zero () and one = T_int.one () in
  let raw x sort = Term.mk_var x sort in
  let app x = Term.mk_fvar_app x [si] si [zero] in
  let alias x = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar x) [] []) in
  let result phis = Z3Smt.Z3interface.check_sat_base
      ~timeout:(Some 1000) ~fresh_solver:true ~id:None (FunEnv.mk_empty ()) phis in
  let unsat phis = try match result phis with `Unsat -> true | _ -> false
    with exn when not (Common.Timer.is_async exn) -> false in
  let sat phis = try match result phis with `Sat _ -> true | _ -> false
    with exn when not (Common.Timer.is_async exn) -> false in
  let fresh_name () = Ident.Tvar
      (Ident.default_tvar_prefix ^ Int.to_string (Atomic.get Ident.tvar_count)) in
  let fixture name = match name with
    | "capture" ->
        let b = fresh_name () in
        si,zero,T_int.mk_add (raw x si) (raw b si),zero,
        [Formula.eq (raw b si) one]
    | "head" ->
        si,zero,T_int.mk_add (raw x si) (app x),zero,
        [Formula.eq (app x) one]
    | _ -> sb,T_bool.mk_false (),T_bool.of_formula (alias x),T_bool.mk_false (),
        [alias x] in
  let pins_for output pins =
    Set.fold (Formula.fvar_apps_of output) ~init:pins ~f:(fun pins term ->
      match term with
      | Term.FunApp (FVar (name,_,_),_,_) when not (Ident.tvar_equal name x) ->
          Formula.eq term zero :: pins
      | _ -> pins) in
  let methods =
    [ "term", (fun sort def term target ->
          Formula.eq (Term.insert_let_term x sort def Dummy term) target);
      "formula", (fun sort def term target ->
          Formula.insert_let_formula x sort def Dummy (Formula.eq term target)) ] in
  List.iter methods ~f:(fun (label,insert) ->
    List.iter ["capture";"head";"alias"] ~f:(fun name ->
      let sort,def,term,target,pins = fixture name in
      let original = Formula.elim_let
          (Formula.mk_let_formula x sort def (Formula.eq term target)) in
      let output = Formula.elim_let (insert sort def term target) in
      let pins = pins_for output pins in
      check (label ^ " insertion: " ^ name ^ " original oracle is consistent")
        (sat pins);
      check (label ^ " insertion: " ^ name ^ " preserves pinned meaning")
        (unsat (Formula.mk_xor original output :: pins))));
  let methods =
    [ "cnf", (fun env phi -> Formula.cnf_of env phi), true;
      "dnf", (fun env phi -> Formula.dnf_of env phi), false ] in
  List.iter methods ~f:(fun (label,convert,is_cnf) ->
    List.iter ["capture";"head";"alias"] ~f:(fun name ->
      let sort,def,term,target,pins = fixture name in
      let pred arg = Formula.mk_atom
          (Atom.mk_pvar_app (Ident.tvar_to_pvar p) [sort] [arg]) in
      let env = Map.Poly.singleton p (Sort.mk_fun [sort;sb]) in
      let input = Formula.mk_let_formula x sort def (pred term) in
      let clauses = convert env input in
      let output = Set.to_list clauses |> List.map ~f:(fun (ps,ns,phi) ->
          let phis = phi ::
              (List.map (Set.to_list ps) ~f:Formula.mk_atom)
              @ List.map (Set.to_list ns) ~f:(fun atm ->
                  Formula.mk_neg (Formula.mk_atom atm)) in
          if is_cnf then Formula.or_of phis else Formula.and_of phis)
        |> (if is_cnf then Formula.and_of else Formula.or_of)
        |> Formula.elim_let in
      let z = Ident.Tvar "insert_scope_z" in
      let meaning = Formula.mk_forall [z,sort]
          (Formula.mk_iff (pred (raw z sort)) (Formula.eq (raw z sort) target)) in
      let original = Formula.elim_let input in
      let pins = meaning :: pins_for output pins in
      check (label ^ " insertion: " ^ name ^ " original oracle is consistent")
        (sat pins);
      check (label ^ " insertion: " ^ name ^ " preserves pinned meaning")
        (unsat (Formula.mk_xor original output :: pins))));
  let next = fresh_name () in
  let output = Term.insert_let_term x si zero Dummy (raw x si) in
  check "term insertion: noncolliding first draw retained"
    (match output with Term.LetTerm (name,_,_,_,_) -> Ident.tvar_equal name next
     | _ -> false);
  let next = fresh_name () in
  let output = Formula.insert_let_formula x si zero Dummy (Formula.eq (raw x si) zero) in
  check "formula insertion: noncolliding first draw retained"
    (match output with Formula.LetFormula (name,_,_,_,_) -> Ident.tvar_equal name next
     | _ -> false)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--insert-let-only") then (
    insert_let_scope_tests ();
    printf "substitution_insert_let: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  insert_let_scope_tests ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--refresh-scope-only") then (
    refresh_scope_tests ();
    printf "substitution_refresh_scope: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  refresh_scope_tests ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--alpha-let-only") then (
    alpha_let_scope_tests ();
    printf "substitution_alpha_let: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  alpha_let_scope_tests ();
  let_domain_scope_tests ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--let-domain-only") then (
    printf "substitution_let_domains: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--let-refresh-only") then (
    let_refresh_scope_tests ();
    printf "substitution_let_refresh: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--inline-scope-only") then (
    scalar_inline_scope_tests ();
    printf "substitution_inline_scope: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  scalar_inline_scope_tests ();
  let_refresh_scope_tests ();
  onepoint_function_head_scope_tests check;
  scalar_shadow_domain_scope_tests check;
  unfold_shadow_domain_scope_tests check;
  unfold_same_sort_shadow_control check;
  pvs_signature_scope_tests ();
  printf "substitution_consumers_scope: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
