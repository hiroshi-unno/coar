open Core
let ok = ref 0
let bad = ref 0
let check name cond = if cond then incr ok else (incr bad; printf "FAIL %s\n" name)
(* Intended integration: a native scope regression target linking core,
   CoAR.ast and CoAR.z3Smt (or reuse an existing Z3-linked scope target).
   The old random reference in clause_definitions_linear shares the buggy
   occurs collector, so it is not used as the semantic oracle here. *)
let clause_definition_scope_tests check =
  let open Core in
  let open Ast in
  let open Ast.LogicOld in
  let x = Ident.Tvar "audit_clause_scope_x" in
  let vx = Term.mk_var x T_int.SInt in
  let zero = T_int.zero () and one = T_int.from_int 1 in
  let unused_local =
    { Formula.kind = Predicate.MuOrNu;
      name = Ident.tvar_to_pvar x;
      args = [];
      body = Formula.mk_false () }
  in
  let plain_condition = Formula.eq vx zero in
  let local_condition = Formula.mk_letrec [ unused_local ] plain_condition in
  let rhs condition =
    T_bool.mk_if_then_else (T_bool.of_formula condition) one zero
  in
  let local_rhs = rhs local_condition in
  let manual_rhs = rhs plain_condition in
  (* x=t(x) has no solution: at x=0 its RHS is 1; away from 0 its
     RHS is 0. Therefore x!=t(x) is valid over every integer x. *)
  let false_atom = Formula.eq zero one in
  let clause term = Formula.mk_or (Formula.neq vx term) false_atom in
  let original = clause local_rhs in
  let rewritten = Evaluator.subst_var_definitions original in
  check "clause scope: local predicate does not hide free scalar in RHS"
    (Set.mem (Term.tvs_of local_rhs) x);
  check "clause scope: cyclic definition is not eliminated"
    (phys_equal original rewritten);
  let native_unsat phis =
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~fresh_solver:true
        ~id:None (FunEnv.mk_empty ()) phis
    with `Unsat -> true | _ -> false
  in
  (* Independent oracle: delete only the unused local predicate declaration.
     No LetRec is passed to native conversion, which does not support it. *)
  check "clause scope: manual original universal is valid"
    (native_unsat
       [ Formula.mk_neg
           (Formula.mk_forall [ (x, T_int.SInt) ] (clause manual_rhs)) ]);
  check "clause scope: incorrect retained disjunct is false"
    (native_unsat [ false_atom ]);
  check "clause scope: manual RHS has no integer fixed point"
    (native_unsat [ Formula.eq vx manual_rhs ]);
  (* An unrelated formal-free definition remains admissible. *)
  let safe = Formula.mk_or (Formula.neq vx one) false_atom in
  check "clause scope: ordinary acyclic definition remains eliminated"
    (Stdlib.( = ) (Evaluator.subst_var_definitions safe) false_atom)

let onepoint_local_predicate_scope_tests check =
  let open Core in
  let open Ast in
  let open Ast.LogicOld in
  let x = Ident.Tvar "audit_onepoint_scope_x" in
  let vx = Term.mk_var x T_int.SInt in
  let raw_body = Formula.eq vx (T_int.zero ()) in
  let def body =
    { Formula.kind = Predicate.MuOrNu;
      name = Ident.tvar_to_pvar x;
      args = [];
      body }
  in
  let letrec_body = Formula.mk_letrec [ def (Formula.mk_false ()) ] raw_body in
  let fixpoint_body =
    Formula.mk_atom (Atom.mk_app (Predicate.Fixpoint (def raw_body)) [])
  in
  let retains_outer_int_binder = function
    | Formula.Bind (Formula.Forall, [ (name, T_int.SInt) ], _, _) ->
        Ident.tvar_equal name x
    | _ -> false
  in
  List.iter [ "LetRec", letrec_body; "Fixpoint", fixpoint_body ]
    ~f:(fun (tag, body) ->
      check (tag ^ ": scalar x remains free below local predicate declaration")
        (Set.mem (Formula.tvs_of body) x);
      let original = Formula.mk_forall [ (x, T_int.SInt) ] body in
      let rewritten = Evaluator.elim_onepoint_and_split_binders original in
      check (tag ^ ": onepoint keeps the semantically used outer Int binder")
        (retains_outer_int_binder rewritten));
  (* Separate oracle, with the unused local predicate removed (LetRec case)
     or the nonrecursive constant-in-self fixed point evaluated (Fixpoint
     case): both bodies are exactly raw x=0. No unsupported local predicate
     is sent to the native solver. *)
  check "onepoint scope: independent universally closed oracle is false"
    (match
       Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~fresh_solver:true
         ~id:None (FunEnv.mk_empty ())
         [ Formula.mk_forall [ (x, T_int.SInt) ] raw_body ]
     with `Unsat -> true | _ -> false);
  check "onepoint scope: escaped body is true at free x=0"
    (Formula.is_true
       (Evaluator.simplify
          (Formula.subst (Map.Poly.singleton x (T_int.zero ())) raw_body)))

let () =
  clause_definition_scope_tests check;
  onepoint_local_predicate_scope_tests check;
  printf "local_predicate_free_vars: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
