(* Plain SMT must retain all Boolean and integer defining equations, including
   definitions unused by its assertions: Z3's native recursive definitions
   constrain a function only where a query applies it, so an uncalled definition
   with no model was answered sat. Boolean oracles enumerate tables independently
   of the AST evaluator and Z3; integer oracles use cancellation or explicit total
   interpretations. *)
open Core
open Ast
open Ast.LogicOld

module Solver = Z3Smt.Solver.Make (struct
  let config = Z3Smt.Config.{ verbose = false }
end)

let ok = ref 0
let bad = ref 0

let check label cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" label)

let var s = Ident.Tvar s
let bsort = T_bool.SBool
let xt = Term.mk_var (var "x") bsort
let pt = Term.mk_var (var "p") bsort
let params = [ (var "x", bsort) ]

let app name args =
  Term.mk_fsym_app
    (FVar (var name, List.map args ~f:(fun _ -> bsort), bsort))
    args

let entry ?(args = params) body = (args, bsort, body, true, Formula.mk_true ())

let env entries =
  Map.Poly.of_alist_exn (List.map entries ~f:(fun (s, e) -> (var s, e)))

let bit mask n = mask land (1 lsl n) <> 0
let values = [ false; true ]
let tables = List.range 0 4

let term_table mask a b =
  T_bool.mk_if_then_else a
    (T_bool.mk_if_then_else b
       (T_bool.make (bit mask 3))
       (T_bool.make (bit mask 2)))
    (T_bool.mk_if_then_else b
       (T_bool.make (bit mask 1))
       (T_bool.make (bit mask 0)))

let table_value mask a b = bit mask ((if a then 2 else 0) + if b then 1 else 0)
let table_cell tab x = bit tab (if x then 1 else 0)

let solve fenv phi =
  let saved = get_fenv () in
  Exn.protect
    ~finally:(fun () -> set_fenv saved)
    ~f:(fun () ->
      set_fenv fenv;
      match Solver.solve phi with
      | Ok (SMT.Problem.Sat _) -> Some true
      | Ok SMT.Problem.Unsat -> Some false
      | _ -> None)

let verdict label fenv phi expected =
  let run label fenv =
    let got = solve fenv phi in
    let answer = function
      | Some true -> "sat"
      | Some false -> "unsat"
      | None -> "undecided"
    in
    printf "CASE %s expected=%s got=%s\nENV %s\nPHI %s\n%!" label
      (answer (Some expected)) (answer got) (FunEnv.str_of fenv)
      (Formula.str_of phi);
    check label (Option.equal Bool.equal got (Some expected))
  in
  run label fenv;
  (* Adding an independent satisfiable equation preserves the exact oracle.
     Exercise the mixed guard on every old finite-table/called/scope control. *)
  if Z3Smt.Z3interface.supports_boolean_equations fenv then
    let x = var "aux_integer_parameter" in
    let fenv =
      Map.Poly.add_exn fenv
        ~key:(var "aux_integer_identity")
        ~data:
          ( [ (x, T_int.SInt) ],
            T_int.SInt,
            Term.mk_var x T_int.SInt,
            true,
            Formula.mk_true () )
    in
    run (label ^ " plus integer identity") fenv

let integer_controls () =
  let isort = T_int.SInt in
  let ix = Term.mk_var (var "x") isort in
  let ip = Term.mk_var (var "p") isort in
  let iargs = [ (var "x", isort) ] in
  let ientry ?(args = iargs) body =
    (args, isort, body, true, Formula.mk_true ())
  in
  let iapp ?(sorts = [ isort ]) name args =
    Term.mk_fsym_app (FVar (var name, sorts, isort)) args
  in
  let bool_identity = ("b", entry (app "b" [ xt ])) in
  let bool_bad = ("b", entry (T_bool.negate (app "b" [ xt ]))) in
  for delta = -3 to 3 do
    let plus t = T_int.mk_add t (T_int.from_int delta) in
    let self = ("f", ientry (plus (iapp "f" [ ix ]))) in
    (* f(0)=f(0)+delta iff delta=0; zero has a constant-zero model. *)
    verdict
      (sprintf "integer feedback %d" delta)
      (env [ self ]) (Formula.mk_true ()) (delta = 0);
    verdict
      (sprintf "integer feedback %d plus Boolean identity" delta)
      (env [ self; bool_identity ])
      (Formula.mk_true ()) (delta = 0);
    verdict
      (sprintf "integer feedback %d plus Boolean contradiction" delta)
      (env [ self; bool_bad ])
      (Formula.mk_true ()) false;
    verdict
      (sprintf "integer nullary feedback %d" delta)
      (env [ ("f", ientry ~args:[] (plus (iapp ~sorts:[] "f" []))) ])
      (Formula.mk_true ()) (delta = 0);
    verdict
      (sprintf "integer mutual feedback %d" delta)
      (env
         [
           ("f", ientry (plus (iapp "g" [ ix ])));
           ("g", ientry (iapp "f" [ ix ]));
         ])
      (Formula.mk_true ()) (delta = 0);
    verdict
      (sprintf "integer fixed global %d" delta)
      (env [ ("f", ientry (T_int.mk_add (iapp "f" [ ix ]) ip)) ])
      (Formula.eq ip (T_int.from_int delta))
      (delta = 0);
    (* The true Boolean cell alone refutes a nonzero increment. *)
    let call = iapp ~sorts:[ bsort ] "f" [ xt ] in
    verdict
      (sprintf "Boolean argument integer feedback %d" delta)
      (env
         [
           ( "f",
             ientry ~args:params (T_bool.mk_if_then_else xt (plus call) call) );
         ])
      (Formula.mk_true ()) (delta = 0);
    let args = [ (var "x", isort); (var "p", bsort) ] in
    let bp = Term.mk_var (var "p") bsort in
    verdict
      (sprintf "mixed arguments integer feedback %d" delta)
      (env
         [
           ( "f",
             ientry ~args (plus (iapp ~sorts:[ isort; bsort ] "f" [ ix; bp ]))
           );
         ])
      (Formula.mk_true ()) (delta = 0)
  done;
  let inc = env [ ("f", ientry (T_int.mk_add ix (T_int.from_int 1))) ] in
  let call = iapp "f" [ T_int.from_int 4 ] in
  verdict "called integer acyclic agrees" inc
    (Formula.eq call (T_int.from_int 5))
    true;
  verdict "called integer acyclic refutes wrong value" inc
    (Formula.eq call (T_int.from_int 4))
    false;
  let bi = Term.mk_fsym_app (FVar (var "b", [ isort ], bsort)) [ ix ] in
  verdict "integer argument Boolean self-negation"
    (env [ ("b", entry ~args:iargs (T_bool.negate bi)) ])
    (Formula.mk_true ()) false;
  verdict "integer argument Boolean identity"
    (env [ ("b", entry ~args:iargs bi) ])
    (Formula.mk_true ()) true;
  let saved_pruning = Z3Smt.Z3interface.reached_functions_only () in
  let saved_pooling = Atomic.get Z3Smt.Z3interface.clean_reset_pool in
  Atomic.set Z3Smt.Z3interface.declare_reached_functions_only true;
  Z3Smt.Z3interface.set_clean_reset_pool true;
  Exn.protect
    ~finally:(fun () ->
      Atomic.set Z3Smt.Z3interface.declare_reached_functions_only saved_pruning;
      Z3Smt.Z3interface.set_clean_reset_pool saved_pooling)
    ~f:(fun () ->
      List.iter [ 1; 0; -1; 0 ] ~f:(fun delta ->
          verdict
            (sprintf "same-name integer context %d" delta)
            (env
               [
                 ( "f",
                   ientry
                     (T_int.mk_add (iapp "f" [ ix ]) (T_int.from_int delta)) );
               ])
            (Formula.mk_true ()) (delta = 0)))

let ground_instance_controls () =
  let isort = T_int.SInt in
  let x = var "ground_x" in
  let y = var "ground_y" in
  let args = [ (x, isort) ] in
  let entry body = (args, isort, body, true, Formula.mk_true ()) in
  let call name arg =
    Term.mk_fsym_app (FVar (var name, [ isort ], isort)) [ arg ]
  in
  let zero = T_int.from_int 0 in
  let one = T_int.from_int 1 in
  let base = call "ground_f" zero in
  let offset delta =
    env [ ("ground_f", entry (T_int.mk_add base (T_int.from_int delta))) ]
  in
  let refutes fenv =
    Z3Smt.Z3interface.refutes_defining_context_by_instances ~id:None fenv
  in
  let old_hook = !Z3Smt.Z3interface.rec_func_decl_hook in
  let native = ref 0 in
  Z3Smt.Z3interface.rec_func_decl_hook := (fun _ _ -> incr native);
  Exn.protect
    ~finally:(fun () -> Z3Smt.Z3interface.rec_func_decl_hook := old_hook)
    ~f:(fun () ->
      for delta = -3 to 3 do
        check (sprintf "ground offset %d excludes full admission" delta)
          (not (Z3Smt.Z3interface.supports_defining_equations (offset delta)));
        check (sprintf "ground offset %d refutation" delta)
          (Bool.equal (refutes (offset delta)) (delta <> 0))
      done;
      let mutual =
        env
          [
            ("ground_f", entry (T_int.mk_add (call "ground_g" zero) one));
            ("ground_g", entry base);
          ]
      in
      check "ground mutual declarations precede bodies" (refutes mutual);
      let alias =
        Term.mk_let_term y isort zero
          (T_int.mk_add (call "ground_f" (Term.mk_var y isort)) one)
      in
      check "ground let alias refutes" (refutes (env [ ("ground_f", entry alias) ]));
      let shadow =
        Term.mk_let_term x isort one
          (T_int.mk_add (call "ground_f" (Term.mk_var x isort)) one)
      in
      (* Let elimination gives f(x) = f(1)+1; the instance at the call's
         literal 1 is f(1)=f(1)+1, which refutes the full context. *)
      check "ground let shadow refutes through its literal cell"
        (refutes (env [ ("ground_f", entry shadow) ]));
      (* Consistent (f is identically 0), but substituting the formal under
         the shadowing let would read f(0)=f(0)+1 and refute it. *)
      let shadow_ok =
        Term.mk_let_term x isort one
          (T_bool.mk_if_then_else
             (T_bool.of_formula (Formula.eq (Term.mk_var x isort) zero))
             (T_int.mk_add (call "ground_f" (Term.mk_var x isort)) one) zero)
      in
      check "ground let shadow does not conflate cells"
        (not (refutes (env [ ("ground_f", entry shadow_ok) ])));
      let all_zero =
        Formula.mk_forall_if_bounded args
          (Formula.eq (Term.mk_var x isort) zero)
      in
      let binder_body =
        T_bool.mk_if_then_else (T_bool.of_formula all_zero)
          (T_int.mk_add base one) zero
      in
      (* forall x:Int.x=0 is false. The definition has f identically zero;
         substituting under its shadowing binder would falsely refute it. *)
      check "ground formula binder avoids capture"
        (not (refutes (env [ ("ground_f", entry binder_body) ])));
      let late_bad =
        T_bool.mk_if_then_else
          (T_bool.of_formula (Formula.eq (Term.mk_var x isort) one))
          (T_int.mk_add (call "ground_f" one) one) zero
      in
      check "ground literal cell refutes unsampled contradiction"
        (refutes (env [ ("ground_f", entry late_bad) ]));
      let late_ok =
        T_bool.mk_if_then_else
          (T_bool.of_formula (Formula.eq (Term.mk_var x isort) one))
          (call "ground_f" one) zero
      in
      check "ground literal cell keeps consistent twin"
        (not (refutes (env [ ("ground_f", entry late_ok) ])));
      check "ground literal cell instances are 0 and 1"
        (List.length
           (Z3Smt.Z3interface.defining_equation_instances_of
              (env [ ("ground_f", entry late_bad) ])) = 2);
      (* thirty integer formals, each read at the literal 1 by the body's
         recursive call: the full product of the choices {0, 1} has 2^30
         vectors, of which only the first 16 may be formed *)
      let high_params =
        List.init 30 ~f:(fun i -> (Ident.Tvar (sprintf "ground_hx%d" i), isort))
      in
      let high_f = var "ground_high_arity" in
      let high_call =
        Term.mk_fsym_app
          (FVar (high_f, List.map high_params ~f:snd, isort))
          (List.init 30 ~f:(fun _ -> one))
      in
      let high_env =
        Map.Poly.singleton high_f
          (high_params, isort, high_call, true, Formula.mk_true ())
      in
      check "high-arity literal instances stop at the bound without the product"
        (List.length (Z3Smt.Z3interface.defining_equation_instances_of high_env)
         = Z3Smt.Z3interface.max_defining_instances);
      let five = T_int.from_int 5 in
      let query_cell =
        T_bool.mk_if_then_else
          (T_bool.of_formula (Formula.eq (Term.mk_var x isort) five))
          (T_int.mk_add (call "ground_f" (Term.mk_var x isort)) one) zero
      in
      let query_env = env [ ("ground_f", entry query_cell) ] in
      check "ground query literal cell refutes"
        (Z3Smt.Z3interface.refutes_defining_context_by_instances
           ~phis:[ Formula.eq (call "ground_f" five) zero ] ~id:None query_env);
      (* without the query's literal the context is still inconsistent
         ([f 5 = f 5 + 1]): the base instances (0 only) do not read the
         cell at 5, and the guard's region point 5 does *)
      check "ground query without the literal: base instances read no extra cell"
        (List.length (Z3Smt.Z3interface.defining_equation_instances_of query_env) = 1);
      check "ground query without the literal is refuted at the guard's region point"
        (refutes query_env);
      let bool_formals = [ (x, bsort); (y, bsort) ] in
      let xb = Term.mk_var x bsort in
      let yb = Term.mk_var y bsort in
      let true_cell = app "ground_bool_cell" [ T_bool.make true; T_bool.make true ] in
      let both_true = T_bool.of_formula
          (Formula.mk_and (Formula.eq xb (T_bool.make true))
             (Formula.eq yb (T_bool.make true))) in
      let bool_context negate =
        let feedback = if negate then T_bool.negate true_cell else true_cell in
        Map.Poly.add_exn (offset 0) ~key:(var "ground_bool_cell")
          ~data:(bool_formals, bsort,
                 T_bool.mk_if_then_else both_true feedback (T_bool.make false),
                 true, Formula.mk_true ())
      in
      check "Boolean joint true cell excludes positional full admission"
        (not (Z3Smt.Z3interface.supports_defining_equations (bool_context true)));
      check "Boolean joint true cell refutes with integer sibling"
        (refutes (bool_context true));
      check "Boolean joint true cell preserves constant-false full model"
        (not (refutes (bool_context false)));
      let total fenv = Z3Smt.Z3interface.has_total_defining_context ~id:None fenv in
      check "integer offset contradiction has no totality certificate"
        (not (total (offset 1)));
      check "unsampled contradiction has no totality certificate"
        (not (total (env [("ground_f", entry late_bad)])));
      let lambda_body = T_array.mk_lambda (y,isort) isort (Term.mk_var y isort) in
      let lambda_env = Map.Poly.singleton (var "ground_lambda")
          ([], T_array.SArray (isort,isort), lambda_body, true, Formula.mk_true ()) in
      check "acyclic array lambda is not a uniform totality certificate"
        (not (total lambda_env));
      let generated_var, generated_entry = Datatype.size_fun_of (Datatype.mk_unit_dt ()) in
      check "exact generated finite datatype size has totality certificate"
        (total (Map.Poly.singleton generated_var generated_entry));
      let p,sret,_,recflag,property = generated_entry in
      check "modified generated size is not trusted by its name"
        (not (total (Map.Poly.singleton generated_var
                       (p,sret,T_int.from_int 0,recflag,property))));
      let certificate fenv =
        Z3Smt.Z3interface.defining_context_projection_model ~id:None fenv
          [Formula.mk_true ()]
      in
      check "projection candidate certifies constant recursive model"
        (Option.is_some (certificate (offset 0)));
      check "projection candidate cannot certify recursive offset contradiction"
        (Option.is_none (certificate (offset 1)));
      check "projection candidate cannot certify unsampled contradiction"
        (Option.is_none (certificate (env [("ground_f", entry late_bad)])));
      check "projection candidate cannot certify Boolean joint contradiction"
        (Option.is_none (certificate (bool_context true)));
      let global = Term.mk_var (var "ground_global") isort in
      let coupled = env [ ("ground_f", entry (T_int.mk_add base global)) ] in
      check "ground free global is not replaced"
        (not (refutes coupled));
      let instance =
        List.hd_exn (Z3Smt.Z3interface.defining_equation_instances_of coupled)
      in
      check "ground instance keeps definition-site global free"
        (Set.mem (Formula.fvs_of instance) (var "ground_global"));
      check "ground original global constraint refutes jointly"
        (Z3Smt.Z3interface.refutes_defining_context_by_instances
           ~phis:[ Formula.eq global one ] ~id:None coupled);
      check "ground consistent global constraint is no certificate"
        (not (Z3Smt.Z3interface.refutes_defining_context_by_instances
                ~phis:[ Formula.eq global zero ] ~id:None coupled));
      let mixed =
        Map.Poly.add_exn (offset 1) ~key:(var "ground_bool")
          ~data:([ (x, T_bool.SBool) ], T_bool.SBool,
                 Term.mk_var x T_bool.SBool, true, Formula.mk_true ())
      in
      check "ground mixed Bool/Int refutation" (refutes mixed);
      let unsupported =
        Map.Poly.add_exn (offset 1) ~key:(var "ground_real")
          ~data:([], T_real.SReal, Term.mk_dummy T_real.SReal, true, Formula.mk_true ())
      in
      check "ground unsupported sibling does not disable refutation"
        (refutes unsupported);
      check "ground unsupported sibling does not broaden full admission"
        (not (Z3Smt.Z3interface.supports_defining_equations unsupported));
      List.iter [ T_real.SReal; T_array.SArray (isort, isort) ] ~f:(fun sort ->
          let sibling =
            ([(y, sort)], sort, Term.mk_var y sort, true, Formula.mk_true ())
          in
          let extend delta = Map.Poly.add_exn (offset delta)
              ~key:(var "ground_sibling") ~data:sibling in
          check "ground subset refutes with identity sibling" (refutes (extend 1));
          check "ground subset preserves consistent sibling"
            (not (refutes (extend 0)));
          let full_guard_env = Map.Poly.add_exn
              (env [("ground_f", entry (Term.mk_var x isort))])
              ~key:(var "ground_sibling") ~data:sibling in
          check "ground subset retains full admission signature exclusion"
            (not (Z3Smt.Z3interface.supports_defining_equations full_guard_env));
          check "ground unsupported-only environment has no instance"
            (not (refutes (Map.Poly.singleton (var "ground_sibling") sibling))));
      let property_sibling =
        ([(y, T_bool.SBool)], T_bool.SBool, T_bool.make true, true,
         Formula.mk_forall_if_bounded [(y, T_bool.SBool)] (Formula.mk_false ()))
      in
      let property_env = Map.Poly.add_exn (offset 0)
          ~key:(var "ground_property_sibling") ~data:property_sibling in
      let property_call = Term.mk_fsym_app
          (FVar (var "ground_property_sibling", [T_bool.SBool], T_bool.SBool))
          [T_bool.make false] in
      check "ground subset does not inject skipped properties"
        (not (Z3Smt.Z3interface.refutes_defining_context_by_instances
                ~phis:[Formula.eq property_call (T_bool.make true)]
                ~id:None property_env));
      check "ground subset excludes property-only entry"
        (List.length (Z3Smt.Z3interface.defining_equation_instances_of property_env) = 1);
      let full_property_env = Map.Poly.add_exn
          (env [("ground_f", entry (Term.mk_var x isort))])
          ~key:(var "ground_property_sibling") ~data:property_sibling in
      check "ground subset retains full admission property exclusion"
        (not (Z3Smt.Z3interface.supports_defining_equations full_property_env));
      let property =
        env [ ("ground_f", (args, isort, T_int.mk_add base one,
                             true, Formula.mk_false ())) ]
      in
      check "ground nontrivial property is no certificate"
        (not (refutes property));
      check "ground empty environment is no certificate"
        (not (refutes Map.Poly.empty));
      let rejects f =
        try ignore (f ()); false with Invalid_argument _ -> true
      in
      check "ground instances cannot use a pooled solver"
        (rejects (fun () ->
             Z3Smt.Z3interface.check_sat_base ~defining_equation_instances:true
               ~id:None (offset 1) []));
      check "ground instances cannot mix full equation modes"
        (rejects (fun () ->
             Z3Smt.Z3interface.check_sat_base ~fresh_solver:true
               ~defining_equations:true ~defining_equation_instances:true
               ~id:None
               (env [ ("ground_f", entry (call "ground_f" (Term.mk_var x isort))) ]) []));
      check "ground ordinary declarations only" (!native = 0));
  for delta = -3 to 3 do
    verdict (sprintf "plain SMT ground offset %d" delta) (offset delta)
      (Formula.mk_true ()) (delta = 0)
  done

let shared_context_controls () =
  let module Z = Z3Smt.Z3interface in
  let bool_env contradictory =
    env [("shared_b", entry
            (if contradictory then T_bool.negate (app "shared_b" [xt])
             else app "shared_b" [xt]))]
  in
  let add_integer_identity fenv =
    let x = var "shared_integer_parameter" in
    Map.Poly.add_exn fenv ~key:(var "shared_integer_identity")
      ~data:([x, T_int.SInt], T_int.SInt, Term.mk_var x T_int.SInt,
             true, Formula.mk_true ())
  in
  let cases =
    List.concat_map [false; true] ~f:(fun contradictory ->
        let fenv = bool_env contradictory in
        [sprintf "Boolean contradictory=%b" contradictory, fenv, contradictory;
         sprintf "mixed contradictory=%b" contradictory,
         add_integer_identity fenv, contradictory])
  in
  let sat_matches contradictory = function
    | `Unsat -> contradictory
    | `Sat _ -> not contradictory
    | _ -> false
  in
  begin
      List.iter cases ~f:(fun (name, fenv, contradictory) ->
          List.iter [false; true] ~f:(fun fresh_solver ->
              let label = sprintf "shared %s fresh=%b" name fresh_solver in
              check (label ^ " unused defining context")
                (sat_matches contradictory
                   (Z.check_sat ~timeout:(Some 1000) ~fresh_solver ~id:None
                      fenv [Formula.mk_true ()]));
              (* False is valid precisely when the complete context has no
                 interpretation; a consistent context supplies a countermodel. *)
              check (label ^ " false validity")
                (match Z.check_valid ~timeout:(Some 1000) ~fresh_solver
                         ~id:None fenv (Formula.mk_false ()) with
                 | `Valid -> contradictory
                 | `Invalid _ -> not contradictory
                 | _ -> false));
          check ("direct fresh retry " ^ name)
            (match Z.check_sat_fresh ~timeout:(Some 1000) ~id:None fenv
                     [Formula.mk_true ()] with
             | Some answer -> sat_matches contradictory answer
             | None -> false);
          let s = Z.base_session_create ~id:None () in
          check ("base session refuses complete defining context " ^ name)
            (not (Z.base_session_set ~id:None s fenv [Formula.mk_true ()]));
          check ("refused base session cannot answer " ^ name)
            (match Z.base_session_check ~id:None s ~timeout:(Some 1000)
                     fenv (Formula.mk_true ()) with
             | `Unknown -> true | _ -> false));
      (* the always-on retry, and the measurement mode asked for directly *)
      List.iter [false; true] ~f:(fun always_fresh ->
          let p = var "shared_quantified_parameter" in
          let quantified = Formula.mk_forall_if_bounded [p, bsort]
              (Formula.eq (Term.mk_var p bsort) (Term.mk_var p bsort)) in
          List.iter cases ~f:(fun (name, fenv, contradictory) ->
              check (sprintf "quantified always_fresh=%b %s" always_fresh name)
                (sat_matches contradictory
                   (Z.check_sat_policy ~always_fresh ~timeout:(Some 1000)
                      ~id:None fenv [quantified]))))
  end;
  let s = Z.base_session_create ~id:None () in
  check "empty context base session is admitted"
    (Z.base_session_set ~id:None s Map.Poly.empty [Formula.mk_true ()]);
  check "empty context base session preserves satisfiability"
    (match Z.base_session_check ~id:None s ~timeout:(Some 1000)
             Map.Poly.empty (Formula.mk_true ()) with
     | `Sat _ -> true | _ -> false);
  check "supported context introduced by an extension is refused"
    (match Z.base_session_check ~id:None s ~timeout:(Some 1000)
             (bool_env true) (Formula.mk_true ()) with
     | `Unknown -> true | _ -> false);
  check "refused extension preserves the empty-context base"
    (match Z.base_session_check ~id:None s ~timeout:(Some 1000)
             Map.Poly.empty (Formula.mk_true ()) with
     | `Sat _ -> true | _ -> false);
  check "empty context base session preserves contradiction"
    (match Z.base_session_check ~id:None s ~timeout:(Some 1000)
             Map.Poly.empty (Formula.mk_false ()) with
     | `Unsat -> true | _ -> false);
  check "empty context base session pops an inconsistent extension"
    (match Z.base_session_check ~id:None s ~timeout:(Some 1000)
             Map.Poly.empty (Formula.mk_true ()) with
     | `Sat _ -> true | _ -> false)

let base_session_context_boundaries () =
  let module Z = Z3Smt.Z3interface in
  let supported = env [("session_bool", entry (T_bool.make true))] in
  let property = env [("session_property",
      (params, bsort, xt, true, Formula.mk_false ()))] in
  let other sort = env [("session_other",
      ([], sort, Term.mk_dummy sort, true, Formula.mk_true ()))] in
  let real = other T_real.SReal in
  let array = other (T_array.SArray (T_int.SInt, T_int.SInt)) in
  let mixed = Map.Poly.merge supported real ~f:(fun ~key:_ -> function
      | `Left e | `Right e -> Some e
      | `Both _ -> assert false) in
  let cases = ["supported", supported, true;
               "property", property, false;
               "real", real, false;
               "array", array, false;
               "mixed", mixed, false] in
  let empty = Map.Poly.empty in
  let s = Z.base_session_create ~id:None () in
  let answer fenv phi = Z.base_session_check ~id:None s
      ~timeout:(Some 1000) fenv phi in
  let unknown = function `Unknown -> true | _ -> false in
  let sat = function `Sat _ -> true | _ -> false in
  let unsat = function `Unsat -> true | _ -> false in
  List.iter cases ~f:(fun (name, fenv, supported_family) ->
      check (name ^ " session family boundary")
        (Bool.equal supported_family (Z.supports_defining_equations fenv));
      check (name ^ " session starts with an admitted empty base")
        (Z.base_session_set ~id:None s empty [Formula.mk_true ()]);
      check (name ^ " nonempty extension is refused even if unused")
        (unknown (answer fenv (Formula.mk_true ())));
      check (name ^ " refused extension preserves the original base")
        (sat (answer empty (Formula.mk_true ())));
      check (name ^ " nonempty base is refused even if unused")
        (not (Z.base_session_set ~id:None s fenv [Formula.mk_true ()]));
      check (name ^ " refused set invalidates the preceding admitted base")
        (unknown (answer empty (Formula.mk_true ())));
      check (name ^ " refused set cannot answer with its own environment")
        (unknown (answer fenv (Formula.mk_false ())));
      check (name ^ " reset admits a contradictory empty-context base")
        (Z.base_session_set ~id:None s empty [Formula.mk_false ()]);
      check (name ^ " reset retains the new base contradiction")
        (unsat (answer empty (Formula.mk_true ())));
      check (name ^ " contradictory base still refuses nonempty extension")
        (unknown (answer fenv (Formula.mk_true ())));
      check (name ^ " refusal preserves the contradictory empty base")
        (unsat (answer empty (Formula.mk_true ())));
      check (name ^ " final reset admits an empty satisfiable base")
        (Z.base_session_set ~id:None s empty [Formula.mk_true ()]);
      check (name ^ " final reset clears previous contradictory base")
        (sat (answer empty (Formula.mk_true ()))))

let shared_range_correlation_controls () =
  let module ZSmt = Z3Smt.Z3interface in
  let x = Term.mk_var (var "shared_range_global") T_int.SInt in
  let fenv = env [("shared_range_f", entry ~args:[]
      (T_bool.of_formula (Formula.eq x (T_int.from_int 0))))] in
  let call = app "shared_range_f" [] in
  let low_byte = Formula.eq (T_irb.mk_int_to_bv ~size:(Some 8) x)
      (T_bv.mk_bvnum ~size:(Some 8) Z.one) in
  check "range correlation family is supported"
    (ZSmt.supports_defining_equations fenv);
  check "query-only range rewrite would split the shared global"
    (let _, picked = ZSmt.int_to_bv_range_subst [low_byte] in
     not (List.is_empty picked));
  let saved = Atomic.get ZSmt.int_to_bv_range in
  Exn.protect ~finally:(fun () -> Atomic.set ZSmt.int_to_bv_range saved)
    ~f:(fun () -> List.iter [false; true] ~f:(fun enabled ->
      Atomic.set ZSmt.int_to_bv_range enabled;
      check (sprintf "shared range contradictory enabled=%b" enabled)
        (match ZSmt.check_sat ~timeout:(Some 1000) ~id:None fenv
            [Formula.eq call (T_bool.make true); low_byte] with
         | `Unsat -> true | _ -> false);
      check (sprintf "shared range consistent enabled=%b" enabled)
        (match ZSmt.check_sat ~timeout:(Some 1000) ~id:None fenv
            [Formula.eq call (T_bool.make false); low_byte] with
         | `Sat _ -> true | _ -> false)))

let unsupported_shared_model_controls () =
  let module Z = Z3Smt.Z3interface in
  let xr = Term.mk_var (var "shared_real_x") T_real.SReal in
  let real_env = env ["shared_real", ([var "shared_real_x", T_real.SReal],
      T_real.SReal, xr, true, Formula.mk_true ())] in
  let real_call = Term.mk_fsym_app
      (FVar (var "shared_real", [T_real.SReal], T_real.SReal)) [xr] in
  let called = [Formula.eq real_call xr] in
  let unused = [Formula.mk_true ()] in
  let bad_env = env ["shared_offset", ([var "shared_int_x", T_int.SInt],
      T_int.SInt,
      T_int.mk_add (Term.mk_fsym_app
        (FVar (var "shared_offset", [T_int.SInt], T_int.SInt)) [T_int.zero ()])
        (T_int.from_int 1), true, Formula.mk_true ())] in
  let unknown = function `Unknown _ -> true | _ -> false in
  let sat = function `Sat _ -> true | _ -> false in
  (* Controlled positive results exercise the certificate boundary independently
     of whether this Z3 version happens to expose its native wrong-Sat case. *)
  check "unsupported unused contradiction declines supplied native Sat"
    (unknown (Z.certify_shared_native_result ~id:None bad_env unused (`Sat [])));
  (* A called total function is certified by unfolding it at the model:
     [shared_real x = x] unfolds to [x = x], valid whatever [x] is; the same
     call against [x + 1] unfolds to an invalid residual and is declined. *)
  check "called total function certified by unfolding"
    (sat (Z.certify_shared_native_result ~id:None real_env called (`Sat [])));
  check "called total function with an invalid unfolding declines native Sat"
    (unknown (Z.certify_shared_native_result ~id:None real_env
       [Formula.eq real_call (T_real.mk_radd xr (T_real.mk_real Q.one))]
       (`Sat [])));
  check "called function of an uncertified context declines native Sat"
    (unknown (Z.certify_shared_native_result ~id:None bad_env
       [Formula.eq (Term.mk_fsym_app
          (FVar (var "shared_offset", [T_int.SInt], T_int.SInt))
          [Term.mk_var (var "shared_int_x") T_int.SInt])
          (T_int.from_int 1)] (`Sat [])));
  check "unsupported unused total function admits supplied native Sat"
    (sat (Z.certify_shared_native_result ~id:None real_env unused (`Sat [])));
  let arrow = Sort.mk_fun [T_real.SReal; T_real.SReal] in
  let arrow_env = env ["arrow_identity", ([var "arrow_x", arrow], arrow,
      Term.mk_var (var "arrow_x") arrow, true, Formula.mk_true ())] in
  check "acyclic arrow carrier does not certify native positive"
    (unknown (Z.certify_shared_native_result ~id:None arrow_env unused (`Sat [])));
  let array_arrow = T_array.SArray (T_int.SInt, arrow) in
  let nested_arrow_env = env ["nested_arrow_identity",
      ([var "nested_arrow_x", array_arrow], array_arrow,
       Term.mk_var (var "nested_arrow_x") array_arrow, true, Formula.mk_true ())] in
  check "nested arrow carrier does not certify native positive"
    (unknown (Z.certify_shared_native_result ~id:None nested_arrow_env unused (`Sat [])));
  let function_value_env = Map.Poly.set real_env ~key:(var "function_value")
      ~data:([], arrow, Term.mk_var (var "shared_real") arrow,
             true, Formula.mk_true ()) in
  check "known function as value has no first-order native certificate"
    (not (Z.shared_native_context_is_first_order function_value_env));
  let real_nullary_env = env ["first_order_zero", ([], T_real.SReal,
      T_real.mk_real Q.zero, true, Formula.mk_true ());
      "first_order_alias", ([], T_real.SReal,
      Term.mk_var (var "first_order_zero") T_real.SReal,
      true, Formula.mk_true ())] in
  check "actual nullary known values remain first-order"
    (sat (Z.certify_shared_native_result ~id:None real_nullary_env unused (`Sat [])));
  let size_var, size_entry = Datatype.size_fun_of (Datatype.mk_unit_dt ()) in
  check "canonical datatype-size signature remains first-order"
    (Z.shared_native_context_is_first_order (Map.Poly.singleton size_var size_entry));
  let background = ((var "shared_background", T_real.SReal), Some xr) in
  check "extendable background drops uncertified known nullary interpretation"
    (match Z.certify_shared_native_result ~id:None real_env unused
             (`Sat [((var "shared_real", T_real.SReal), Some xr); background]) with
     | `Sat [((v, _), _)] -> Poly.equal v (var "shared_background")
     | _ -> false);
  let constant_env = env ["shared_zero", ([], T_real.SReal,
      T_real.mk_real Q.zero, true, Formula.mk_true ())] in
  let alias = Term.mk_var (var "shared_zero") T_real.SReal in
  let gb = Term.mk_var (var "shared_background") T_real.SReal in
  (* Logical existence does not certify a serialized value: g=1 has a model
     extending f=0, but the supplied g=f payload would become g=0. *)
  check "background alias to known nullary value declines native payload"
    (unknown (Z.certify_shared_native_result ~id:None constant_env
       [Formula.eq gb (T_real.mk_real Q.one)]
       (`Sat [((var "shared_background", T_real.SReal), Some alias)])));
  check "background application of known function declines native payload"
    (unknown (Z.certify_shared_native_result ~id:None real_env unused
       (`Sat [((var "shared_background", T_real.SReal), Some real_call)])));
  let table default entries =
    [((var "background_function", Sort.mk_fun [T_real.SReal; T_real.SReal]),
      {FunValue.params = [var "table_parameter", T_real.SReal]; entries; default})]
  in
  check "function default containing known application is uncertified"
    (not (Z.shared_native_function_values_are_independent real_env
            (table real_call [])));
  check "function entry result containing known application is uncertified"
    (not (Z.shared_native_function_values_are_independent real_env
            (table (T_real.mk_real Q.zero) [([T_real.mk_real Q.zero], real_call)])));
  check "function entry argument containing known nullary value is uncertified"
    (not (Z.shared_native_function_values_are_independent constant_env
            (table (T_real.mk_real Q.zero) [([alias], T_real.mk_real Q.one)])));
  check "independent background function table remains usable"
    (Z.shared_native_function_values_are_independent constant_env
       (table (T_real.mk_real Q.zero)
          [([T_real.mk_real Q.zero], T_real.mk_real Q.one)]));
  (* The general filtered traversal intentionally hides lambda bodies. These
     correctly sorted payloads must not turn that opacity into independence. *)
  let array_sort = T_array.SArray (T_real.SReal, T_real.SReal) in
  let hidden_call = T_array.mk_lambda (var "hidden_index", T_real.SReal)
      T_real.SReal real_call in
  let plain_array = Term.mk_var (var "plain_array") array_sort in
  check "query lambda cannot hide known-function dependence"
    (unknown (Z.certify_shared_native_result ~id:None real_env
       [Formula.eq hidden_call plain_array] (`Sat [])));
  check "scalar array lambda cannot hide uncertified known interpretation"
    (unknown (Z.certify_shared_native_result ~id:None real_env unused
       (`Sat [((var "array_background", array_sort), Some hidden_call)])));
  let array_table default entries =
    [((var "background_array_function", Sort.mk_fun [array_sort; array_sort]),
      {FunValue.params = [var "array_parameter", array_sort]; entries; default})]
  in
  check "function default lambda cannot hide known-function dependence"
    (not (Z.shared_native_function_values_are_independent real_env
       (array_table hidden_call [])));
  check "function entry result lambda cannot hide known-function dependence"
    (not (Z.shared_native_function_values_are_independent real_env
       (array_table plain_array [([plain_array], hidden_call)])));
  check "function entry argument lambda cannot hide known-function dependence"
    (not (Z.shared_native_function_values_are_independent real_env
       (array_table plain_array [([hidden_call], plain_array)])));
  check "known nullary value counted before slicing"
    (Z.query_uses_known_functions
       (env ["shared_constant", ([], T_real.SReal, xr,
                                  true, Formula.mk_true ())])
       [Formula.eq (Term.mk_var (var "shared_constant") T_real.SReal) xr]);
  check "native certificate retains negative verdict"
    (match Z.certify_shared_native_result ~id:None bad_env unused `Unsat with
     | `Unsat -> true | _ -> false);
  check "unused Real identity remains usable through shared query"
    (sat (Z.check_sat_without_retry ~timeout:(Some 1000) ~fresh_solver:true
            ~id:None real_env unused));
  check "called Real identity is certified by unfolding"
    (sat (Z.check_sat_without_retry ~timeout:(Some 1000) ~fresh_solver:true
                ~id:None real_env called));
  (* The original unused environment must reach the guard on direct retry;
     either sound refutation or refusal is allowed, never native positive. *)
  check "fresh retry retains unused unsupported defining context"
    (match Z.check_sat_fresh ~timeout:(Some 1000) ~id:None bad_env unused with
     | Some (`Unsat | `Unknown _ | `Timeout) -> true | _ -> false);
  let stale = [((var "old_function", Sort.mk_fun [bsort; bsort]),
      { FunValue.params = params; entries = []; default = T_bool.mk_true () })] in
  let out = ref { Z.no_fun_model with Z.fm_values = stale } in
  check "extendable background drops uncertified known function table"
    (List.is_empty (Z.without_known_interpretations
       (Map.Poly.set real_env ~key:(var "old_function")
          ~data:(params, bsort, T_bool.mk_true (), true, Formula.mk_true ())) stale));
  ignore (Z.check_sat_without_retry ~timeout:(Some 1000) ~fresh_solver:true
            ~fun_values_out:out ~id:None real_env called);
  check "declined shared positive clears stale function values"
    (List.is_empty !out.Z.fm_values);
  out := { Z.no_fun_model with Z.fm_values = stale };
  ignore (Z.check_sat_without_retry ~timeout:(Some 1000) ~fresh_solver:true
            ~fun_values_out:out ~id:None Map.Poly.empty [Formula.mk_false ()]);
  check "negative shared answer clears stale function values"
    (List.is_empty !out.Z.fm_values)


let generated_size_alias_controls () =
  let module ZS = Z3Smt.Z3interface in
  let saved = get_dtenv () in
  Fun.protect ~finally:(fun () -> set_dtenv saved) (fun () ->
    let dt = Datatype.mk_unit_dt () in
    let key, definition = Datatype.size_fun_of dt in
    let entries = [key, definition] in
    let singleton = ZS.generated_size_function_map entries in
    check "size factory singleton retained" (Map.Poly.length singleton = 1);
    let duplicated = ZS.generated_size_function_map (entries @ entries) in
    check "size factory identical declarations coalesce"
      (Map.Poly.equal Poly.equal singleton duplicated);
    let params, result, _, recursive, property = definition in
    let foreign = params, result, T_int.from_int 42, recursive, property in
    check "size factory conflicting definitions refuse"
      (try ignore (ZS.generated_size_function_map [key, definition; key, foreign]); false
       with exn when not (Common.Timer.is_async exn) -> true);
    let declared = DTEnv.update_dt (DTEnv.mk_empty ()) dt in
    set_dtenv declared;
    check "size totality recognizes single declaration"
      (ZS.has_total_defining_context ~id:None singleton);
    let both = DTEnv.force_merge declared
      (Map.Poly.singleton (Datatype.instance_key dt) dt) in
    check "size test retains both declaration and instance roles"
      (Map.Poly.length both = 2);
    set_dtenv both;
    check "size totality preserves declaration and instance alias"
      (ZS.has_total_defining_context ~id:None singleton))

let finite_count_witness_controls () =
  let module ZS = Z3Smt.Z3interface in
  let si = T_int.SInt in
  let arr = T_array.mk_array_sort si si in
  let x = Term.mk_var (var "finite_x") si in
  let t = Term.mk_var (var "finite_t") si in
  let a = Term.mk_var (var "finite_a") arr in
  let cnt xt tt at = Term.mk_fvar_app (var "finite_cnt") [si; si; arr] si [xt; tt; at] in
  let int = T_int.from_int in
  let cell i = T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.eq (T_array.mk_select si si a (int i)) x))
      (int 1) (int 0) in
  let body = T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.leq t (int 0))) (int 0)
      (T_int.mk_add (cnt x (T_int.mk_sub t (int 1)) a)
         (T_bool.mk_if_then_else
           (T_bool.of_formula (Formula.eq
             (T_array.mk_select si si a (T_int.mk_sub t (int 1))) x))
           (int 1) (int 0))) in
  let fenv = env ["finite_cnt", ([(var "finite_x", si); (var "finite_t", si);
      (var "finite_a", arr)], si, body, true, Formula.mk_true ())] in
  let finite phis = ZS.check_sat_by_finite_defining_expansion
      ~timeout:(Some 1000) ~id:None fenv phis in
  let positive = function Some (`Sat _) -> true | _ -> false in
  let none = Option.is_none in
  let q rank = Formula.geq (cnt x rank a) (int 2) in
  check "count full family has a natural-rank totality certificate"
    (ZS.has_total_defining_context ~id:None fenv);
  check "literal count expansion removes known calls"
    (Option.value_map (ZS.finite_defining_expansion fenv [q (int 3)])
       ~default:false ~f:(fun phis -> not (ZS.query_uses_known_functions fenv phis)));
  check "literal count expansion equals three explicit cells"
    (Option.value_map (ZS.finite_defining_expansion fenv
       [Formula.eq (cnt x (int 3) a) (T_int.mk_add (cell 0)
          (T_int.mk_add (cell 1) (cell 2)))]) ~default:false
       ~f:(fun phis -> match ZS.check_valid ~timeout:(Some 1000) ~id:None
           (FunEnv.mk_empty ()) (Formula.and_of phis) with `Valid -> true | _ -> false));
  check "finite ground count yields a checked positive witness" (positive (finite [q (int 3)]));
  check "symbolic count finds a positive witness at a finite pin" (positive (finite [q t]));
  check "zero count has no positive witness" (none (finite [q (int 0)]));
  check "negative count has no positive witness" (none (finite [q (int (-2))]));
  check "failed small pins do not refute an unsampled positive count"
    (none (finite [q t; Formula.eq t (int 17)]));
  check "recursive count under binder cannot use finite witness route"
    (none (finite [Formula.forall [(var "finite_x", si)] (q (int 3))]));
  let bad = Map.Poly.set fenv ~key:(var "finite_bad")
      ~data:([(var "finite_z", si)], si,
         T_int.mk_add (Term.mk_fvar_app (var "finite_bad") [si] si
           [Term.mk_var (var "finite_z") si]) (int 1), true, Formula.mk_true ()) in
  check "unused inconsistent sibling blocks count witness extension"
    (none (ZS.check_sat_by_finite_defining_expansion ~timeout:(Some 1000)
       ~id:None bad [q (int 3)]));
  let closed = T_array.mk_lambda (var "finite_index", si) si (int 0) in
  let dependent = T_array.mk_lambda (var "finite_index", si) si (cnt x (int 3) a) in
  let ground_lambda = T_array.mk_lambda (var "finite_ground_i", si) si
      (T_bool.mk_if_then_else
         (T_bool.of_formula (Formula.eq (Term.mk_var (var "finite_ground_i") si) (int 2)))
         (int 15922) (int 0)) in
  let lambda_query = Formula.geq (cnt (int 0) (int 3) ground_lambda) (int 2) in
  check "unsupported native lambda count cannot return false Unsat"
    (match ZS.check_sat_without_retry ~timeout:(Some 1000) ~fresh_solver:true
       ~id:None fenv [lambda_query] with `Unknown _ | `Sat _ -> true | _ -> false);
  let lambda_alias_env = Map.Poly.set fenv ~key:(var "finite_array_alias")
      ~data:([(var "finite_dummy", si)], arr, ground_lambda, true, Formula.mk_true ()) in
  let alias_array = Term.mk_fvar_app (var "finite_array_alias") [si] arr [int 0] in
  let alias_query = Formula.geq (cnt (int 0) (int 3) alias_array) (int 2) in
  check "lambda body alias query has no explicit lambda"
    (not (ZS.query_contains_array_lambda [alias_query]));
  check "complete context sees lambda in known array alias body"
    (ZS.defining_context_contains_array_lambda lambda_alias_env);
  check "native negative count cannot hide lambda in a known body"
    (match ZS.check_sat_without_retry ~timeout:(Some 1000) ~fresh_solver:true
       ~id:None lambda_alias_env [alias_query] with `Unknown _ | `Sat _ -> true | _ -> false);
  (* A quadratic conversion survives the preliminary bounded-word rewrite.
     The index value zero satisfies this independent conjunct, so neither
     count question's satisfiable interpretation changes. A plain conversion
     of an integer variable is eliminated too early and does not exercise the
     words helper's native refutation path. *)
  let word_index = Term.mk_var (var "finite_word_index") si in
  let word_zero = Formula.eq
      (T_irb.mk_int_to_bv ~size:(Some 8) (T_int.mk_mul word_index word_index))
      (T_irb.mk_int_to_bv ~size:(Some 8) (int 0)) in
  List.iter
    ["direct lambda", fenv, lambda_query;
     "known lambda body", lambda_alias_env, alias_query]
    ~f:(fun (label, definitions, count_query) ->
      let original = Formula.and_of [count_query; word_zero] in
      check ("words count regression enters rewrite: " ^ label)
        (Option.is_some (ZS.int_to_bv_words_subst [original]));
      check ("words cannot prove false count negation: " ^ label)
        (match ZS.check_valid_by_words ~timeout:(Some 1000) ~id:None
           definitions (Formula.negate original) with
         | `Unknown _ -> true | _ -> false);
      check ("elimination cannot refute true count: " ^ label)
        (match ZS.check_sat_by_elimination ~timeout:1000 ~id:None
           definitions [count_query] with `Unknown _ -> true | _ -> false);
      check ("predicate consequence cannot refute true count: " ^ label)
        (match ZS.check_sat_with_preds ~timeout:(Some 1000) ~id:None
           definitions [count_query] with `Unknown -> true | _ -> false);
      check ("unsat core cannot refute true count: " ^ label)
        (match ZS.check_sat_unsat_core ~timeout:(Some 1000) ~id:None
           definitions (Map.Poly.singleton "count_sat" count_query) with
         | `Unknown _ -> true | _ -> false);
      let sequence = Term.mk_var (var "finite_word_sequence") (T_seq.mk_seq_sort si) in
      let sequence_query = Formula.and_of [count_query;
          Formula.geq (T_seq.mk_len si sequence) (int 0)] in
      check ("sequence axioms cannot prove false count negation: " ^ label)
        (match ZS.prove_valid_by_seq_axioms ~timeout:1000 ~id:None definitions
           (Formula.negate sequence_query) with
         | ZS.SeqAxNotProved _ -> true | _ -> false));
  let predicate = Formula.mk_atom
      (Atom.mk_pvar_app (Ident.Pvar "finite_predicate") [si] [int 0]) in
  let predicate_false = Formula.negate predicate in
  let preds definitions phis =
    ZS.check_sat_with_preds ~timeout:(Some 1000) ~id:None definitions phis in
  let empty = Map.Poly.empty in
  check "empty-context predicate consequence accepts actual UF predicate"
    (match preds empty [predicate] with `Sat -> true | _ -> false);
  check "empty-context predicate consequence rejects contradictory UF predicate"
    (match preds empty [predicate; predicate_false] with `Unsat -> true | _ -> false);
  let formal = var "finite_pred_bool" in
  let recursive_bool = Term.mk_fvar_app (var "finite_pred_known")
      [T_bool.SBool] T_bool.SBool [Term.mk_var formal T_bool.SBool] in
  let known body = Map.Poly.singleton (var "finite_pred_known")
      ([(formal, T_bool.SBool)], T_bool.SBool, body, true, Formula.mk_true ()) in
  let inconsistent = known (T_bool.of_formula
      (Formula.negate (Formula.of_bool_term recursive_bool))) in
  let consistent = known (Term.mk_var formal T_bool.SBool) in
  check "predicate consequence retains unused contradictory complete equations"
    (match preds inconsistent [Formula.mk_true ()] with `Unsat -> true | _ -> false);
  check "predicate consequence accepts consistent supported context without predicates"
    (match preds consistent [Formula.mk_true ()] with `Sat -> true | _ -> false);
  check "supported complete equations retain UF predicate declarations"
    (match preds consistent [predicate] with `Sat -> true | _ -> false);
  check "supported complete equations retain UF predicate contradictions"
    (match preds consistent [predicate; predicate_false] with `Unsat -> true | _ -> false);
  check "unsupported predicate consequence has no positive context certificate"
    (match preds fenv [Formula.mk_true ()] with `Unknown -> true | _ -> false);
  check "empty-context unsat core keeps satisfiable predicate question"
    (match ZS.check_sat_unsat_core ~timeout:(Some 1000) ~id:None empty
       (Map.Poly.singleton "predicate" predicate) with `Sat _ -> true | _ -> false);
  check "empty-context unsat core keeps contradictory predicate question"
    (match ZS.check_sat_unsat_core ~timeout:(Some 1000) ~id:None empty
       (Map.Poly.of_alist_exn ["predicate", predicate; "negation", predicate_false]) with
     | `Unsat _ -> true | _ -> false);
  let core definitions clauses = ZS.check_sat_unsat_core
      ~timeout:(Some 1000) ~id:None definitions (Map.Poly.of_alist_exn clauses) in
  check "unsat core retains unused contradictory complete equations"
    (match core inconsistent ["true", Formula.mk_true ()] with
     | `Unsat keys -> List.is_empty keys | _ -> false);
  check "unsat core accepts consistent supported complete equations"
    (match core consistent ["true", Formula.mk_true ()] with `Sat _ -> true | _ -> false);
  check "unsat core keeps labels only on original contradictory clauses"
    (match core consistent ["positive", predicate; "negative", predicate_false] with
     | `Unsat keys -> List.length keys = 2
         && List.mem keys "positive" ~equal:String.equal
         && List.mem keys "negative" ~equal:String.equal
     | _ -> false);
  check "unsupported unsat core has no positive context certificate"
    (match core fenv ["true", Formula.mk_true ()] with `Unknown _ -> true | _ -> false);
  check "unused known lambda body conservatively declines native negative"
    (match ZS.certify_shared_native_result ~id:None lambda_alias_env
       [Formula.mk_false ()] `Unsat with `Unknown _ -> true | _ -> false);
  check "lambda-free count definitions do not invent context lambda"
    (not (ZS.defining_context_contains_array_lambda fenv));
  let hidden_lambda_env = env ["finite_hidden_lambda",
      ([], si, T_bool.mk_if_then_else (T_bool.of_formula (Formula.eq ground_lambda a))
          (int 0) (int 1), false, Formula.mk_true ())] in
  check "complete context sees lambda in embedded body formula"
    (ZS.defining_context_contains_array_lambda hidden_lambda_env);
  check "closed finite lambda count has two zero cells independently"
    (match ZS.check_sat_without_retry ~timeout:(Some 1000) ~fresh_solver:true
       ~id:None Map.Poly.empty
       [Formula.geq (T_int.mk_add
           (T_bool.mk_if_then_else (T_bool.of_formula (Formula.eq
             (T_array.mk_select si si ground_lambda (int 0)) (int 0))) (int 1) (int 0))
           (T_int.mk_add
             (T_bool.mk_if_then_else (T_bool.of_formula (Formula.eq
               (T_array.mk_select si si ground_lambda (int 1)) (int 0))) (int 1) (int 0))
             (T_bool.mk_if_then_else (T_bool.of_formula (Formula.eq
               (T_array.mk_select si si ground_lambda (int 2)) (int 0))) (int 1) (int 0))))
         (int 2)] with `Sat _ -> true | _ -> false);
  let lambda_equality = Formula.eq closed closed in
  let has_lambda label phi = check label (ZS.query_contains_array_lambda [phi]) in
  has_lambda "lambda walker sees direct array term" lambda_equality;
  has_lambda "lambda walker sees quantified embedded formula"
    (Formula.eq (T_bool.of_formula (Formula.forall [(var "lambda_bound", si)] lambda_equality))
       (T_bool.make true));
  has_lambda "lambda walker sees formula let definition"
    (Formula.mk_let_formula (var "lambda_let") arr closed (Formula.mk_true ()));
  has_lambda "lambda walker sees term let definition"
    (Formula.eq (Term.mk_let_term (var "lambda_let") arr closed a) a);
  let lambda_def = Formula.{kind = Predicate.Mu; name = Ident.Pvar "lambda_local";
      args = []; body = lambda_equality} in
  has_lambda "lambda walker sees local recursive definition body"
    (Formula.mk_letrec [lambda_def] (Formula.mk_true ()));
  let lambda_fix = Predicate.mk_fix Predicate.Mu (Ident.Pvar "lambda_fix") [] lambda_equality in
  has_lambda "lambda walker sees predicate fixpoint body"
    (Formula.mk_atom (Atom.mk_app lambda_fix []));
  check "lambda walker does not invent a lambda in a pure formula"
    (not (ZS.query_contains_array_lambda [Formula.mk_false ()]));
  check "unsupported lambda native negative certificate declines"
    (match ZS.certify_shared_native_result ~id:None fenv [lambda_equality] `Unsat
       with `Unknown _ -> true | _ -> false);
  check "empty context keeps native lambda negative result"
    (match ZS.certify_shared_native_result ~id:None Map.Poly.empty [lambda_equality] `Unsat
       with `Unsat -> true | _ -> false);
  check "unsupported context keeps native lambda-free negative result"
    (match ZS.certify_shared_native_result ~id:None fenv [Formula.mk_false ()] `Unsat
       with `Unsat -> true | _ -> false);
  let supported = env ["lambda_boolean", entry ~args:[] (T_bool.make false)] in
  check "supported equations keep native lambda negative certificate"
    (match ZS.certify_shared_native_result ~id:None supported [lambda_equality] `Unsat
       with `Unsat -> true | _ -> false);
  check "supported full equations still decide negative query with array lambda"
    (match ZS.check_sat_without_retry ~timeout:(Some 1000) ~fresh_solver:true
       ~id:None supported [lambda_equality; Formula.mk_false ()] with `Unsat -> true | _ -> false);
  check "closed array model is independent under full payload traversal"
    (ZS.finite_model_value_is_independent fenv closed);
  check "payload traversal finds known calls inside array lambda"
    (not (ZS.finite_model_value_is_independent fenv dependent));
  let q3 = [q (int 3)] in
  check "public shared route accepts certified finite ground witness"
    (match ZS.check_sat ~timeout:(Some 1000) ~id:None fenv q3 with `Sat _ -> true | _ -> false);
  let global = Term.mk_var (var "finite_global") si in
  let global_env = env ["finite_global_f", ([(var "finite_arg", si)], si,
      global, false, Formula.mk_true ())] in
  let global_call = Term.mk_fvar_app (var "finite_global_f") [si] si [int 0] in
  let captured = Formula.forall [(var "finite_global", si)]
      (Formula.eq global_call global) in
  let refuse_scope label phi =
    check label (none (ZS.finite_defining_expansion global_env [phi])) in
  refuse_scope "finite expansion refuses definition global under forall" captured;
  check "supported ordinary equation route preserves quantified global semantics"
    (match ZS.check_sat ~timeout:(Some 1000) ~id:None global_env [captured]
       with `Unsat -> true | _ -> false);
  refuse_scope "finite expansion refuses definition global under exists"
    (Formula.exists [(var "finite_global", si)] (Formula.eq global_call global));
  refuse_scope "finite expansion refuses quantified embedded formula"
    (Formula.eq (T_bool.of_formula captured) (T_bool.make true));
  refuse_scope "finite expansion refuses definition global under formula let"
    (Formula.mk_let_formula (var "finite_global") si (int 0)
      (Formula.eq global_call global));
  refuse_scope "finite expansion refuses definition global under term let"
    (Formula.eq (Term.mk_let_term (var "finite_global") si (int 0) global_call) (int 0));
  refuse_scope "finite expansion refuses local recursive predicate scopes"
    (Formula.mk_letrec [] (Formula.eq global_call global));
  let fix = Predicate.mk_fix Predicate.Mu (Ident.Pvar "finite_local") []
      (Formula.eq global_call global) in
  let hidden_fixpoint = T_bool.of_formula (Formula.mk_atom (Atom.mk_app fix [])) in
  check "finite payload refuses predicate fixpoint bodies omitted by term visitors"
    (not (ZS.finite_model_value_is_independent global_env hidden_fixpoint));
  check "finite expansion refuses predicate fixpoint scopes"
    (none (ZS.finite_defining_expansion global_env
       [Formula.eq hidden_fixpoint (T_bool.make true)]));
  check "unrelated array universal remains a background count constraint"
    (positive (finite [q (int 3); Formula.forall [(var "finite_index", si)]
       (Formula.geq (T_array.mk_select si si a
          (Term.mk_var (var "finite_index") si)) (int 0))]));
  let defined_rank = Term.mk_var (var "finite_defined_rank") si in
  let depth nt at = Term.mk_fvar_app (var "finite_depth") [si; arr] si [nt; at] in
  let depth_body = T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.leq t (int 0))) (int 0)
      (T_int.mk_add (depth (T_int.mk_sub t (int 1)) a) (int 1)) in
  let rank_env = env ["finite_defined_rank", ([], si, int 17, false, Formula.mk_true ());
      "finite_depth", ([(var "finite_t", si); (var "finite_a", arr)], si,
        depth_body, true, Formula.mk_true ())] in
  let impossible = Formula.eq (depth defined_rank a) (int 0) in
  check "defined rank beyond expansion fuel has no exact finite expansion"
    (none (ZS.finite_defining_expansion rank_env [impossible]));
  check "known nullary rank cannot be pinned as a background variable"
    (none (ZS.check_sat_by_finite_defining_expansion ~timeout:(Some 1000)
       ~id:None rank_env [impossible]));
  check "pinned equality to original known rank is not known-free"
    (ZS.query_uses_known_functions rank_env [Formula.eq defined_rank (int 0)]);
  let chain_call i rank = Term.mk_fvar_app
      (var ("finite_chain_" ^ Int.to_string i)) [si; arr] si [rank; a] in
  let chain_entries = List.map (List.range 1 15) ~f:(fun i ->
      let chain_body = if i = 14 then t else
          T_bool.mk_if_then_else (T_bool.of_formula (Formula.leq t (int 0)))
            (int 0) (chain_call (i + 1) t) in
      "finite_chain_" ^ Int.to_string i,
      ([(var "finite_t", si); (var "finite_a", arr)], si,
       chain_body, false, Formula.mk_true ())) in
  let chain_env = env (("finite_defined_rank",
      ([], si, int 17, false, Formula.mk_true ())) :: chain_entries) in
  let chain_query = Formula.eq (chain_call 1 defined_rank) (int 0) in
  check "long acyclic chain with nullary rank is uniformly total"
    (ZS.has_total_defining_context ~id:None chain_env);
  check "long acyclic chain exceeds finite expansion fuel"
    (none (ZS.finite_defining_expansion chain_env [chain_query]));
  check "total acyclic chain cannot certify a false pinned known rank"
    (none (ZS.check_sat_by_finite_defining_expansion ~timeout:(Some 1000)
       ~id:None chain_env [chain_query]))

let optimizer_context_controls () =
  let module ZS = Z3Smt.Z3interface in
  let empty = Map.Poly.empty in
  let int = T_int.from_int in
  List.iter ["#S_0!0"; "#S_0!1"; "k!0"; "independent_soft_bool"] ~f:(fun name ->
    let b = Term.mk_var (var name) T_bool.SBool in
    check ("greedy tracking keeps satisfiable source Bool " ^ name)
      (Set.length (ZS.max_smt_of ~id:None empty 1
        [Formula.eq b (T_bool.mk_false ())]) = 1));
  let b = var "optimizer_bool" in
  let self = Term.mk_fvar_app (var "optimizer_bad") [T_bool.SBool]
      T_bool.SBool [Term.mk_var b T_bool.SBool] in
  let bad = Map.Poly.singleton (var "optimizer_bad")
      ([(b,T_bool.SBool)],T_bool.SBool,T_bool.of_formula
        (Formula.negate (Formula.of_bool_term self)),true,Formula.mk_true ()) in
  let key = var "optimizer_constant" in
  let good = Map.Poly.singleton key
      ([],T_int.SInt,int 0,true,Formula.mk_true ()) in
  let unsupported = Map.Poly.singleton (var "optimizer_real")
      ([],T_real.SReal,T_real.rzero (),true,Formula.mk_true ()) in
  let optimum env obj = ZS.check_opt ~id:None env [Formula.mk_true ()] ~max:false obj in
  check "empty optimizer context keeps ordinary result" (Option.is_some (optimum empty (int 0)));
  check "optimizer retains unused contradictory definitions" (Option.is_none (optimum bad (int 0)));
  check "optimizer accepts consistent complete definitions" (Option.is_some (optimum good (int 0)));
  check "unsupported optimizer context supplies no model" (Option.is_none (optimum unsupported (int 0)));
  let known = Term.mk_fvar_app key [] T_int.SInt [] in
  check "objective conversion reuses the complete definition declarations"
    (match optimum good known with
     | Some (Some lower,Some upper,_) -> Poly.equal lower (int 0) && Poly.equal upper (int 0)
     | _ -> false);
  check "greedy models retain unused contradictory definitions"
    (Set.is_empty (ZS.max_smt_of ~id:None bad 1 [Formula.mk_true ()]));
  check "greedy models accept consistent complete definitions"
    (Set.length (ZS.max_smt_of ~id:None good 1 [Formula.mk_true ()]) = 1);
  check "unsupported greedy context supplies no model"
    (Set.is_empty (ZS.max_smt_of ~id:None unsupported 1 [Formula.mk_true ()]));
  let marker = var "optimizer_marker" in
  let marker_term = Term.mk_var marker T_int.SInt in
  let models = ZS.max_smt_of ~id:None good 2
      [Formula.eq known (int 1); Formula.eq marker_term (int 0);
       Formula.eq marker_term (int 1)] in
  check "greedy reset retains hard equations across two candidate models"
    (Set.length models = 2
     && Set.for_all models ~f:(fun model ->
          List.exists model ~f:(fun ((name,_),value) ->
            Poly.(name = key) && Poly.equal value (Some (int 0)))));
  check "greedy candidate iteration retains both independent soft witnesses"
    (List.for_all [0;1] ~f:(fun value -> Set.exists models ~f:(fun model ->
       List.exists model ~f:(fun ((name,_),term) ->
         Poly.(name = marker) && Poly.equal term (Some (int value))))))

let core_label_identity_controls () =
  let module ZS = Z3Smt.Z3interface in
  let empty = Map.Poly.empty in
  let sat = function `Sat _ -> true | _ -> false in
  let exact keys = function
    | `Unsat got -> List.equal String.equal
        (List.sort ~compare:String.compare got) (List.sort ~compare:String.compare keys)
    | _ -> false in
  let boolean name = Term.mk_var (var name) T_bool.SBool in
  List.iter ["tracked_user_b"; "0"; "k!0"; "label!0"; "|quoted label|"; "space label"]
    ~f:(fun name ->
      let phi = Formula.eq (boolean name) (T_bool.mk_false ()) in
      check ("tracking label cannot constrain source Bool " ^ name)
        (sat (ZS.check_sat_unsat_core ~timeout:(Some 1000) ~id:None empty
          (Map.Poly.singleton name phi))));
  let px = Term.mk_var (var "core_qx") T_int.SInt in
  let clauses = Map.Poly.of_alist_exn
      ["a", Formula.eq px (T_int.from_int 0);
       "Formula-a", Formula.eq px (T_int.from_int 1)] in
  Map.Poly.iteri clauses ~f:(fun ~key ~data ->
    check ("QSAT original clause alone is satisfiable " ^ key)
      (match ZS.check_sat ~timeout:(Some 1000) ~fresh_solver:true ~id:None empty [data]
       with `Sat _ -> true | _ -> false));
  let ctx = Z3.mk_context [("model", "true"); ("unsat_core", "true")] in
  let solver = Z3.Solver.mk_solver ctx None in
  let tracking_state = ZS.create_core_tracking_state () in
  let qsat = ZS.incr_check_sat_unsat_core ~tracking_state ~id:None
      ~timeout:(Some 1000) ~qvars:(Map.Poly.singleton (Ident.Pvar "Q") 1)
      solver ctx empty Set.Poly.empty clauses in
  check "QSAT core retains both independent external clause IDs"
    (exact ["a"; "Formula-a"] qsat);
  check "QSAT returned core is independently unsatisfiable"
    (match qsat with
     | `Unsat keys -> (match ZS.check_sat ~timeout:(Some 1000) ~fresh_solver:true
         ~id:None empty (List.map keys ~f:(Map.Poly.find_exn clauses)) with
         | `Unsat -> true | _ -> false)
     | _ -> false);
  List.iter [0; 1; 2] ~f:(fun mode ->
    let solver = Z3.Solver.mk_solver ctx None in
    let tracking_state = ZS.create_core_tracking_state () in
    let labels = ref [] in
    let ask ?(asserted=false) entries = ZS.incr_check_sat_unsat_core
      ~tracking_state ~id:None ~timeout:(Some 1000) ~asserted
      ?fresh_labels:(if mode = 0 then None else Some labels)
      ~fresh_after_undecided:(mode = 2) solver ctx empty Set.Poly.empty
      (Map.Poly.of_alist_exn entries) in
    let b = boolean "k!0" in
    let no = Formula.eq b (T_bool.mk_false ()) in
    let yes = Formula.eq b (T_bool.mk_true ()) in
    let label suffix = sprintf "tracking mode%d %s" mode suffix in
    check (label "first clause Sat") (sat (ask ["same printed k!0", no]));
    Z3.Solver.push solver;
    check (label "accumulated core recovers original IDs")
      (exact ["same printed k!0"; "new clause"] (ask ["new clause", yes]));
    check (label "asserted reask recovers original IDs")
      (exact ["same printed k!0"; "new clause"] (ask ~asserted:true []));
    Z3.Solver.pop solver 1;
    check (label "pop restores satisfiable question") (sat (ask []));
    Z3.Solver.push solver;
    check (label "repeated original ID is deduplicated")
      (exact ["same printed k!0"] (ask ["same printed k!0", yes]));
    Z3.Solver.pop solver 1);
  let tracking_state = ZS.create_core_tracking_state () in
  tracking_state.next_tracking_id <- 0x40000000;
  let solver = Z3.Solver.mk_solver ctx None in
  let count = List.length (Z3.Solver.get_assertions solver) in
  check "tracking identifier exhaustion refuses without solver mutation"
    ((try ignore (ZS.incr_check_sat_unsat_core ~tracking_state ~id:None
         solver ctx empty Set.Poly.empty
         (Map.Poly.singleton "exhausted" (Formula.mk_false ()))); false
      with Failure message -> String.is_substring message ~substring:"identifier space exhausted")
     && List.length (Z3.Solver.get_assertions solver) = count
     && tracking_state.next_tracking_id = 0x40000000);
  let solver = Z3.Solver.mk_solver ctx None in
  Z3.Solver.assert_and_track solver (Z3.Boolean.mk_false ctx)
    (Z3.Boolean.mk_const ctx (Z3.Symbol.mk_int ctx 123));
  check "unregistered native core literal gives Unknown"
    (match ZS.incr_check_sat_unsat_core
       ~tracking_state:(ZS.create_core_tracking_state ()) ~id:None ~asserted:true
       solver ctx empty Set.Poly.empty empty with `Unknown _ -> true | _ -> false)

(* Real formals and results take part in the necessary-instance refutation
   exactly as integer ones do: at 0.0 and at every real literal a call of the
   same function passes at that position.  Each instance is a consequence of
   the universally closed equation, so only an unsat is read. *)
let real_instance_controls () =
  let rsort = T_real.SReal in
  let x = var "real_x" in
  let xt = Term.mk_var x rsort in
  let rapp name args =
    Term.mk_fsym_app (FVar (var name, List.map args ~f:(fun _ -> rsort), rsort)) args in
  let one = T_real.mk_real Q.one and lit = T_real.mk_real (Q.of_string "5/2") in
  let renv name body = Map.Poly.singleton (var name)
      ([ (x, rsort) ], rsort, body, true, Formula.mk_true ()) in
  let refutes ?(phis = []) fenv =
    Z3Smt.Z3interface.refutes_defining_context_by_instances ~phis ~id:None fenv in
  check "real self increment is refuted"
    (refutes (renv "real_self" (T_real.mk_radd (rapp "real_self" [ xt ]) one)));
  check "real identity is no refutation"
    (not (refutes (renv "real_ident" (rapp "real_ident" [ xt ]))));
  let cell inc =
    let call = rapp "real_cell" [ lit ] in
    T_bool.mk_if_then_else (T_bool.of_formula (Formula.eq xt lit))
      (if inc then T_real.mk_radd call one else call) (T_real.mk_real Q.zero) in
  check "real literal cell is refuted"
    (refutes (renv "real_cell" (cell true)));
  check "real literal cell twin is no refutation"
    (not (refutes (renv "real_cell" (cell false))));
  check "real literal cell gives two instances"
    (List.length
       (Z3Smt.Z3interface.defining_equation_instances_of (renv "real_cell" (cell true)))
     = 2);
  let nullary = Map.Poly.singleton (var "real_c")
      ([], rsort, T_real.mk_radd (Term.mk_var (var "real_c") rsort) one, true,
       Formula.mk_true ()) in
  check "real nullary self increment is refuted" (refutes nullary);
  check "real result over an integer formal is refuted"
    (refutes (Map.Poly.singleton (var "int_real")
                ([ (var "int_x", T_int.SInt) ], rsort,
                 T_real.mk_radd
                   (Term.mk_fsym_app (FVar (var "int_real", [ T_int.SInt ], rsort))
                      [ Term.mk_var (var "int_x") T_int.SInt ]) one,
                 true, Formula.mk_true ())));
  check "real signatures stay outside full admission"
    (not (Z3Smt.Z3interface.supports_defining_equations (renv "real_ident" (rapp "real_ident" [ xt ]))))

(* Region representatives: a definition whose guard changes at a constant is
   instantiated around that constant, and the point is shared with a caller
   that passes its formal unchanged.  [g x = ite (x > 5) 1 0] read by
   [f x = ite (g x > 1/2) (f x + 1) (f x)] has no model ([f 6 = f 6 + 1]),
   though its instances at 0 alone are consistent; the twin whose [f] adds
   nothing has a model and must not be refuted. *)
let region_instance_controls () =
  let isort = T_int.SInt and rsort = T_real.SReal in
  let x = var "reg_x" in
  let xt = Term.mk_var x isort in
  let half = T_real.mk_real (Q.of_string "1/2") in
  let g_body =
    T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.gt xt (T_int.mk_int (Z.of_int 5))))
      (T_real.mk_real Q.one) (T_real.mk_real Q.zero) in
  let gapp = Term.mk_fsym_app (FVar (var "reg_g", [ isort ], rsort)) [ xt ] in
  let fapp = Term.mk_fsym_app (FVar (var "reg_f", [ isort ], isort)) [ xt ] in
  let env inc =
    let f_body =
      T_bool.mk_if_then_else
        (T_bool.of_formula (Formula.gt gapp half))
        (if inc then T_int.mk_add fapp (T_int.mk_int Z.one) else fapp) fapp in
    Map.Poly.of_alist_exn
      [ (var "reg_g", ([ (x, isort) ], rsort, g_body, true, Formula.mk_true ()));
        (var "reg_f", ([ (x, isort) ], isort, f_body, true, Formula.mk_true ())) ] in
  let refutes fenv =
    Z3Smt.Z3interface.refutes_defining_context_by_instances ~id:None fenv in
  check "guard threshold through a callee is refuted" (refutes (env true));
  check "guard threshold twin is no refutation" (not (refutes (env false)));
  check "region points stay off by default"
    (List.length (Z3Smt.Z3interface.defining_equation_instances_of (env true)) = 2);
  check "region points instantiate both functions at 0 and 4, 5, 6"
    (List.length
       (Z3Smt.Z3interface.defining_equation_instances_of ~region_points:true (env true))
     = 8)

let () =
  let old_hook = !Z3Smt.Z3interface.rec_func_decl_hook in
  let native_declarations = ref 0 in
  (Z3Smt.Z3interface.rec_func_decl_hook := fun _ _ -> incr native_declarations);
  Exn.protect
    ~finally:(fun () -> Z3Smt.Z3interface.rec_func_decl_hook := old_hook)
    ~f:(fun () ->
      (* All 16 truth functions h and each assertion about the free p:
         b(x)=h(b(x),p). Enumerate p and the two cells of b independently. *)
      for mask = 0 to 15 do
        let fenv = env [ ("b", entry (term_table mask (app "b" [ xt ]) pt)) ] in
        List.iter [ None; Some false; Some true ] ~f:(fun pinned ->
            let expected =
              List.exists values ~f:(fun p ->
                  Option.value_map pinned ~default:true ~f:(Bool.equal p)
                  && List.exists tables ~f:(fun tab ->
                      List.for_all values ~f:(fun x ->
                          Bool.equal (table_cell tab x)
                            (table_value mask (table_cell tab x) p))))
            in
            let phi =
              match pinned with
              | None -> Formula.mk_true ()
              | Some p -> Formula.eq pt (T_bool.make p)
            in
            verdict (sprintf "feedback truth table %d" mask) fenv phi expected)
      done;
      (* All 256 mutually recursive equation pairs b(x)=h(c(x),x),
         c(x)=g(b(x),x), with an independent search over both tables. *)
      for h = 0 to 15 do
        for g = 0 to 15 do
          let fenv =
            env
              [
                ("b", entry (term_table h (app "c" [ xt ]) xt));
                ("c", entry (term_table g (app "b" [ xt ]) xt));
              ]
          in
          let expected =
            List.exists tables ~f:(fun b ->
                List.exists tables ~f:(fun c ->
                    List.for_all values ~f:(fun x ->
                        Bool.equal (table_cell b x)
                          (table_value h (table_cell c x) x)
                        && Bool.equal (table_cell c x)
                             (table_value g (table_cell b x) x))))
          in
          verdict
            (sprintf "mutual truth tables %d/%d" h g)
            fenv (Formula.mk_true ()) expected
        done
      done;
      let identity = env [ ("b", entry (app "b" [ xt ])) ] in
      let contradiction =
        env [ ("b", entry (T_bool.negate (app "b" [ xt ]))) ]
      in
      verdict "called identity" identity
        (Formula.of_bool_term (app "b" [ T_bool.mk_true () ]))
        true;
      verdict "called self-negation" contradiction
        (Formula.of_bool_term (app "b" [ T_bool.mk_true () ]))
        false;
      verdict "nullary self-negation"
        (env [ ("b", entry ~args:[] (T_bool.negate (app "b" []))) ])
        (Formula.mk_true ()) false;
      verdict "nullary identity"
        (env [ ("b", entry ~args:[] (app "b" [])) ])
        (Formula.mk_true ()) true;
      let two = [ (var "x", bsort); (var "y", bsort) ] in
      let yt = Term.mk_var (var "y") bsort in
      let xy = app "b" [ xt; yt ] in
      verdict "two-argument unused contradiction"
        (env [ ("b", entry ~args:two (T_bool.negate xy)) ])
        (Formula.mk_true ()) false;
      verdict "two-argument acyclic called"
        (env [ ("b", entry ~args:two (term_table 6 xt yt)) ])
        (Formula.of_bool_term
           (app "b" [ T_bool.mk_false (); T_bool.mk_true () ]))
        true;
      (* Reuse the same names across opposite contexts, even with optional
         reachability slicing and the clean-context pool enabled. *)
      let pruning = Z3Smt.Z3interface.reached_functions_only () in
      let pooling = Atomic.get Z3Smt.Z3interface.clean_reset_pool in
      Atomic.set Z3Smt.Z3interface.declare_reached_functions_only true;
      Z3Smt.Z3interface.set_clean_reset_pool true;
      Exn.protect
        ~finally:(fun () ->
          Atomic.set Z3Smt.Z3interface.declare_reached_functions_only pruning;
          Z3Smt.Z3interface.set_clean_reset_pool pooling)
        ~f:(fun () ->
          verdict "pruning cannot drop contradiction" contradiction
            (Formula.mk_true ()) false;
          verdict "next identity context" identity (Formula.mk_true ()) true;
          verdict "next contradictory context" contradiction
            (Formula.mk_true ()) false);
      integer_controls ();
      check "ordinary declarations only" (!native_declarations = 0));
  check "empty environment keeps ordinary path"
    (not (Z3Smt.Z3interface.supports_boolean_equations Map.Poly.empty));
  let int_result =
    Map.Poly.singleton (var "i")
      (params, T_int.SInt, T_int.zero (), true, Formula.mk_true ())
  in
  let int_arg =
    Map.Poly.singleton (var "i")
      ( [ (var "x", T_int.SInt) ],
        bsort,
        T_bool.mk_true (),
        true,
        Formula.mk_true () )
  in
  let property =
    Map.Poly.singleton (var "b")
      (params, bsort, app "b" [ xt ], true, Formula.mk_false ())
  in
  List.iter
    [
      ("integer result", int_result);
      ("integer argument", int_arg);
      ("nontrivial property", property);
    ]
    ~f:(fun (name, fenv) ->
      check
        (name ^ " is outside the Boolean-only family")
        (not (Z3Smt.Z3interface.supports_boolean_equations fenv)));
  check "empty environment outside full-equation override"
    (not (Z3Smt.Z3interface.supports_defining_equations Map.Poly.empty));
  List.iter [ int_result; int_arg ] ~f:(fun fenv ->
      check "integer signature admitted by scalar guard"
        (Z3Smt.Z3interface.supports_defining_equations fenv));
  check "nontrivial property still outside scalar guard"
    (not (Z3Smt.Z3interface.supports_defining_equations property));
  List.iter
    [ T_real.SReal; T_array.SArray (T_int.SInt, T_int.SInt) ]
    ~f:(fun s ->
      let fenv =
        env [ ("other", ([], s, Term.mk_dummy s, true, Formula.mk_true ())) ]
      in
      check "other result sort outside scalar guard"
        (not (Z3Smt.Z3interface.supports_defining_equations fenv)));
  let rejects f =
    try
      ignore (f ());
      false
    with Invalid_argument _ -> true
  in
  check "full equations cannot use pooled solver"
    (rejects (fun () ->
         Z3Smt.Z3interface.check_sat_base ~defining_equations:true ~id:None
           int_result
           [ Formula.mk_true () ]));
  check "full equations cannot omit nontrivial property"
    (rejects (fun () ->
         Z3Smt.Z3interface.check_sat_base ~fresh_solver:true
           ~defining_equations:true ~id:None property
           [ Formula.mk_true () ]));
  (* A negative control deliberately removes the full-equation override from
     a fresh native query. Its actual Sat guards against vacuous tests: the
     same inconsistent environment above is refuted by the repaired entry. *)
  let native_bad =
    env
      [
        ( "f",
          ( [ (var "x", T_int.SInt) ],
            T_int.SInt,
            T_int.mk_add
              (Term.mk_fsym_app
                 (FVar (var "f", [ T_int.SInt ], T_int.SInt))
                 [ Term.mk_var (var "x") T_int.SInt ])
              (T_int.from_int 1),
            true,
            Formula.mk_true () ) );
      ]
  in
  let native =
    Z3Smt.Z3interface.check_sat_base ~fresh_solver:true ~id:None native_bad
      [ Formula.mk_true () ]
  in
  printf "NEGATIVE native override omitted: %s\nENV %s\n%!"
    (match native with
    | `Sat _ -> "sat"
    | `Unsat -> "unsat"
    | `Timeout -> "timeout"
    | `Unknown reason -> "unknown: " ^ reason)
    (FunEnv.str_of native_bad);
  check "native negative control actually returns Sat"
    (match native with `Sat _ -> true | _ -> false);
  (* These previously answered recursive-body controls must stay outside automatic
     integer admission. Reader
     loads restore the process-global environment, just as in context tests. *)
  List.iter [ "recursive_int_sat"; "unused_sat"; "shadow_sat" ] ~f:(fun name ->
      let saved = get_fenv () in
      let fenv =
        Exn.protect ~finally:(fun () -> set_fenv saved) ~f:(fun () ->
            set_fenv Map.Poly.empty;
            ignore
              (SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                 ("benchmarks/SMT/simple/body_let_" ^ name ^ ".smt2"));
            get_fenv ())
      in
      check (name ^ " is outside the Boolean family")
        (not (Z3Smt.Z3interface.supports_boolean_equations fenv));
      check (name ^ " is outside automatic pointwise admission")
        (not (Z3Smt.Z3interface.supports_defining_equations fenv));
      check (name ^ " ground instances do not refute its SAT model")
        (not (Z3Smt.Z3interface.refutes_defining_context_by_instances ~id:None fenv));
      check (name ^ " has a guarded natural-rank totality certificate")
        (Z3Smt.Z3interface.has_total_defining_context ~id:None fenv);
      check (name ^ " has a verified projection context model")
        (Option.is_some (Z3Smt.Z3interface.defining_context_projection_model
                           ~id:None fenv [Formula.mk_true ()])));
  ground_instance_controls ();
  shared_context_controls ();
  base_session_context_boundaries ();
  shared_range_correlation_controls ();
  unsupported_shared_model_controls ();
  generated_size_alias_controls ();
  let module Z = Z3Smt.Z3interface in
  let hook = !Z.query_solver_hook in
  let query id phi = Z.check_sat_base ~id:(Some id) Map.Poly.empty [phi] in
  let is_sat = function `Sat _ -> true | _ -> false in
  check "pooled callback cleanup prime" (is_sat (query 99222 (Formula.mk_true ())));
  let raised =
    Fun.protect ~finally:(fun () -> Z.query_solver_hook := hook) (fun () ->
      Z.query_solver_hook := (fun ctx solver ->
        Z3.Solver.add solver [Z3.Boolean.mk_false ctx];
        failwith "query cleanup probe");
      try ignore (query 99222 (Formula.mk_true ())); false
      with Failure msg -> String.equal msg "query cleanup probe")
  in
  check "pooled callback exception propagates" raised;
  check "pooled callback exception removes asserted false"
    (is_sat (query 99222 (Formula.mk_true ())));
  let quantified_x = Term.mk_var (var "cleanup_quantified_x") T_int.SInt in
  let quantified = Formula.mk_forall [(var "cleanup_quantified_x", T_int.SInt)]
    (Formula.eq quantified_x quantified_x) in
  check "unscoped cleanup prime" (is_sat (query 99223 quantified));
  let quantified_raised =
    Fun.protect ~finally:(fun () -> Z.query_solver_hook := hook) (fun () ->
      Z.query_solver_hook := (fun ctx solver ->
        Z3.Solver.add solver [Z3.Boolean.mk_false ctx];
        failwith "unscoped cleanup probe");
      try ignore (query 99223 quantified); false
      with Failure msg -> String.equal msg "unscoped cleanup probe")
  in
  check "unscoped callback exception propagates" quantified_raised;
  (* The next query is quantifier-free so its entry does not reset a leaked
     assertion. Sat therefore checks the previous query's exit cleanup. *)
  check "unscoped callback exception resets asserted false"
    (is_sat (query 99223 (Formula.mk_true ())));
  let pooling = Atomic.get Z.clean_reset_pool in
  Fun.protect ~finally:(fun () -> Z.set_clean_reset_pool pooling) (fun () ->
    Z.set_clean_reset_pool true;
    let fresh () = Z.check_sat_base ~fresh_solver:true ~id:(Some 99224)
      Map.Poly.empty [Formula.mk_true ()] in
    check "clean lease cleanup prime" (is_sat (fresh ()));
    let dropped = Atomic.get Z.clean_pool_dropped_raised in
    let returned = Atomic.get Z.clean_pool_returned in
    let fresh_raised =
      Fun.protect ~finally:(fun () -> Z.query_solver_hook := hook) (fun () ->
        Z.query_solver_hook := (fun ctx solver ->
          Z3.Solver.add solver [Z3.Boolean.mk_false ctx];
          failwith "clean lease cleanup probe");
        try ignore (fresh ()); false
        with Failure msg -> String.equal msg "clean lease cleanup probe")
    in
    check "clean lease callback exception propagates" fresh_raised;
    check "clean lease callback exception discards rather than returns lease"
      (Atomic.get Z.clean_pool_dropped_raised = dropped + 1
       && Atomic.get Z.clean_pool_returned = returned);
    check "clean lease after callback exception remains Sat" (is_sat (fresh ())));
  let parsing_env : SMT.Problem.envs =
    { decl_reading = SMT.Problem.Uninterpreted; uni_sort = Set.Poly.empty;
      uni_senv = Map.Poly.singleton (var "x") T_int.SInt;
      exi_senv = Map.Poly.empty; dep_map = Map.Poly.empty;
      kind_map = Map.Poly.empty; fenv = Map.Poly.empty;
      dtenv = Map.Poly.empty; lifted_universals = Map.Poly.empty;
      candidates = Map.Poly.empty } in
  List.iter [false; true] ~f:(fun inline ->
    List.iter [false; true] ~f:(fun as_term ->
      List.iter [false; true] ~f:(fun equal_to_self ->
        let name = sprintf "#tvar%d" (Atomic.get Ident.tvar_count) in
        let rhs = if equal_to_self then "x" else sprintf "|%s|" name in
        let source = sprintf
          "(forall ((x Int)) (forall ((|%s| Int)) (= x %s)))" name rhs in
        let sexp = List.hd_exn
          (SMT.Parser.program SMT.Lexer.token (Lexing.from_string source)) in
        let parsed =
          if as_term then Formula.of_bool_term
            (SMT.Smtlib2.of_term ~print:(fun _ -> ()) ~inline parsing_env sexp)
          else SMT.Smtlib2.of_formula ~print:(fun _ -> ()) ~inline parsing_env sexp
        in
        let result = Z.check_sat_base ~fresh_solver:true ~id:None
          Map.Poly.empty [parsed] in
        check (sprintf "direct %s fresh binder inline=%b self=%b"
          (if as_term then "term" else "formula") inline equal_to_self)
          (if equal_to_self then is_sat result else Poly.equal result `Unsat))));
  core_label_identity_controls ();
  optimizer_context_controls ();
  finite_count_witness_controls ();
  real_instance_controls ();
  region_instance_controls ();
  printf "%d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 then exit 1
