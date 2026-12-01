(* A native [sat] to a query that applies a known (defined) function is
   accepted by [Z3interface.check_sat] only when it is certified without the
   native solver's interpretation of that function: the defining context is
   total and first-order, and the query, with the model's other values
   substituted and the definitions unfolded along their guards, is valid with
   no known function left.

   Pinned in both directions:
   - a structural [length] over a list: satisfiable queries applying it get a
     [sat] whose model makes them true when evaluated by the definition;
   - the same queries under a self-negating or a non-terminating definition
     (no standard interpretation), or one whose termination the totality
     certificate does not prove, never get a [sat];
   - at the certificate itself: a model under which the unfolded query is
     false, and a model that leaves a guard's variable unassigned, are both
     refused (a mutant that skips the residual check is told apart);
   - an array [lambda] in the model is certified exactly when its body
     mentions no defined symbol, and a lambda in the query counts as using a
     defined symbol exactly when its body mentions (or binds) one. *)
open Core
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check label cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" label)

let initial_dtenv = get_dtenv ()
let initial_fenv = get_fenv ()

let with_text text f =
  let path = Filename_unix.temp_file "known_fn_sat_cert" ".smt2" in
  Exn.protect
    ~finally:(fun () -> Sys_unix.remove path)
    ~f:(fun () ->
      Out_channel.write_all path ~data:text;
      f path)

let header =
  "(set-logic HORN)\n\
   (declare-sort X 0)\n\
   (declare-datatypes ((List 1)) ((par (T) ((nil) (cons (hd T) (tl (List \
   T)))))))\n"

(* Each query [q] over free [l1], [l2] is written as the assertion
   [forall l1 l2. not q]; the query handed to the solver is the negation of
   its body, as a validation question is. *)
let load defs queries =
  let text =
    header ^ defs
    ^ String.concat
        (List.map queries ~f:(fun q ->
             "(assert (forall ((l1 (List X)) (l2 (List X))) (not " ^ q
             ^ ")))\n"))
    ^ "(check-sat)\n"
  in
  with_text text (fun path ->
      set_dtenv initial_dtenv;
      set_fenv initial_fenv;
      let pcsp =
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true path
      in
      let fenv = PCSP.Problem.fenv_of pcsp in
      set_fenv fenv;
      let phis =
        Set.to_list (PCSP.Problem.old_formulas_of pcsp)
        |> List.map ~f:(fun phi ->
               let _, body, _ = Formula.let_forall_or_formula phi in
               Formula.negate body)
      in
      (fenv, phis))

let ask fenv phi =
  printf "ask %s\n%!" (Formula.str_of phi);
  let r = Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~fresh_solver:true ~id:None fenv [ phi ] in
  printf "  -> %s\n%!" (match r with `Sat _ -> "sat" | `Unsat -> "unsat" | `Unknown m -> "unknown " ^ m | `Timeout -> "timeout");
  r
let is_sat = function `Sat _ -> true | _ -> false

let length_def =
  "(define-fun-rec length ((x (List X))) Int (ite ((_ is nil) x) 0 (+ 1 \
   (length (tl x)))))\n"

let queries =
  [
    "(and ((_ is cons) l1) (= (length l1) 2))";
    "(not (= (length l1) (length l2)))";
    "(= (+ (length l1) (length l2)) 3)";
  ]

let formal_head_tests () =
  (* A scalar formal and a first-order function head occupy separate typed
     namespaces. f is constant false, whatever its scalar argument. Renaming
     the head a while instantiating formal a instead turns f(x)/f(y) into the
     unrelated functions x(0)/y(0), which return false/true. *)
  let collision_a = Ast.Ident.Tvar "audit_formal_head_a" in
  let collision_x = Ast.Ident.Tvar "audit_formal_head_x" in
  let collision_y = Ast.Ident.Tvar "audit_formal_head_y" in
  let collision_f = Ast.Ident.Tvar "audit_formal_head_f" in
  let collision_u = Ast.Ident.Tvar "audit_formal_head_u" in
  let collision_app head arg =
    Term.mk_fvar_app head [ T_int.SInt ] T_bool.SBool [ arg ]
  in
  let collision_constant value =
    ([ (collision_u, T_int.SInt) ], T_bool.SBool, T_bool.make value,
     false, Formula.mk_true ())
  in
  let collision_env =
    Map.Poly.of_alist_exn
      [ collision_a, collision_constant false;
        collision_x, collision_constant false;
        collision_y, collision_constant true;
        collision_f,
        ([ (collision_a, T_int.SInt) ], T_bool.SBool,
         collision_app collision_a (T_int.zero ()), false,
         Formula.mk_true ()) ]
  in
  let collision_query =
    Formula.mk_exists
      [ (collision_x, T_int.SInt); (collision_y, T_int.SInt) ]
      (Formula.neq
         (collision_app collision_f (Term.mk_var collision_x T_int.SInt))
         (collision_app collision_f (Term.mk_var collision_y T_int.SInt)))
  in
  (* Independent manual reduction: f's body calls the fixed a, whose body is
     false. The quantified arguments do not occur in that defining body. *)
  let collision_expected =
    Formula.mk_exists
      [ (collision_x, T_int.SInt); (collision_y, T_int.SInt) ]
      (Formula.neq (T_bool.make false) (T_bool.make false))
  in
  check "formal/function head collision: intended query is false"
    (match Z3Smt.Z3interface.check_sat_base ~id:None (FunEnv.mk_empty ())
       [collision_expected] with `Unsat -> true | _ -> false);
  check "formal/function head collision: context is total and nonrecursive"
    (Z3Smt.Z3interface.has_total_defining_context ~id:None collision_env
     && not
          (Z3Smt.Z3interface.recursive_function_under_binder collision_env
             collision_query));
  check "formal/function head collision: helper refuses false certificate"
    (not
       (Z3Smt.Z3interface.known_function_sat_is_certified ~id:None
          collision_env [ collision_query ] []));
  check "formal/function head collision: outer certificate refuses"
    (match
       Z3Smt.Z3interface.certify_shared_native_result ~id:None collision_env
         [ collision_query ] (`Sat [])
     with
     | `Sat _ -> false
     | _ -> true);
  (* Same spelling is harmless when the formal is absent from FVar heads. *)
  let collision_safe_env =
    Map.Poly.set collision_env ~key:collision_f
      ~data:([ (collision_a, T_int.SInt) ], T_bool.SBool,
             T_bool.make false, false, Formula.mk_true ())
  in
  check "formal/function head collision: independent safe formal stays certified"
    (Z3Smt.Z3interface.known_function_sat_is_certified ~id:None
       collision_safe_env
       [ Formula.eq
           (collision_app collision_f (T_int.zero ()))
           (T_bool.make false) ] []);
  check "formal/function head collision: unfolding itself refuses"
    (Option.is_none (Ast.Evaluator.unfold_rec_apps ~fenv:collision_env collision_query));
  let nested_arg = Ast.Ident.Tvar "audit_nested_arg" in
  let nested_body =
    Term.mk_fsym_app
      (T_bool.Formula (Formula.mk_forall [(collision_y, T_int.SInt)]
        (Formula.eq (collision_app collision_y (T_int.zero ())) (T_bool.make true)))) []
  in
  let nested_query argument = Formula.mk_exists [(argument, T_int.SInt)]
    (Formula.eq (collision_app collision_f (Term.mk_var argument T_int.SInt))
      (T_bool.make true)) in
  let nested_env = Map.Poly.of_alist_exn
    [collision_y, collision_constant false;
     collision_f, ([(nested_arg, T_int.SInt)], T_bool.SBool, nested_body,
       false, Formula.mk_true ())] in
  (* Predict without resetting the counter; no constructor below draws a name.
     The old substitution freshened the inner y to this known function name. *)
  let next_head = Ast.Ident.Tvar
    (Ast.Ident.default_tvar_prefix ^ Int.to_string (Atomic.get Ast.Ident.tvar_count)) in
  let nested_env = Map.Poly.set nested_env ~key:next_head
      ~data:(collision_constant true) in
  check "nested scalar/function head collision: unfolding refuses capture"
    (Option.is_none (Ast.Evaluator.unfold_rec_apps ~fenv:nested_env
      (nested_query collision_y)));
  check "nested scalar/function head collision: disjoint argument still unfolds"
    (match Ast.Evaluator.unfold_rec_apps ~fenv:nested_env
       (nested_query collision_x) with
     | Some residual ->
         (match Z3Smt.Z3interface.check_sat_base ~id:None (FunEnv.mk_empty ())
           [residual] with `Unsat -> true | _ -> false)
     | None -> false);
  let eliminable_body = Term.mk_fsym_app
    (T_bool.Formula (Formula.eq
      (collision_app collision_a (T_int.zero ()))
      (collision_app collision_y (T_int.zero ())))) [] in
  let eliminable_env = Map.Poly.set collision_env ~key:collision_f
    ~data:([(collision_a, T_int.SInt)], T_bool.SBool, eliminable_body,
      false, Formula.mk_true ()) in
  let eliminable_query = Formula.eq
    (collision_app collision_f (Term.mk_var collision_y T_int.SInt))
    (T_bool.make true) in
  let eliminable_result = Ast.Evaluator.unfold_eliminable_apps
    ~fenv:eliminable_env eliminable_query in
  check "eliminable formal/function head collision: unsafe application retained"
    (not (Formula.is_true eliminable_result)
     && Set.exists (Formula.fvar_apps_of eliminable_result) ~f:(function
       | Term.FunApp (FVar (head, _, _), _, _) -> Ast.Ident.tvar_equal head collision_f
       | _ -> false));
  check "eliminable formal/function head collision: safe constant still unfolds"
    (Formula.is_false (Ast.Evaluator.unfold_eliminable_apps
      ~fenv:collision_safe_env eliminable_query));
  ()

(* Typed API boundary: scalar formals and independent background function
   heads can share a spelling. Reader alpha conversion is not exercised here. *)
let measure_scope_tests () =
  let x = Ast.Ident.Tvar "measure_scope_x"
  and z = Ast.Ident.Tvar "measure_scope_z"
  and f = Ast.Ident.Tvar "measure_scope_f" in
  let si = T_int.SInt in
  let vx = Term.mk_var x si and vz = Term.mk_var z si in
  let zero = T_int.zero () and one = T_int.one () in
  let app head args = Term.mk_fvar_app head (List.map args ~f:(fun _ -> si)) si args in
  let mx = app x [ vx ] and mz = app z [ vz ] in
  let guard a b = Formula.and_of
      [ Formula.geq a zero; Formula.gt a b ] in
  let body = T_bool.ifte (guard mx mz)
      (T_int.mk_add (app f [ vz; vz ]) one) zero in
  let fenv = Map.Poly.singleton f
      ([ (x, si); (z, si) ], si, body, false, Formula.mk_true ()) in
  let sub = Map.Poly.of_alist_exn [ (x, vz); (z, vz) ] in
  let old_measure = Term.subst sub mx in
  check "measure scope: old substitution changes independent function head"
    (Poly.equal old_measure mz);
  let valid phi = match Z3Smt.Z3interface.check_sat_base
      ~timeout:(Some 1000) ~fresh_solver:true ~id:None (FunEnv.mk_empty ())
      [ Formula.mk_neg phi ] with
    | `Unsat -> true
    | _ -> false in
  check "measure scope: old manufactured rank obligation is valid"
    (valid (Formula.mk_imply (guard mx mz)
              (Formula.and_of [ Formula.geq mx zero; Formula.lt old_measure mx ])));
  let x0 = app x [ zero ] and z0 = app z [ zero ] in
  let pins = [ Formula.eq x0 one; Formula.eq z0 zero ] in
  let f00 = app f [ zero; zero ] in
  (* This is the defining equation at the scalar arguments (0,0), constructed
     directly so the independent x/z heads retain their actual meaning. *)
  let necessary_instance = Formula.eq f00
      (T_bool.ifte (guard x0 z0) (T_int.mk_add f00 one) zero) in
  check "measure scope: pinned background and one actual equation are inconsistent"
    (match Z3Smt.Z3interface.check_sat_base ~timeout:(Some 1000)
        ~fresh_solver:true ~id:None (FunEnv.mk_empty ())
        (necessary_instance :: pins) with `Unsat -> true | _ -> false);
  let saved = get_declared_measures () in
  Exn.protect ~finally:(fun () -> set_declared_measures saved)
    ~f:(fun () ->
      add_declared_measure f mx;
      check "measure scope: unsafe totality certificate is refused"
        (not (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None fenv));
      check "measure scope: memoized totality certificate is refused"
        (not (Z3Smt.Z3interface.has_total_defining_context ~id:None fenv));
      check "measure scope: unused-known-function Sat fast path is refused"
        (match Z3Smt.Z3interface.certify_shared_native_result ~id:None fenv pins (`Sat []) with
         | `Sat _ -> false | _ -> true));
  let n = Ast.Ident.Tvar "measure_scope_n"
  and down = Ast.Ident.Tvar "measure_scope_down" in
  let vn = Term.mk_var n si in
  let ordinary = Map.Poly.singleton down
      ([ (n, si) ], si,
       T_bool.ifte (Formula.gt vn zero)
         (T_int.mk_add (app down [ T_int.mk_sub vn one ]) one) zero,
       false, Formula.mk_true ()) in
  check "measure scope: ordinary integer descent remains total"
    (Z3Smt.Z3interface.has_total_defining_context_uncached
       ~declared:(Map.Poly.singleton down vn) ~id:None ordinary)

(* A background value that is an array [lambda] is a certified part of a
   countermodel exactly when its body mentions no defined symbol.  Pinned in
   both directions, at the value predicate and at the certificate itself: a
   lambda over constants is accepted and returned, a lambda whose body applies
   the defined [lam_f] is refused, and so are a lambda binding a variable
   spelled like [lam_f] (no scope tracking, so refused conservatively) and a
   plain alias of [lam_f].  The mutant that refused every lambda in a context
   defining anything is told apart by the first case. *)
let lambda_value_tests () =
  let si = T_int.SInt in
  let f = Ast.Ident.Tvar "lam_f" and x = Ast.Ident.Tvar "lam_x"
  and i = Ast.Ident.Tvar "lam_i" and a = Ast.Ident.Tvar "lam_a" in
  let fenv =
    Map.Poly.singleton f
      ([ (x, si) ], si, T_int.mk_add (Term.mk_var x si) (T_int.one ()), false,
       Formula.mk_true ())
  in
  let sa = T_array.SArray (si, si) in
  let lambda body = T_array.mk_lambda (i, si) si body in
  let vi = Term.mk_var i si in
  let independent = lambda (T_bool.ifte (Formula.eq vi (T_int.zero ())) (T_int.one ()) (T_int.zero ())) in
  let dependent = lambda (Term.mk_fvar_app f [ si ] si [ vi ]) in
  let shadowing = T_array.mk_lambda (f, si) si (Term.mk_var f si) in
  let alias = Term.mk_var f si in
  let uses = Z3Smt.Z3interface.value_uses_known_functions fenv in
  check "lambda value: body without a defined symbol is independent"
    (not (uses independent));
  check "lambda value: body applying a defined symbol is refused" (uses dependent);
  check "lambda value: binder spelled like a defined symbol is refused" (uses shadowing);
  check "lambda value: alias of a defined symbol is refused" (uses alias);
  check "lambda value: empty context accepts every lambda"
    (not (Z3Smt.Z3interface.value_uses_known_functions (FunEnv.mk_empty ()) dependent));
  (* the certificate: a query over [lam_a] alone, the context total and first-order *)
  let query = Formula.eq (T_array.mk_select si si (Term.mk_var a sa) (T_int.zero ())) (T_int.one ()) in
  let certify value =
    Z3Smt.Z3interface.certify_shared_native_result ~id:None fenv [ query ]
      (`Sat [ ((a, sa), Some value) ])
  in
  check "lambda certificate: independent lambda countermodel accepted"
    (match certify independent with
     | `Sat [ ((a', _), Some v) ] -> Ast.Ident.tvar_equal a a' && Stdlib.( == ) v independent
     | _ -> false);
  check "lambda certificate: lambda applying a defined symbol refused"
    (match certify dependent with `Sat _ -> false | _ -> true);
  check "lambda certificate: shadowing lambda refused"
    (match certify shadowing with `Sat _ -> false | _ -> true)

(* An array [lambda] in the QUERY, rather than in a model value: the query
   counts as applying a defined symbol exactly when some lambda's body
   mentions one (or binds a name spelled like one).  Pinned in both
   directions, at [query_uses_known_functions] and at the certificate:
   - a query whose only lambda is independent does not use [lam_f], and its
     countermodel is returned on the route for queries independent of the
     definitions;
   - a query applying [lam_f] to a cell of [lam_a], with the model's value of
     [lam_a] a lambda, is certified when the unfolded residual is valid (the
     lambda is carried into the residual and then read by [select]) and
     refused when it is false;
   - a lambda whose body applies [lam_f] (unfolding gives up under the
     binder), and one whose binder is spelled [lam_f], are refused.
   The rule that refused every lambda fails exactly the accepting checks. *)
let lambda_query_tests () =
  let si = T_int.SInt in
  let f = Ast.Ident.Tvar "lam_f" and x = Ast.Ident.Tvar "lam_x"
  and i = Ast.Ident.Tvar "lam_i" and a = Ast.Ident.Tvar "lam_a" in
  let fenv =
    Map.Poly.singleton f
      ([ (x, si) ], si, T_int.mk_add (Term.mk_var x si) (T_int.one ()), false,
       Formula.mk_true ())
  in
  let sa = T_array.SArray (si, si) in
  let lambda body = T_array.mk_lambda (i, si) si body in
  let vi = Term.mk_var i si in
  let cell arr = T_array.mk_select si si arr (T_int.zero ()) in
  let indicator = lambda (T_bool.ifte (Formula.eq vi (T_int.zero ())) (T_int.one ()) (T_int.zero ())) in
  let zeros = lambda (T_int.zero ()) in
  let applying = lambda (Term.mk_fvar_app f [ si ] si [ vi ]) in
  let shadowing = T_array.mk_lambda (f, si) si (Term.mk_var f si) in
  let va = Term.mk_var a sa in
  let uses phi = Z3Smt.Z3interface.query_uses_known_functions fenv [ phi ] in
  let independent_query = Formula.eq (cell va) (cell indicator) in
  let applying_query = Formula.eq (cell applying) (T_int.from_int 1) in
  let shadowing_query = Formula.eq (cell shadowing) (T_int.zero ()) in
  let known_query =
    Formula.eq (Term.mk_fvar_app f [ si ] si [ cell va ]) (T_int.from_int 2)
  in
  check "lambda query: independent lambda does not use a defined symbol"
    (not (uses independent_query));
  check "lambda query: lambda applying a defined symbol uses it" (uses applying_query);
  check "lambda query: binder spelled like a defined symbol counts as a use"
    (uses shadowing_query);
  check "lambda query: empty context uses nothing"
    (not (Z3Smt.Z3interface.query_uses_known_functions (FunEnv.mk_empty ())
            [ applying_query ]));
  let certify phi value =
    Z3Smt.Z3interface.certify_shared_native_result ~id:None fenv [ phi ]
      (`Sat [ ((a, sa), Some value) ])
  in
  let accepted = function `Sat _ -> true | _ -> false in
  check "lambda query: independent-lambda query countermodel accepted"
    (accepted (certify independent_query indicator));
  check "lambda query: residual holding a lambda value certified"
    (Z3Smt.Z3interface.known_function_sat_is_certified ~id:None fenv
       [ known_query ] [ ((a, sa), Some indicator) ]);
  check "lambda query: known-function query with lambda value accepted"
    (accepted (certify known_query indicator));
  (* a residual in which the lambda survives simplification: an array
     equality, valid by extensionality; the rule that refused every lambda
     refuses exactly this one among the unfolding-route checks *)
  let c = Ast.Ident.Tvar "lam_c" in
  let stored =
    Formula.mk_and known_query
      (Formula.eq va (T_array.mk_store si si (Term.mk_var c sa) (T_int.zero ()) (T_int.one ())))
  in
  let model_ac = [ ((a, sa), Some indicator); ((c, sa), Some zeros) ] in
  check "lambda query: the stored residual still holds a lambda"
    (match
       Ast.Evaluator.unfold_rec_apps ~fenv
         (Formula.subst
            (Map.Poly.of_alist_exn [ (a, indicator); (c, zeros) ])
            stored)
     with
     | Some r -> Z3Smt.Z3interface.query_contains_array_lambda [ Ast.Evaluator.simplify r ]
     | None -> false);
  check "lambda query: residual with a surviving lambda certified"
    (Z3Smt.Z3interface.known_function_sat_is_certified ~id:None fenv
       [ stored ] model_ac);
  check "lambda query: falsified residual refused"
    (not (accepted (certify known_query zeros)));
  check "lambda query: lambda applying a defined symbol refused"
    (not (accepted (certify applying_query indicator)));
  check "lambda query: shadowing lambda refused"
    (not (accepted (certify shadowing_query indicator)))

let omission_memo_context_test () =
  let si = T_int.SInt in
  let f = Ast.Ident.Tvar "omission_memo_measure_freshness" in
  let n = Ast.Ident.Tvar "omission_memo_measure_n" in
  let m = Ast.Ident.Tvar "omission_memo_measure_m" in
  let vn = Term.mk_var n si in
  let vm = Term.mk_var m si in
  let zero = T_int.zero () in
  let one = T_int.one () in
  let two = T_int.mk_int (Z.of_int 2) in
  let measure = T_int.mk_add vn vm in
  let call args = Term.mk_fvar_app f [ si; si ] si args in
  let body =
    T_bool.ifte (Formula.gt measure zero)
      (T_bool.ifte (Formula.gt vn zero)
         (call [ T_int.mk_sub vn two; T_int.mk_add vm one ])
         (call [ T_int.mk_add vn one; T_int.mk_sub vm two ]))
      zero
  in
  let fenv =
    Map.Poly.singleton f
      ([ (n, si); (m, si) ], si, body, false, Formula.mk_true ())
  in
  let saved = get_declared_measures () in
  Exn.protect
    ~finally:(fun () -> set_declared_measures saved)
    ~f:(fun () ->
      set_declared_measures (Map.Poly.remove (get_declared_measures ()) f);
      check "omission memo: context without its declared measure is refused"
        (not (!(Z3Smt.Z3interface.omission_certified) fenv));
      add_declared_measure f measure;
      check "omission memo: adding a measure invalidates the cached refusal"
        (!(Z3Smt.Z3interface.omission_certified) fenv))

let model_element_sort_tests () =
  let f = Ast.Ident.Tvar "audit_element_sort_function" in
  let fenv =
    Map.Poly.singleton f
      ([], T_bool.SBool, T_bool.make true, false, Formula.mk_true ())
  in
  let query =
    Formula.eq (Term.mk_fvar_app f [] T_bool.SBool []) (T_bool.make true)
  in
  let poly_sort () =
    Sort.SPoly
      ( Set.Poly.of_list
          [ Ast.Ident.Svar "audit_a"; Ast.Ident.Svar "audit_b" ],
        T_int.SInt )
  in
  let unused i =
    let sort = poly_sort () in
    let var = Ast.Ident.Tvar (sprintf "audit_unused_%d" i) in
    let element = Ast.Ident.Tvar (sprintf "audit_poly!val!%d" i) in
    ((var, sort), Some (Term.mk_var element sort))
  in
  check "unused polymorphic model values do not enter the certificate"
    (Z3Smt.Z3interface.known_function_sat_is_certified ~id:None fenv
       [ query ] [ unused 0; unused 1 ]);
  let x = Ast.Ident.Tvar "audit_poly_binder" in
  let poly = poly_sort () in
  let poly_phi =
    Formula.mk_forall [ (x, poly) ]
      (Formula.eq (Term.mk_var x poly) (Term.mk_var x poly))
  in
  check "polymorphic values are not domain-closure carriers"
    (Option.is_none
       (Z3Smt.Z3interface.expand_over_elements
          ~elements:[ (Ast.Ident.Tvar "audit_poly!val!0", poly) ] poly_phi));
  let carrier = T_dt.SUS ("audit_element_carrier", []) in
  let e = Ast.Ident.Tvar "audit_element_carrier!val!0" in
  let vx = Term.mk_var x carrier and ve = Term.mk_var e carrier in
  check "declared-sort values remain domain-closure carriers"
    (match
       Z3Smt.Z3interface.expand_over_elements ~elements:[ (e, carrier) ]
         (Formula.mk_forall [ (x, carrier) ] (Formula.eq vx ve))
     with
    | Some expanded -> Formula.is_true (Ast.Evaluator.simplify expanded)
    | None -> false)

let () =
  omission_memo_context_test ();
  model_element_sort_tests ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--measure-scope-only") then (
    measure_scope_tests ();
    printf "measure_scope: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  measure_scope_tests ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--lambda-value-only") then (
    lambda_value_tests ();
    printf "lambda_value: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--lambda-query-only") then (
    lambda_query_tests ();
    printf "lambda_query: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  lambda_value_tests ();
  lambda_query_tests ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--formal-head-only") then (
    formal_head_tests ();
    printf "formal_head: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  (* positive: a total structural definition *)
  let fenv, phis = load length_def queries in
  check "length: one query per assertion" (List.length phis = List.length queries);
  check "length: context certified total"
    (Z3Smt.Z3interface.has_total_defining_context ~id:None fenv);
  List.iteri phis ~f:(fun i phi ->
      let label = sprintf "length query %d" i in
      match ask fenv phi with
      | `Sat model ->
          check (label ^ ": sat") true;
          (* the model, with the definition unfolded, makes the query true *)
          let sub =
            Map.Poly.of_alist_exn
              (List.filter_map model ~f:(fun ((v, _), t) ->
                   Option.map t ~f:(fun t -> (v, t))))
          in
          check (label ^ ": model evaluates true")
            (match
               Ast.Evaluator.unfold_rec_apps ~fenv (Formula.subst sub phi)
             with
            | Some r -> Formula.is_true (Ast.Evaluator.simplify r)
            | None -> false);
          check (label ^ ": no known-function value returned")
            (not
               (List.exists model ~f:(fun ((v, _), _) -> Map.Poly.mem fenv v)))
      | `Unknown reason -> check (label ^ ": sat, got unknown " ^ reason) false
      | _ -> check (label ^ ": sat") false);
  (* the certificate itself, with crafted models *)
  let fenv, phis = load length_def [ List.hd_exn queries ] in
  let phi = List.hd_exn phis in
  let cert model =
    Z3Smt.Z3interface.known_function_sat_is_certified ~id:None fenv [ phi ]
      model
  in
  (match ask fenv phi with
  | `Sat model ->
      check "certificate: native model accepted" (cert model);
      let l1 =
        List.find_map_exn model ~f:(fun ((v, s), _) ->
            if Set.mem (Formula.tvs_of phi) v then Some (v, s) else None)
      in
      let without_l1 =
        List.filter model ~f:(fun ((v, _), _) ->
            not (Ast.Ident.tvar_equal v (fst l1)))
      in
      check "certificate: unassigned guard variable refused"
        (not (cert without_l1));
      (* l1 := the tail of the model's two-element list keeps the tester
         true and makes the length 1, so the unfolded query is false *)
      let value =
        Option.value_exn
          (List.Assoc.find_exn model ~equal:Poly.equal l1)
      in
      let tail =
        match value with
        | Term.FunApp (_, [ _; tl ], _) -> tl
        | _ -> value
      in
      let wrong =
        List.map model ~f:(fun ((v, s), t) ->
            if Ast.Ident.tvar_equal v (fst l1) then ((v, s), Some tail)
            else ((v, s), t))
      in
      check "certificate: falsifying model refused" (not (cert wrong))
  | _ -> check "certificate: native sat" false);
  (* distinct elements: the model names the two heads by distinct element
     constants of the uninterpreted sort X; the residual, which reduces to
     their disequality, holds only under the premise that distinct names are
     distinct elements.  A model giving both heads one element is refused. *)
  let fenv, phis =
    load length_def
      [
        "(and ((_ is cons) l1) ((_ is cons) l2) (not (= (hd l1) (hd l2))) (= \
         (length l1) 1))";
      ]
  in
  let phi = List.hd_exn phis in
  (match ask fenv phi with
  | `Sat model ->
      check "distinct elements: sat" true;
      check "distinct elements: native model certified"
        (Z3Smt.Z3interface.known_function_sat_is_certified ~id:None fenv
           [ phi ] model);
      let elements =
        List.concat_map model ~f:(fun (_, t) ->
            match t with
            | Some t ->
                Set.to_list (Term.term_sort_env_of t)
                |> List.filter ~f:(fun (Ast.Ident.Tvar n, _) ->
                       String.is_substring n ~substring:"!val!")
            | None -> [])
        |> List.dedup_and_sort ~compare:Stdlib.compare
      in
      check "distinct elements: the model names two elements"
        (List.length elements >= 2);
      (match elements with
      | (e0, s0) :: (e1, _) :: _ ->
          (* the second element renamed to the first: both heads one element *)
          let merge = Map.Poly.singleton e1 (Term.mk_var e0 s0) in
          let merged =
            List.map model ~f:(fun (vs, t) ->
                (vs, Option.map t ~f:(Term.subst merge)))
          in
          check "distinct elements: one shared element refused"
            (not
               (Z3Smt.Z3interface.known_function_sat_is_certified ~id:None
                  fenv [ phi ] merged))
      | _ -> ())
  | _ -> check "distinct elements: sat" false);
  (* an unsatisfiable query stays unsatisfiable *)
  let fenv, phis = load length_def [ "(< (length l1) 0)" ] in
  List.iter phis ~f:(fun phi ->
      check "length < 0 is not sat" (not (is_sat (ask fenv phi))));
  (* negative: no standard interpretation *)
  List.iter
    [
      ( "self-negating",
        "(define-fun-rec length ((x (List X))) Int (- 0 (length x)))\n\
         (define-fun-rec neg ((x (List X))) Bool (not (neg x)))\n",
        "(neg l1)" );
      ( "uncertified (tl of tl without its tester)",
        "(define-fun-rec length ((x (List X))) Int (ite ((_ is nil) x) 0 (+ 1 \
         (length (tl (tl x))))))\n",
        "(and ((_ is cons) l1) (= (length l1) 1))" );
      ( "non-terminating",
        "(define-fun-rec length ((x (List X))) Int (+ 1 (length x)))\n",
        "(= (length l1) 5)" );
    ]
    ~f:(fun (name, defs, q) ->
      let fenv, phis = load defs (q :: queries) in
      check (name ^ ": context not total")
        (not (Z3Smt.Z3interface.has_total_defining_context ~id:None fenv));
      List.iteri phis ~f:(fun i phi ->
          check (sprintf "%s query %d: no sat" name i) (not (is_sat (ask fenv phi)))));
  (* a property proved of the standard interpretation keeps the context
     total; the same property unregistered, or another one, does not *)
  let fenv, _ = load length_def [] in
  let f, (formals, sret, body, is_rec, _) =
    List.find_exn (Map.Poly.to_alist fenv) ~f:(fun (v, _) ->
        String.equal (Ast.Ident.name_of_tvar v) "length")
  in
  let with_prop prop =
    Map.Poly.set fenv ~key:f ~data:(formals, sret, body, is_rec, prop)
  in
  let app =
    Term.mk_fvar_app f (List.map formals ~f:snd) sret
      (List.map formals ~f:(fun (x, s) -> Term.mk_var x s))
  in
  let nonneg = Formula.mk_forall formals (Formula.geq app (T_int.zero ())) in
  let positive = Formula.mk_forall formals (Formula.gt app (T_int.zero ())) in
  check "property: unregistered property refused"
    (not
       (Z3Smt.Z3interface.has_total_defining_context ~id:None (with_prop nonneg)));
  Z3Smt.Z3interface.register_proved_property ~fenv:(with_prop nonneg) f nonneg;
  check "property: registered property accepted"
    (Z3Smt.Z3interface.has_total_defining_context ~id:None (with_prop nonneg));
  let changed_definition =
    Map.Poly.set (with_prop nonneg) ~key:f
      ~data:(formals, sret, T_int.mk_int (Z.of_int (-1)), is_rec, nonneg)
  in
  check "property: proof cannot transfer to a different defining body"
    (not
       (Z3Smt.Z3interface.has_total_defining_context ~id:None
          changed_definition));
  let dependency = Ast.Ident.Tvar "proof_context_dependency" in
  let caller = Ast.Ident.Tvar "proof_context_caller" in
  let dependency_app = Term.mk_fvar_app dependency [] T_int.SInt [] in
  let caller_app = Term.mk_fvar_app caller [] T_int.SInt [] in
  let caller_nonneg = Formula.geq caller_app (T_int.zero ()) in
  let dependency_context =
    Map.Poly.set Map.Poly.empty ~key:dependency
      ~data:([], T_int.SInt, T_int.zero (), false, Formula.mk_true ())
    |> Map.Poly.set ~key:caller
         ~data:([], T_int.SInt, dependency_app, false, caller_nonneg)
  in
  Z3Smt.Z3interface.register_proved_property ~fenv:dependency_context caller
    caller_nonneg;
  check "property: registration retains the complete proof context"
    (Z3Smt.Z3interface.has_total_defining_context ~id:None dependency_context);
  let changed_dependency =
    Map.Poly.set dependency_context ~key:dependency
      ~data:([], T_int.SInt, T_int.mk_int (Z.of_int (-1)), false, Formula.mk_true ())
  in
  check "property: proof cannot transfer after another defining body changes"
    (not
       (Z3Smt.Z3interface.has_total_defining_context ~id:None
          changed_dependency));
  check "property: another property still refused"
    (not
       (Z3Smt.Z3interface.has_total_defining_context ~id:None
          (with_prop positive)));
  (* the shape test that gives a quantifier-free validation question applying
     a recursive function the quantified budget *)
  let top = Formula.leq (T_int.zero ()) (T_int.mk_neg app) in
  check "shape: a top-level recursive application is counted"
    (Z3Smt.Z3interface.applies_recursive_function fenv top);
  check "shape: ... and not as under a binder"
    (not (Z3Smt.Z3interface.recursive_function_under_binder fenv top));
  check "shape: no application, not counted"
    (not
       (Z3Smt.Z3interface.applies_recursive_function fenv
          (Formula.leq (T_int.zero ()) (T_int.from_int 1))));
  (* A definition-site free variable is not bound by the caller's quantifier. *)
  let capture_x = Ast.Ident.Tvar "audit_capture_global_x" in
  let capture_f = Ast.Ident.Tvar "audit_capture_function" in
  let capture_env =
    Map.Poly.singleton capture_f
      ([], T_int.SInt, Term.mk_var capture_x T_int.SInt, false,
       Formula.mk_true ())
  in
  let capture_query =
    Formula.mk_forall [ (capture_x, T_int.SInt) ]
      (Formula.eq (Term.mk_fvar_app capture_f [] T_int.SInt [])
         (Term.mk_var capture_x T_int.SInt))
  in
  let capture_total =
    Z3Smt.Z3interface.has_total_defining_context ~id:None capture_env
  in
  let capture_cert =
    Z3Smt.Z3interface.known_function_sat_is_certified ~id:None capture_env
      [ capture_query ] []
  in
  printf "capture diagnostic: total=%b certificate=%b\n%!" capture_total capture_cert;
  check "definition-site free variable context is total" capture_total;
  check "caller binder cannot capture definition-site free variable"
    (not capture_cert);
  let closed = Z3Smt.Z3interface.known_function_body_is_closed in
  let x = capture_x and y = Ast.Ident.Tvar "audit_local_y" in
  let vx = Term.mk_var x T_int.SInt and vy = Term.mk_var y T_int.SInt in
  let bg = Ast.Ident.Tvar "audit_background_constant" in
  let background = Term.mk_fvar_app bg [] T_int.SInt [] in
  check "body closure: background function head is not a raw variable"
    (closed [] background);
  check "body closure: free raw variable is rejected" (not (closed [] vx));
  check "body closure: a formal binds its raw variable"
    (closed [ (x, T_int.SInt) ] vx);
  check "body closure: a term let binds only its body"
    (closed [] (Term.mk_let_term y T_int.SInt (T_int.zero ()) vy));
  check "body closure: term let definition remains in outer scope"
    (not (closed [] (Term.mk_let_term y T_int.SInt vy (T_int.zero ()))));
  check "body closure: embedded quantified variable is local"
    (closed []
       (T_bool.of_formula
          (Formula.mk_forall
             [ (x, T_int.SInt) ]
             (Formula.eq vx (T_int.zero ())))));
  check "body closure: an unrelated quantifier does not bind a free variable"
    (not
       (closed []
          (T_bool.of_formula
             (Formula.mk_forall [ (y, T_int.SInt) ] (Formula.eq vx vy)))));
  check "body closure: array lambda variable is local"
    (closed [] (T_array.mk_lambda (y, T_int.SInt) T_int.SInt vy));
  check "body closure: array lambda leaves other variables free"
    (not (closed [] (T_array.mk_lambda (y, T_int.SInt) T_int.SInt vx)));
  let background_env =
    Map.Poly.singleton capture_f
      ( [],
        T_int.SInt,
        T_bool.mk_if_then_else (T_bool.make true) (T_int.from_int 1) background,
        false,
        Formula.mk_true () )
  in
  check "certificate keeps an independent background function constant"
    (Z3Smt.Z3interface.known_function_sat_is_certified ~id:None background_env
       [
         Formula.eq
           (Term.mk_fvar_app capture_f [] T_int.SInt [])
           (T_int.from_int 1);
       ]
       []);
  (* A free nullary predicate has the same Boolean binding identity as a
     raw term variable. In f() = p(), p is definition-site global. The caller
     forall p:Bool. f() = p has no model: its p=false/true instances force
     one fixed Boolean f() to equal both values. Unfolding without a closure
     guard instead produces forall p. p=p and falsely certifies it. *)
  let bool_p = Ast.Ident.Tvar "audit_capture_boolean_predicate" in
  let pvar = Ast.Ident.tvar_to_pvar bool_p in
  let p0 = Formula.mk_atom (Atom.mk_pvar_app pvar [] []) in
  let pterm = T_bool.of_formula p0 in
  let bool_env =
    Map.Poly.singleton capture_f
      ([], T_bool.SBool, pterm, false, Formula.mk_true ())
  in
  let bool_query =
    Formula.mk_forall
      [ (bool_p, T_bool.SBool) ]
      (Formula.eq
         (Term.mk_fvar_app capture_f [] T_bool.SBool [])
         (Term.mk_var bool_p T_bool.SBool))
  in
  check
    "Boolean predicate capture: fixed value cannot equal both Boolean values"
    (match
       Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~fresh_solver:true
         ~id:None (FunEnv.mk_empty ())
         [
           Formula.mk_forall
             [ (bool_p, T_bool.SBool) ]
             (Formula.eq
                (Term.mk_var capture_f T_bool.SBool)
                (Term.mk_var bool_p T_bool.SBool));
         ]
     with
    | `Unsat -> true
    | _ -> false);
  check "Boolean predicate capture: acyclic context is total"
    (Z3Smt.Z3interface.has_total_defining_context ~id:None bool_env);
  check
    "Boolean predicate capture: acyclic function is not recursive-under-binder"
    (not
       (Z3Smt.Z3interface.recursive_function_under_binder bool_env bool_query));
  check "Boolean predicate capture: free definition-site alias is not closed"
    (not (closed [] pterm));
  check "Boolean predicate capture: caller binder cannot capture it"
    (not
       (Z3Smt.Z3interface.known_function_sat_is_certified ~id:None bool_env
          [ bool_query ] []));
  check "body closure: Boolean formal binds a nullary predicate alias"
    (closed [ (bool_p, T_bool.SBool) ] pterm);
  check "body closure: Int formal does not bind a Boolean alias"
    (not (closed [ (bool_p, T_int.SInt) ] pterm));
  let unary_p =
    Formula.mk_atom (Atom.mk_pvar_app pvar [ T_int.SInt ] [ T_int.zero () ])
  in
  check "body closure: Boolean formal does not bind a unary predicate"
    (not (closed [ (bool_p, T_bool.SBool) ] (T_bool.of_formula unary_p)));
  check "body closure: Boolean quantifier binds a nullary predicate alias"
    (closed []
       (T_bool.of_formula (Formula.mk_forall [ (bool_p, T_bool.SBool) ] p0)));
  check "body closure: Boolean let binds only its body alias"
    (closed []
       (T_bool.of_formula
          (Formula.mk_let_formula bool_p T_bool.SBool (T_bool.make true) p0)));
  check "body closure: Boolean let definition remains outside alias scope"
    (not
       (closed []
          (T_bool.of_formula
             (Formula.mk_let_formula bool_p T_bool.SBool pterm
                (Formula.mk_true ())))));
  let local =
    { Formula.kind = Predicate.MuOrNu; name = pvar; args = []; body = p0 }
  in
  check
    "body closure: local recursive predicate binds its own body and group body"
    (closed [] (T_bool.of_formula (Formula.mk_letrec [ local ] p0)));
  check "body closure: local fixpoint binds its own body"
    (closed []
       (T_bool.of_formula
          (Formula.mk_atom (Atom.mk_app (Predicate.Fixpoint local) []))));
  (* The open-residual certificate ([definitions.open_residual_rlimit]).
     A residual that reads a term the theory leaves open ([hd nil], here from
     [hd (tl l1)] at a one-element [l1]) is not valid; with the switch on it
     is accepted exactly when it is quantifier-free, has no free symbol but
     the model's element constants and is satisfiable with those constants
     distinct.  Each guard of that test is shown load-bearing by a mutant
     that removes it and accepts. *)
  let open_query =
    "(and ((_ is cons) l1) ((_ is nil) (tl l1)) (= (length l1) 1) (not (= \
     (hd l1) (hd (tl l1)))) ((_ is cons) l2) (not (= (hd (tl l1)) (hd \
     l2))))"
  in
  let fenv, phis = load length_def [ open_query ] in
  let phi = List.hd_exn phis in
  let on = Some 1_000_000 in
  let set_open n = Z3Smt.Z3interface.set_known_function_open_residual_rlimit n in
  let cert model =
    Z3Smt.Z3interface.known_function_sat_is_certified ~id:None fenv [ phi ]
      model
  in
  let helper = Z3Smt.Z3interface.open_residual_is_satisfiable ~id:None in
  set_open None;
  check "open residual, off: check_sat withholds"
    (not (is_sat (ask fenv phi)));
  set_open on;
  (* a caller reading only validity gets the switch-off answer, and the
     question is not asked for it *)
  let asked () = Atomic.get Z3Smt.Z3interface.open_residual_asked in
  let before = asked () in
  check "open residual, is_valid: not valid"
    (not
       (Z3Smt.Z3interface.is_valid ~timeout:(Some 10000) ~id:None fenv
          (Formula.negate phi)));
  check "open residual, is_valid: question not asked" (asked () = before);
  (match ask fenv phi with
  | `Sat model ->
      check "open residual, on: check_sat answers sat" true;
      check "open residual, on: the question was asked" (asked () > before);
      check "open residual, on: certified" (cert model);
      set_open None;
      check "open residual, off: the same model refused" (not (cert model));
      set_open on;
      (* the reader renames the bound variables: [l1] is the one [length] is
         applied to, [l2] the other variable of the query *)
      let printed = Formula.str_of phi in
      let query_vars =
        List.filter model ~f:(fun ((v, _), _) -> Set.mem (Formula.tvs_of phi) v)
      in
      let is_l1 ((v, _), _) =
        let pat = "length " ^ Ast.Ident.name_of_tvar v in
        List.exists (String.substr_index_all printed ~may_overlap:false ~pattern:pat)
          ~f:(fun i ->
            let j = i + String.length pat in
            j >= String.length printed || not (Char.is_digit printed.[j]))
      in
      let (l1, l1_value) = List.find_exn query_vars ~f:is_l1 in
      let (l2, l2_value) =
        List.find_exn query_vars ~f:(fun e -> not (is_l1 e))
      in
      let replace (v, _) value =
        List.map model ~f:(fun ((w, t), old) ->
            if Ast.Ident.tvar_equal w v then ((w, t), value) else ((w, t), old))
      in
      check "open residual: unassigned query variable refused"
        (not
           (cert
              (List.filter model ~f:(fun ((v, _), _) ->
                   not (Ast.Ident.tvar_equal v (fst l2))))));
      (* l1 a two-element list: length 2, false whatever the open terms *)
      let longer =
        Option.map l1_value ~f:(function
          | Term.FunApp (c, [ h; _ ], _) as t -> Term.mk_fsym_app c [ h; t ]
          | t -> t)
      in
      check "open residual: falsifying model refused"
        (not (cert (replace l1 longer)));
      let element = function
        | Some (Term.FunApp (_, [ h; _ ], _)) ->
            Set.to_list (Term.term_sort_env_of h)
            |> List.find ~f:(fun (Ast.Ident.Tvar n, _) ->
                   String.is_substring n ~substring:"!val!")
        | _ -> None
      in
      (match (element l1_value, element l2_value, snd l1) with
      | Some e1, Some e2, T_dt.SDT dt
        when not (Ast.Ident.tvar_equal (fst e1) (fst e2)) ->
          let v (x, s) = Term.mk_var x s in
          let elements = [ e1; e2 ] in
          let distinct = [ Formula.neq (v e1) (v e2) ] in
          let hd_nil =
            T_dt.mk_sel_by_cons dt "cons" 0 (T_dt.mk_cons dt "nil" [])
          in
          let open_term = Formula.neq (v e1) hd_nil in
          check "open residual helper: hd nil residual accepted"
            (helper ~elements ~distinct_elements:distinct open_term);
          (* unsatisfiable only under the distinctness premise *)
          let same = Formula.mk_and open_term (Formula.eq (v e1) (v e2)) in
          check "open residual helper: unsatisfiable residual refused"
            (not (helper ~elements ~distinct_elements:distinct same));
          check "open residual mutant: distinctness dropped accepts"
            (helper ~elements ~distinct_elements:[] same);
          check "open residual helper: false residual refused"
            (not
               (helper ~elements ~distinct_elements:distinct
                  (Formula.mk_and open_term (Formula.mk_false ()))));
          (* a free query variable *)
          let free_l2 =
            Formula.mk_and open_term
              (Formula.neq (v e1) (T_dt.mk_sel_by_cons dt "cons" 0 (v l2)))
          in
          check "open residual helper: free query variable refused"
            (not (helper ~elements ~distinct_elements:distinct free_l2));
          check "open residual mutant: free-symbol test dropped accepts"
            (helper ~elements:(l2 :: elements) ~distinct_elements:distinct
               free_l2);
          (* a quantified residual, satisfiable *)
          check "open residual helper: quantified residual refused"
            (not
               (helper ~elements ~distinct_elements:distinct
                  (Formula.mk_exists [ l2 ] free_l2)));
          set_open None;
          check "open residual helper: off refuses"
            (not (helper ~elements ~distinct_elements:distinct open_term));
          set_open on
      | _ -> check "open residual: two cons cells naming two elements" false)
  | `Unknown reason ->
      check ("open residual, on: sat, got unknown " ^ reason) false
  | _ -> check "open residual, on: sat" false);
  set_open None;
  let residual_policy enabled =
    Z3Smt.Z3interface.
      {
        contexts =
          (if enabled then Residual_full_major_every 3 else Residual_fresh);
        open_residual_rlimit = (if enabled then Some 11 else None);
        domain_closure_rlimit = (if enabled then Some 13 else None);
        domain_closure_split_datatypes = enabled;
        unfold_over_elements = enabled;
      }
  in
  let is_enabled () =
    match Z3Smt.Z3interface.current_known_function_residual_policy () with
    | {
     contexts = Residual_full_major_every 3;
     open_residual_rlimit = Some 11;
     domain_closure_rlimit = Some 13;
     domain_closure_split_datatypes = true;
     unfold_over_elements = true;
    } -> true
    | _ -> false
  in
  let is_disabled () =
    match Z3Smt.Z3interface.current_known_function_residual_policy () with
    | {
     contexts = Residual_fresh;
     open_residual_rlimit = None;
     domain_closure_rlimit = None;
     domain_closure_split_datatypes = false;
     unfold_over_elements = false;
    } -> true
    | _ -> false
  in
  Z3Smt.Z3interface.set_known_function_residual_contexts
    (Residual_full_major_every 3);
  set_open (Some 11);
  Z3Smt.Z3interface.set_known_function_domain_closure_rlimit (Some 13);
  Z3Smt.Z3interface.set_domain_closure_split_datatypes true;
  Z3Smt.Z3interface.set_kfn_unfold_over_elements true;
  Z3Smt.Z3interface.with_known_function_residual_policy
    (residual_policy false) (fun () ->
      check "an explicit residual policy overrides legacy globals"
        (is_disabled ());
      Z3Smt.Z3interface.with_known_function_residual_policy
        (residual_policy true) (fun () ->
          check "a nested residual policy is active" (is_enabled ()));
      check "the enclosing residual policy is restored" (is_disabled ()));
  printf "known_fn_sat_cert: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
