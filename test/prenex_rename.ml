(* Does [Formula.move_quantifiers_to_front] keep a formula's meaning when two
   binders share a name or a binder's name occurs free elsewhere?

   Prenexing pulls each binder over the connectives above it.  Without
   renaming, [(exists y. y = x + 1) /\ (exists y. y = x - 1)] (valid) became
   [exists y. y = x + 1 /\ y = x - 1] (false), and [y > 0 /\ exists y. y < 0]
   captured the free [y].  Per case, Z3 is asked whether the universal closure
   of [phi <=> move_quantifiers_to_front phi] is valid; the result must also
   be in prenex form (no binder under a connective).  Hand cases first, then
   random formulas over two binder names and two free names.  The mutant -- the
   prefix computed without renaming apart, which is what the function did --
   must be reported on the hand cases, so that the check is shown able to
   fail. *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  print_endline ("ok    " ^ what)

let int = T_int.SInt
let tv s = Ident.Tvar s
let v s = Term.mk_var (tv s) int
let n k = T_int.mk_int (Z.of_int k)

let valid phi =
  let closed = Formula.forall (Set.to_list (Formula.term_sort_env_of phi)) phi in
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None
      (LogicOld.get_fenv ()) closed
  with
  | `Valid -> Some true
  | `Invalid _ -> Some false
  | _ -> None

let rec prenex = function
  | Formula.Bind (_, _, body, _) -> prenex body
  | phi -> Formula.is_quantifier_free phi

(* the prefix computed without renaming apart *)
let mutant phi =
  let body, boundss = Formula.move_to_front phi in
  List.fold_right boundss ~init:body ~f:(fun (b, bounds) ->
      Formula.mk_bind_if_bounded b bounds)

let check ?(expect_mutant_wrong = false) name phi =
  let phi' = Formula.move_quantifiers_to_front phi in
  (match valid (Formula.mk_iff phi phi') with
  | Some true when prenex phi' -> pass (name ^ ": equivalent, prenex")
  | Some true -> fail (name ^ ": equivalent but not prenex")
  | Some false -> fail (name ^ ": NOT equivalent: " ^ Formula.str_of phi')
  | None -> fail (name ^ ": Z3 did not decide"));
  if expect_mutant_wrong then
    match valid (Formula.mk_iff phi (mutant phi)) with
    | Some false -> pass (name ^ ": the unrenamed prefix is reported")
    | _ -> fail (name ^ ": the unrenamed prefix was NOT reported")

let namespace_tests () =
  let p = Ident.Pvar "alpha_rank_p" and x = tv "alpha_rank_p" in
  let unary name = Formula.mk_atom (Atom.mk_pvar_app name [int] [n 0]) in
  let p0 = unary p in
  let force binder sort body = Formula.mk_bind binder [x, sort] body in
  let unsat = Formula.mk_and p0 (force Formula.Forall int (Formula.mk_neg p0)) in
  check "Int binder alpha preserves independent unary predicate" unsat;
  let uniform name transform phi =
    match valid (Formula.mk_iff phi (transform phi)) with
    | Some true -> pass name
    | Some false -> fail (name ^ ": NOT equivalent")
    | None -> fail (name ^ ": solver undecided") in
  let next () =
    let i = ref 0 in
    fun () -> incr i; tv ("__namespace_norm_" ^ Int.to_string !i) in
  uniform "fast alpha keeps unary identity" (fun phi -> Formula.aconv_tvar phi) unsat;
  uniform "normal alpha keeps unary identity"
    (Formula.aconv_tvar_norm (next ())) unsat;
  let b = Formula.mk_atom (Atom.mk_pvar_app p [] []) in
  let mixed = force Formula.Forall T_bool.SBool (Formula.mk_or p0 b) in
  uniform "Bool binder alpha changes nullary alias but preserves unary rank"
    (fun phi -> Formula.aconv_tvar phi) mixed;
  uniform "normalized Bool binder separates nullary and unary rank"
    (Formula.aconv_tvar_norm (next ())) mixed;
  let q = Ident.Pvar "alpha_rank_mutant" in
  let wrong = Formula.mk_and p0
      (Formula.mk_bind Formula.Forall [tv "alpha_rank_mutant", int]
         (Formula.mk_neg (unary q))) in
  (match valid (Formula.mk_iff unsat wrong) with
   | Some false -> pass "untyped predicate-head renaming mutant is rejected"
   | _ -> fail "untyped predicate-head mutant not rejected");
  let def : Formula.t Formula.def = { kind = Predicate.MuOrNu; name = Ident.Pvar "alpha_local";
    args = [x, int]; body = p0 } in
  let local = Formula.mk_letrec [def] (Formula.mk_true ()) in
  let free_unary name transform =
    let result = transform local in
    if Set.mem (Formula.pvs_of result) p then pass name else fail name in
  free_unary "local formal alpha preserves free unary predicate" (fun phi -> Formula.aconv_tvar phi);
  free_unary "local formal normalized alpha preserves free unary predicate"
    (Formula.aconv_tvar_norm (next ()))


(* Additional uncompiled structural controls for test/prenex_rename.ml.
   Invoke [three_namespace_tests ()] in the main runner. Arrow tests inspect
   the exact renamed head/signature; they do not ask a higher-order solver. *)
let three_namespace_tests () =
  let p = tv "alpha_three_p" and q = tv "alpha_three_q" in
  let pi = Ident.tvar_to_pvar p in
  let sb = T_bool.SBool and si = T_int.SInt in
  let arrow = Sort.mk_fun [si; sb] in
  let alias x = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar x) [] []) in
  let pred x sorts args = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar x) sorts args) in
  let raw = Map.Poly.singleton p q in
  let bools = raw in
  let calls = Map.Poly.singleton (p, arrow) q in
  let rename raw bools calls phi = T_bool.let_formula
    (Formula.alpha_rename_term_vars raw bools calls (Term.mk_fsym_app (T_bool.Formula phi) [])) in
  let equal label a b =
    if Poly.equal a b then pass label else fail (label ^ ": structural mismatch") in
  let forced sort body = Formula.mk_bind Formula.Forall [p, sort] body in
  let bool_under_int = forced sb (forced si (alias p)) in
  let check_nested label transform =
    match transform bool_under_int with
    | Formula.Bind (_, [(outer,_)], Formula.Bind (_,[(inner,_)],body,_),_) ->
        if Ident.tvar_equal outer inner then fail (label ^ ": binders share name")
        else equal label body (alias outer)
    | _ -> fail (label ^ ": unexpected binder structure") in
  check_nested "Bool alias survives nested Int shadow (fast)" (fun x -> Formula.aconv_tvar x);
  check_nested "Bool alias survives nested Int shadow (slow)"
    (fun phi ->
      match Formula.aconv_tvar
        (Formula.mk_let_formula (tv "__alpha_slow_trigger") int (n 0) phi) with
      | Formula.LetFormula (_, _, _, body, _) -> body
      | _ -> failwith "alpha slow-path trigger changed shape");
  let next () =
    let i = ref 0 in fun () -> incr i; tv ("__alpha_three_" ^ Int.to_string !i) in
  check_nested "Bool alias survives nested Int shadow (normalized)"
    (Formula.aconv_tvar_norm (next ()));
  let app = pred p [si] [n 0] in
  equal "Int shadow leaves outer Arrow predicate mapping alive"
    (rename raw Map.Poly.empty calls (forced si app))
    (forced si (pred q [si] [n 0]));
  equal "Bool shadow leaves outer Arrow predicate mapping alive"
    (rename raw bools calls (forced sb app))
    (forced sb (pred q [si] [n 0]));
  let other_arrow = Sort.mk_fun [sb; sb] in
  equal "different Arrow signature does not shadow mapped predicate"
    (rename raw bools calls (forced other_arrow app))
    (forced other_arrow (pred q [si] [n 0]));
  equal "same Arrow signature shadows mapped predicate"
    (rename raw bools calls (forced arrow app)) (forced arrow app);
  let background = Term.mk_fvar_app p [si] si [n 0] in
  equal "scalar mapping preserves independent background FVar head"
    (Formula.alpha_rename_term_vars raw bools Map.Poly.empty background) background;
  let int_arrow = Sort.mk_fun [si;si] in
  equal "Arrow mapping renames exactly matching FVar head"
    (Formula.alpha_rename_term_vars Map.Poly.empty Map.Poly.empty
       (Map.Poly.singleton (p,int_arrow) q) background)
    (Term.mk_fvar_app q [si] si [n 0]);
  equal "Arrow result mismatch preserves background FVar head"
    (Formula.alpha_rename_term_vars raw bools calls background) background;
  let local : Formula.t Formula.def =
    {kind=Predicate.MuOrNu; name=pi; args=[tv "alpha_arg",si]; body=app} in
  let local_phi = Formula.mk_letrec [local] app in
  equal "local predicate masks only its matching callable signature"
    (rename Map.Poly.empty Map.Poly.empty calls local_phi) local_phi;
  let zero : Formula.t Formula.def =
    {kind=Predicate.MuOrNu;name=pi;args=[];body=alias p} in
  let local_zero = Formula.mk_letrec [zero] (alias p) in
  equal "local nullary predicate masks Boolean alias mapping"
    (rename Map.Poly.empty bools Map.Poly.empty local_zero) local_zero;
  let lambda = T_array.mk_lambda (p,si) sb (T_bool.of_formula (alias p)) in
  equal "Int array lambda does not shadow outer Boolean alias"
    (Formula.alpha_rename_term_vars raw bools Map.Poly.empty lambda)
    (T_array.mk_lambda (p,si) sb (T_bool.of_formula (alias q)));
  let sequential = Term.mk_let_term p sb (Term.mk_var p sb) (T_bool.of_formula (alias p)) in
  equal "term let definition uses outer scope and body shadows Boolean alias"
    (Formula.alpha_rename_term_vars raw bools Map.Poly.empty sequential)
    (Term.mk_let_term p sb (Term.mk_var q sb) (T_bool.of_formula (alias p)))
;
  let bool_eq = Formula.mk_bind Formula.Forall [p,sb]
    (Formula.eq (Term.mk_var p sb) (T_bool.mk_true ())) in
  (match Formula.aconv_tvar bool_eq with
   | Formula.Bind (_,[(fresh,_)],
       Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq,
         [Term.Var (v,_,_); rhs],_),_),_) ->
       if Ident.tvar_equal fresh v && T_bool.is_true rhs
       then pass "alpha exact carrier retains Eq(raw_bool,true) shape"
       else fail "alpha carrier changed equality operands"
   | _ -> fail "alpha carrier changed equality shape");
  if Set.mem (Formula.names_spelled_in
       (Formula.eq background (n 0))) p
  then pass "alpha freshness reserves background FVar head spelling"
  else fail "alpha freshness omitted background FVar head"

(* Append in namespace regression helper. No solver query; standalone test
   process reads the next global counter without modifying it. *)
let registered_head_freshness_test () =
  let prefix = "__alpha_registered_head_" in
  let next_id = Atomic.get Ident.tvar_count in
  let h = tv (prefix ^ Int.to_string next_id) in
  let arg = tv "__alpha_registered_arg" in
  let bound = tv "__alpha_registered_bound" in
  let si = T_int.SInt in
  let arrow = Sort.mk_fun [si;si] in
  let head_app = Term.mk_fvar_app h [si] si [n 0] in
  let body = Formula.eq head_app (n 0) in
  let phi = Formula.mk_bind Formula.Forall [bound,arrow] body in
  let saved_fenv = get_fenv () in
  let was_defined = is_defined_fvar h in
  Exn.protect
    ~finally:(fun () ->
      set_fenv saved_fenv;
      if not was_defined then remove_defined_fvar h)
    ~f:(fun () ->
      update_fenv (Map.Poly.singleton h
        ([arg,si],si,n 0,true,Formula.mk_true ()));
      (* Distinguishes the new syntactic collector from old free variables. *)
      if Set.mem (Formula.fvs_of phi) h then
        fail "registered head unexpectedly retained by old free-variable collector"
      else pass "registered-head control exercises omitted FVar namespace";
      if Set.mem (Formula.names_spelled_in phi) h then
        pass "freshness reserves registered FVar head spelling"
      else fail "freshness omitted registered FVar head";
      match Formula.aconv_tvar ~prefix:(Some prefix) phi with
      | Formula.Bind (_,[(fresh,_)],renamed_body,_) ->
          if not (Ident.tvar_equal fresh h) && Poly.equal renamed_body body
          then pass "fresh binder skips registered FVar collision and retains head"
          else fail "fresh binder captured or changed registered FVar head"
      | _ -> fail "registered head collision changed binder shape")

let defined_fvar_lifetime_test () =
  let name = tv "__defined_fvar_lifetime" in
  let arg = tv "__defined_fvar_arg" in
  let si = T_int.SInt in
  let entry body = ([ arg, si ], si, body, true, Formula.mk_true ()) in
  let saved_fenv = get_fenv () in
  Exn.protect
    ~finally:(fun () -> set_fenv saved_fenv)
    ~f:(fun () ->
      set_fenv (Map.Poly.singleton name (entry (n 0)));
      if is_defined_fvar name then pass "defined head is indexed"
      else fail "defined head missing from index";
      init_fenv ();
      if is_defined_fvar name then fail "old input's defined head remained indexed"
      else pass "input replacement removes stale defined head";
      let extra = tv "__defined_fvar_rejected_extra" in
      let conflicting_batch =
        Map.Poly.of_alist_exn
          [ name, entry (n 1); extra, entry (n 0) ]
      in
      let raised =
        try
          update_fenv (Map.Poly.singleton name (entry (n 0)));
          update_fenv conflicting_batch;
          false
        with Failure message when String.equal message "force_merge" -> true
      in
      if not raised then fail "conflicting definition was accepted"
      else if is_defined_fvar extra then
        fail "rejected batch leaked a definition-name entry"
      else if is_defined_fvar name then
        pass "rejected merge publishes no definition-name prefix"
      else fail "accepted definition missing after rejected merge")

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--namespace-only") then (
    namespace_tests ();
    three_namespace_tests ();
    registered_head_freshness_test ();
    defined_fvar_lifetime_test ();
    printf "namespace: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  let x = v "x" and y = v "y" in
  let ex b phi = Formula.exists [ (tv b, int) ] phi in
  let fa b phi = Formula.forall [ (tv b, int) ] phi in
  check ~expect_mutant_wrong:true "two existentials named alike"
    (Formula.mk_and
       (ex "y" (Formula.eq y (T_int.mk_add x (n 1))))
       (ex "y" (Formula.eq y (T_int.mk_sub x (n 1)))));
  check ~expect_mutant_wrong:true "a binder capturing a free name"
    (Formula.mk_and (Formula.gt y (n 0)) (ex "y" (Formula.lt y (n 0))));
  check ~expect_mutant_wrong:true "a universal and an existential named alike"
    (Formula.mk_or
       (fa "y" (Formula.geq y x))
       (ex "y"
          (Formula.mk_and (Formula.eq y (T_int.mk_add x (n 1))) (Formula.gt y (n 3)))));
  check "an existential under a universal of another name"
    (fa "z"
       (Formula.mk_or (Formula.lt (v "z") x)
          (ex "y" (Formula.eq y (T_int.mk_add (v "z") (n 1))))));
  (* random formulas: atoms over {x, w} free and {y, z} bound *)
  let rng = Random.State.make [| 20261021 |] in
  let names = [| "x"; "w"; "y"; "z" |] in
  let atom () =
    let a = v names.(Random.State.int rng 4)
    and b = v names.(Random.State.int rng 4)
    and c = n (Random.State.int rng 3 - 1) in
    match Random.State.int rng 3 with
    | 0 -> Formula.eq a (T_int.mk_add b c)
    | 1 -> Formula.lt a (T_int.mk_add b c)
    | _ -> Formula.neq a b
  in
  let rec gen d =
    if d = 0 then atom ()
    else
      match Random.State.int rng 4 with
      | 0 -> Formula.mk_and (gen (d - 1)) (gen (d - 1))
      | 1 -> Formula.mk_or (gen (d - 1)) (gen (d - 1))
      | 2 -> ex names.(2 + Random.State.int rng 2) (gen (d - 1))
      | _ -> fa names.(2 + Random.State.int rng 2) (gen (d - 1))
  in
  for i = 1 to 60 do
    check (sprintf "random %d" i) (gen 4)
  done;
  printf "prenex_rename: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
