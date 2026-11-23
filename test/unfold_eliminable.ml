(* Does [Evaluator.unfold_eliminable_apps] (behind the validator's
 * [unfold_eliminable_apps]) keep its contract?  What is held:
 *   - on the shapes it is for, over [append] on lists of an uninterpreted
 *     element sort, each rewrite removes every application: a selector over
 *     an application ([xhd (append x xnil)]), a tester ([is xcons (append x x)]),
 *     an equation with a constructor ([append x x = xnil]) and an application
 *     whose guard its arguments decide ([append xnil x]);
 *   - where one step leaves a recursive call ([xtl (append x y) = z]) or the
 *     function's body has a free variable beside its parameters, the formula
 *     is returned physically unchanged, as is one applying no defined function;
 *   - the counterexample question of a slow validation clause recorded on
 *     [list_x_append_base_5] (a candidate of [xhd]/[is xcons] atoms over
 *     [append]) becomes a question applying no defined function;
 *   - on random formulas over those atoms, the rewrite never increases the
 *     number of distinct applications, and Z3 never finds the rewrite
 *     inequivalent to its input (asked with the definition declared); a
 *     mutant that drops the guard of the unfolding ([is xcons (append x y)]
 *     read as [is xcons x]) is caught by the same question.
 *
 * Build and run from the repository root with
 *   dune build test/unfold_eliminable.exe && ./_build/default/test/unfold_eliminable.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let fixture =
  {|(set-logic HORN)
(declare-sort X 0)
(declare-datatypes ((XL 0)) (((xnil) (xcons (xhd X) (xtl XL)))))
(define-fun-rec append ((a XL) (b XL)) XL (ite ((_ is xnil) a) b (xcons (xhd a) (append (xtl a) b))))
(define-fun-rec xlen ((l XL)) Int (ite ((_ is xnil) l) 0 (+ 1 (xlen (xtl l)))))
(declare-fun inv (XL) Bool)
(assert (forall ((x XL)) (=> (= x xnil) (inv x))))
(check-sat)
|}

let parse_fixture () =
  let file = Filename_unix.temp_file "unfold_eliminable" ".smt2" in
  Out_channel.write_all file ~data:fixture;
  Exn.protect
    ~f:(fun () ->
      ignore
        (PCSP.Parser.from_smt2_file
           ~print:(fun _ -> ())
           ~inline:true ~skolem_pred:true file
          : PCSP.Problem.t))
    ~finally:(fun () -> Sys_unix.remove file)

let tvar s = Ident.Tvar s

let fenv_of names =
  Map.Poly.filter_keys (get_fenv ()) ~f:(fun x ->
      List.mem names (Ident.name_of_tvar x) ~equal:String.equal)

let app name args =
  let params, sret, _, _, _ = Map.Poly.find_exn (get_fenv ()) (tvar name) in
  Term.mk_fsym_app (FVar (tvar name, List.map params ~f:snd, sret)) args

let defined_apps fenv phi =
  Set.count (Formula.fvar_apps_of phi) ~f:(function
    | Term.FunApp (FVar (f, _, _), _, _) -> Map.Poly.mem fenv f
    | _ -> false)

let z3_equiv fenv phi psi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None fenv
      (Formula.mk_iff phi psi)
  with
  | `Valid -> `Equiv
  | `Invalid _ -> `Inequiv
  | _ -> `Undecided

let full_tests () =
  parse_fixture ();
  let fenv = fenv_of [ "append"; "xlen" ] in
  let fa = fenv_of [ "append" ] in
  let dt =
    let params, _, _, _, _ = Map.Poly.find_exn (get_fenv ()) (tvar "append") in
    match params with (_, T_dt.SDT dt) :: _ -> dt | _ -> failwith "no XL"
  in
  let xl = T_dt.SDT dt in
  let xsort = List.hd_exn (Datatype.sorts_of_cons_name dt "xcons") in
  let v n = Term.mk_var (tvar n) xl in
  let x = v "x" and y = v "y" and z = v "z" in
  let nil = T_dt.mk_cons dt "xnil" [] in
  let hd t = T_dt.mk_sel dt "xhd" t in
  let tl t = T_dt.mk_sel dt "xtl" t in
  let is_cons t = Formula.mk_atom (T_dt.mk_is_cons dt "xcons" t) in
  let ap a b = app "append" [ a; b ] in
  let unfold phi = Evaluator.unfold_eliminable_apps ~fenv phi in
  let removed name phi =
    let phi' = unfold phi in
    check
      (sprintf "%s: %s -> %s, no application left, Z3 equivalent" name
         (Formula.str_of phi) (Formula.str_of phi'))
      (defined_apps fenv phi' = 0
      && Poly.(z3_equiv fa phi phi' <> `Inequiv))
  in
  removed "selector over a recursive call under a constructor"
    (Formula.eq (hd (ap x nil)) (hd y));
  removed "tester" (is_cons (ap x x));
  removed "equation with a constructor" (Formula.eq (ap x x) nil);
  removed "guard decided by the arguments" (Formula.eq (ap nil x) y);
  let kept name phi =
    check (sprintf "%s: returned physically" name) (phys_equal (unfold phi) phi)
  in
  kept "a selector that keeps the recursive call" (Formula.eq (tl (ap x y)) z);
  kept "no defined function" (Formula.eq (hd x) (hd y));
  (* a body with a free variable beside its parameters is not unfolded *)
  let fenv_open =
    let params, sret, body, b, p = Map.Poly.find_exn fenv (tvar "append") in
    Map.Poly.set fenv ~key:(tvar "append")
      ~data:(params, sret, T_bool.mk_if_then_else (Formula.eq z nil |> T_bool.of_formula) body body, b, p)
  in
  let phi = is_cons (ap x x) in
  check "a definition whose body reads a free variable is not unfolded"
    (phys_equal (Evaluator.unfold_eliminable_apps ~fenv:fenv_open phi) phi);
  (* the recorded slow question (list_x_append_base_5, fact clause, round 5) *)
  let e i = Term.mk_var (tvar (sprintf "e%d" i)) xsort in
  ignore e;
  let x0 = v "x0" in
  let ne a b = Formula.mk_neg (Formula.eq a b) in
  let slow =
    Formula.and_of
      [
        Formula.or_of
          [
            ne (hd (ap nil x0)) (hd nil);
            ne (hd (ap nil x0)) (hd (ap nil nil));
            ne (hd (ap x0 nil)) (hd nil);
            ne (hd (ap x0 nil)) (hd (ap nil nil));
            ne (hd (ap x0 x0)) (hd nil);
            ne (hd (ap x0 x0)) (hd (ap nil nil));
            ne (hd x0) (hd nil);
            ne (hd x0) (hd (ap nil nil));
            ne (ap x0 x0) nil;
            is_cons x0;
          ];
        Formula.or_of
          [
            Formula.eq (ap x0 x0) nil;
            Formula.mk_neg (is_cons (ap nil x0));
            Formula.mk_neg (is_cons (ap x0 nil));
            Formula.mk_neg (is_cons (ap x0 x0));
            Formula.mk_neg (is_cons x0);
          ];
      ]
  in
  let slow' = unfold slow in
  check
    (sprintf "the recorded slow question: %d applications -> %d (%s)"
       (defined_apps fenv slow) (defined_apps fenv slow') (Formula.str_of slow'))
    (defined_apps fenv slow' = 0);
  check "the recorded slow question stays unsatisfiable"
    (match
       Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None
         (Map.Poly.empty) [ slow' ]
     with
    | `Unsat -> true
    | _ -> false);
  (* random formulas *)
  let rng = Random.State.make [| 20261019 |] in
  let pick l = List.nth_exn l (Random.State.int rng (List.length l)) in
  let vars = [ x; y; z; nil ] in
  let rec lt d =
    if d = 0 || Random.State.int rng 3 = 0 then pick vars
    else ap (lt (d - 1)) (lt (d - 1))
  in
  let atom () =
    match Random.State.int rng 6 with
    | 0 -> Formula.eq (hd (lt 2)) (hd (lt 1))
    | 1 -> is_cons (lt 2)
    | 2 -> Formula.eq (lt 2) nil
    | 3 -> Formula.eq (tl (lt 2)) (lt 1)
    | 4 -> Formula.eq (lt 2) (lt 2)
    | _ ->
        Formula.mk_atom
          (T_int.mk_geq (app "xlen" [ lt 2 ]) (T_int.mk_int (Z.of_int (Random.State.int rng 3))))
  in
  let rec form d =
    if d = 0 then
      if Random.State.bool rng then atom () else Formula.mk_neg (atom ())
    else if Random.State.bool rng then Formula.mk_and (form (d - 1)) (form (d - 1))
    else Formula.mk_or (form (d - 1)) (form (d - 1))
  in
  let equiv = ref 0 and undec = ref 0 and inequiv = ref 0 and grew = ref 0
  and changed = ref 0 in
  for _ = 1 to 120 do
    let phi = form 2 in
    let phi' = unfold phi in
    if not (phys_equal phi phi') then incr changed;
    if defined_apps fenv phi' > defined_apps fenv phi then incr grew;
    match z3_equiv fenv phi phi' with
    | `Equiv -> incr equiv
    | `Undecided -> incr undec
    | `Inequiv ->
        incr inequiv;
        printf "  inequivalent: %s\n  vs %s\n" (Formula.str_of phi)
          (Formula.str_of phi')
  done;
  check
    (sprintf
       "120 random formulas: %d rewritten, %d Z3-equivalent, %d undecided, %d \
        inequivalent, %d with more applications"
       !changed !equiv !undec !inequiv !grew)
    (!inequiv = 0 && !grew = 0 && !changed > 0 && !equiv > 0);
  (* the equivalence question can fail: a guard-dropping mutant *)
  check "a mutant dropping the unfolding's guard is found inequivalent"
    (Poly.(z3_equiv fa (is_cons (ap x y)) (is_cons x) = `Inequiv))

let closure_tests () =
  (* Definition-site Boolean aliases are free even though the raw term
     variable collector does not see them. A caller binder must not capture
     them while unfolding. *)
  let bf = tvar "unfold_open_boolean_function" in
  let bp = tvar "unfold_open_boolean_predicate" in
  let alias =
    Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar bp) [] [])
  in
  let env =
    Map.Poly.singleton bf
      ([], T_bool.SBool, T_bool.of_formula alias, false, Formula.mk_true ())
  in
  let query =
    Formula.mk_forall
      [ (bp, T_bool.SBool) ]
      (Formula.eq
         (Term.mk_fvar_app bf [] T_bool.SBool [])
         (Term.mk_var bp T_bool.SBool))
  in
  check "fixed Boolean cannot equal both bound Boolean values"
    (match
       Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~fresh_solver:true
         ~id:None (FunEnv.mk_empty ())
         [
           Formula.mk_forall
             [ (bp, T_bool.SBool) ]
             (Formula.eq
                (Term.mk_var bf T_bool.SBool)
                (Term.mk_var bp T_bool.SBool));
         ]
     with
    | `Unsat -> true
    | _ -> false);
  check
    "eliminable unfolding refuses a free Boolean predicate under caller binder"
    (phys_equal (Evaluator.unfold_eliminable_apps ~fenv:env query) query);
  check
    "complete unfolding refuses a free Boolean predicate under caller binder"
    (Option.is_none (Evaluator.unfold_rec_apps ~fenv:env query));
  let closed_env =
    Map.Poly.singleton bf
      ([], T_bool.SBool, T_bool.make true, false, Formula.mk_true ())
  in
  check "closed Boolean definition still unfolds completely"
    (Option.is_some (Evaluator.unfold_rec_apps ~fenv:closed_env query));
  check "closed Boolean definition still unfolds eliminably"
    (not
       (phys_equal
          (Evaluator.unfold_eliminable_apps ~fenv:closed_env query)
          query));
  let raw_env =
    Map.Poly.singleton bf
      ([], T_bool.SBool, Term.mk_var bp T_bool.SBool, false, Formula.mk_true ())
  in
  check "complete unfolding refuses an open raw variable too"
    (Option.is_none (Evaluator.unfold_rec_apps ~fenv:raw_env query));
  let formal_env =
    Map.Poly.singleton bf
      ( [ (bp, T_bool.SBool) ],
        T_bool.SBool,
        T_bool.of_formula alias,
        false,
        Formula.mk_true () )
  in
  let formal_query =
    Formula.eq
      (Term.mk_fvar_app bf [ T_bool.SBool ] T_bool.SBool [ T_bool.make true ])
      (T_bool.make true)
  in
  check "Boolean formal binds alias in complete unfolding"
    (Option.is_some (Evaluator.unfold_rec_apps ~fenv:formal_env formal_query));
  check "Boolean formal binds alias in eliminable unfolding"
    (not
       (phys_equal
          (Evaluator.unfold_eliminable_apps ~fenv:formal_env formal_query)
          formal_query));
  let closed = Evaluator.known_function_body_is_closed in
  check "Int formal cannot close same-spelled Boolean alias"
    (not (closed [ (bp, T_int.SInt) ] (T_bool.of_formula alias)));
  let local =
    {
      Formula.kind = Predicate.MuOrNu;
      name = Ident.tvar_to_pvar bp;
      args = [];
      body = alias;
    }
  in
  check "local predicate scopes close definition and group body"
    (closed [] (T_bool.of_formula (Formula.mk_letrec [ local ] alias)));
  check "background function heads retain independent global identity"
    (closed [] (Term.mk_fvar_app bp [] T_bool.SBool []))

let () =
  let scope_only = Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") in
  if not scope_only then full_tests ();
  closure_tests ();
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
