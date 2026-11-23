open Core
open Ast
open Ast.LogicOld

let answer fenv phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~fresh_solver:true
      ~id:None fenv phi
  with
  | `Valid -> "valid"
  | `Invalid _ -> "invalid"
  | _ -> "undecided"

let passed = ref 0
let failed = ref 0

let check label ok =
  if ok then incr passed
  else (
    incr failed;
    eprintf "FAIL: %s\n%!" label)

let () =
  let s = Sort.SVar (Ident.Svar "defined_carrier") in
  let id n = Ident.Tvar n in
  let v n = Term.mk_var (id n) s in
  let x, y, z = (v "x", v "y", v "z") in
  let c =
    Formula.mk_exists
      (List.map [ "x"; "y"; "z" ] ~f:(fun n -> (id n, s)))
      (Formula.and_of [ Formula.neq x y; Formula.neq x z; Formula.neq y z ])
  in
  let body = T_bool.mk_if_then_else (T_bool.of_formula c) (v "u") (v "v") in
  let fenv =
    Map.Poly.singleton (id "carrier_choice")
      ([ (id "u", s); (id "v", s) ], s, body, false, Formula.mk_true ())
  in
  let call =
    Term.mk_fvar_app (id "carrier_choice") [ s; s ] s [ v "a"; v "b" ]
  in
  let phi =
    Formula.mk_imply
      (Formula.neq call (v "b"))
      (Formula.mk_exists
         [ (id "w", s) ]
         (Formula.and_of
            [ Formula.neq (v "w") (v "a"); Formula.neq (v "w") (v "b") ]))
  in
  check "original valid under the total definition"
    (String.equal (answer fenv phi) "valid");
  check "defining context is declined"
    (Option.is_none (FiniteSortExpansion.expand ~fenv ~max_instances:100 phi));
  (match
     FiniteSortExpansion.expand ~fenv:Map.Poly.empty ~max_instances:100 phi
   with
  | None -> check "bare shape is accepted" false
  | Some expanded ->
      check "bare shape is accepted" true;
      printf "native-context diagnostic: %s\n%!" (answer fenv expanded);
      let inlined =
        Formula.map_term expanded ~f:(function
          | Term.FunApp (FVar (f, _, _), [ a; b ], _)
            when Ident.tvar_equal f (id "carrier_choice") ->
              Term.subst
                (Map.Poly.of_alist_exn [ (id "u", a); (id "v", b) ])
                body
          | t -> t)
      in
      check "exactly substituted expansion has a countermodel"
        (String.equal (answer Map.Poly.empty inlined) "invalid"));
  List.iter [ true; false ] ~f:(fun positive ->
      let body = Formula.eq (v "w") (v "a") in
      let control =
        (if positive then Formula.mk_exists else Formula.mk_forall)
          [ (id "w", s) ]
          body
      in
      match
        FiniteSortExpansion.expand ~fenv:Map.Poly.empty ~max_instances:100
          control
      with
      | None -> check "definition-free control accepted" false
      | Some expanded ->
          check "definition-free control accepted" true;
          check "definition-free verdict preserved"
            (String.equal
               (answer Map.Poly.empty expanded)
               (if positive then "valid" else "invalid")));
  (* [~svar_free_definitions:true]: the definition above reads the sort
     variable, so it is still declined *)
  check "sort-variable definition declined with svar_free_definitions"
    (Option.is_none
       (FiniteSortExpansion.expand_why ~svar_free_definitions:true ~fenv
          ~max_instances:100 phi
       |> function `Expanded p -> Some p | _ -> None));
  (* a recursive definition over the integers alone (a power of two) is
     admitted, and the verdict of a question that also applies it is kept in
     both directions *)
  let k = Term.mk_var (id "k") T_int.SInt in
  let pow_body =
    T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.leq k (T_int.zero ())))
      (T_int.one ())
      (T_int.mk_mul (T_int.from_int 2)
         (Term.mk_fvar_app (id "pow2") [ T_int.SInt ] T_int.SInt
            [ T_int.mk_sub k (T_int.one ()) ]))
  in
  let int_fenv =
    Map.Poly.singleton (id "pow2")
      ([ (id "k", T_int.SInt) ], T_int.SInt, pow_body, true, Formula.mk_true ())
  in
  let pow3 =
    Term.mk_fvar_app (id "pow2") [ T_int.SInt ] T_int.SInt [ T_int.from_int 3 ]
  in
  check "integer definition admitted by svar_free_definition"
    (FiniteSortExpansion.svar_free_definition
       (Map.Poly.find_exn int_fenv (id "pow2")));
  check "sort-variable definition refused by svar_free_definition"
    (not
       (FiniteSortExpansion.svar_free_definition
          (Map.Poly.find_exn fenv (id "carrier_choice"))));
  List.iter [ true; false ] ~f:(fun positive ->
      let body =
        Formula.and_of
          [
            Formula.eq (v "w") (v "a");
            Formula.eq pow3 (T_int.from_int (if positive then 8 else 9));
          ]
      in
      let q = Formula.mk_exists [ (id "w", s) ] body in
      match
        FiniteSortExpansion.expand_why ~svar_free_definitions:true
          ~fenv:int_fenv ~max_instances:100 q
      with
      | `Expanded expanded ->
          check "integer-definition context accepted" true;
          printf "integer definition (%b): original %s, expanded %s\n%!"
            positive (answer int_fenv q) (answer int_fenv expanded);
          (* a recursive definition may leave Z3 undecided; what is
             checked is that no decided answer differs from the original's
             or from the expected one *)
          let a = answer int_fenv q and b = answer int_fenv expanded in
          let expected = if positive then "valid" else "invalid" in
          check "integer-definition verdict preserved"
            ((String.equal a b || String.equal a "undecided"
             || String.equal b "undecided")
            && List.for_all [ a; b ] ~f:(fun x ->
                   String.equal x expected || String.equal x "undecided"))
      | _ -> check "integer-definition context accepted" false);
  (* the same sort-variable definition, not recursive and not applied by the
     question, is admitted: the question's verdict is kept both ways *)
  List.iter [ true; false ] ~f:(fun positive ->
      let q =
        (if positive then Formula.mk_exists else Formula.mk_forall)
          [ (id "w", s) ]
          (Formula.eq (v "w") (v "a"))
      in
      match
        FiniteSortExpansion.expand_why ~svar_free_definitions:true ~fenv
          ~max_instances:100 q
      with
      | `Expanded expanded ->
          check "unreached non-recursive definition admitted" true;
          check "unreached-definition verdict preserved"
            (String.equal (answer fenv q) (answer fenv expanded)
            && String.equal (answer fenv expanded)
                 (if positive then "valid" else "invalid"))
      | _ -> check "unreached non-recursive definition admitted" false);
  (* an integer-valued recursive [g] (S-free by its own sorts) applying an
     integer-valued non-recursive [h] whose body observes the carrier of the
     sort variable: [g k = ite (h k = 1) 0 (g k + 1)] has a solution only
     when the carrier has at least three elements, so the pair is declined
     although neither is applied by the question; [h] alone is admitted *)
  let h_body =
    T_bool.mk_if_then_else (T_bool.of_formula c) (T_int.one ()) (T_int.zero ())
  in
  let h_app =
    Term.mk_fvar_app (id "carrier_three") [ T_int.SInt ] T_int.SInt [ k ]
  in
  let g_body =
    T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.eq h_app (T_int.one ())))
      (T_int.zero ())
      (T_int.mk_add
         (Term.mk_fvar_app (id "needs_three") [ T_int.SInt ] T_int.SInt [ k ])
         (T_int.one ()))
  in
  let h_def =
    ([ (id "k", T_int.SInt) ], T_int.SInt, h_body, false, Formula.mk_true ())
  in
  let g_def =
    ([ (id "k", T_int.SInt) ], T_int.SInt, g_body, true, Formula.mk_true ())
  in
  let pair_fenv =
    Map.Poly.of_alist_exn
      [ (id "carrier_three", h_def); (id "needs_three", g_def) ]
  in
  let q3 =
    Formula.mk_exists
      (List.map [ "p"; "q"; "r" ] ~f:(fun n -> (id n, s)))
      (Formula.and_of
         [ Formula.neq (v "p") (v "q"); Formula.neq (v "p") (v "r");
           Formula.neq (v "q") (v "r") ])
  in
  check "S-free definition applying a carrier-reading one is S-free alone"
    (FiniteSortExpansion.svar_free_definition g_def);
  check "S-free definition applying a carrier-reading one is declined"
    (match
       FiniteSortExpansion.expand_why ~svar_free_definitions:true
         ~fenv:pair_fenv ~max_instances:100 q3
     with
    | `Declined why ->
        String.is_substring why ~substring:"svar-free-applying-unadmitted"
    | _ -> false);
  check "the carrier-reading definition alone is admitted when unreached"
    (match
       FiniteSortExpansion.expand_why ~svar_free_definitions:true
         ~fenv:(Map.Poly.singleton (id "carrier_three") h_def)
         ~max_instances:100 q3
     with
    | `Expanded _ -> true
    | _ -> false);
  (* a recursion on a decreasing integer guarded below, reading the sort
     variable ([count_eq k x = ite (k <= 0) 0 (count_eq (k - 1) x + ite (x = a) 1 0)]):
     unreached, it is admitted (one solution in every structure); the same
     recursion without the guard is declined *)
  let xs = v "xs" in
  let count_app arg =
    Term.mk_fvar_app (id "count_eq") [ T_int.SInt; s; T_int.SInt ] T_int.SInt
      [ arg; xs ]
  in
  let step =
    T_int.mk_add
      (count_app (T_int.mk_sub k (T_int.one ())))
      (T_bool.mk_if_then_else
         (T_bool.of_formula (Formula.eq xs (v "a")))
         (T_int.one ()) (T_int.zero ()))
  in
  let guarded_body =
    T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.leq k (T_int.zero ())))
      (T_int.zero ()) step
  in
  let count_def body =
    ( [ (id "k", T_int.SInt); (id "xs", s) ],
      T_int.SInt, body, true, Formula.mk_true () )
  in
  let admitted body =
    match
      FiniteSortExpansion.expand_why ~svar_free_definitions:true
        ~fenv:(Map.Poly.singleton (id "count_eq") (count_def body))
        ~max_instances:100 q3
    with
    | `Expanded _ -> true
    | _ -> false
  in
  check "guarded integer-descent recursion reading the sort admitted unreached"
    (admitted guarded_body);
  check "unguarded recursion reading the sort declined" (not (admitted step));
  printf "%d ok, %d failed\nDONE\n%!" !passed !failed;
  if !failed <> 0 then exit 1
