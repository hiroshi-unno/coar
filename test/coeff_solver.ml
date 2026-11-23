(* Does the coefficient solver keep its contract, and does a linear template
   with its Farkas statement give an implied atom through it?

   - On random linear systems over integer unknowns with a planted solution
     whose entries lie in [-1, 1] (some of them 0): [CoeffSolver.solve]
     answers [Solved], every assignment satisfies the system (re-checked here
     by evaluation, independently of the solver's own Z3 check), with
     [~small:1] every value lies in [-1, 1] (both ways of stating the bound),
     with [~prefer_zero] the planted zeros are kept, and in [Min_abs]
     mode the sum of absolute values is at most the planted one's.
   - A system with no solution ([x + y = 1], [x + y = 2]) answers
     [No_solution] in both modes, never an assignment.
   - [CoeffSolver.checked] rejects a corrupted assignment (one value moved by
     one) of a system that pins it.
   - A template atom over [x, y] with its [Template.implied_by] statement
     for the region [0 <= x <= 2, y = x]: the instantiated atom is implied
     by the region (Z3 validity), and a second atom asked to also exclude
     the point [(3, 3)] still is, and excludes it.

   Build and run with
     dune build test/coeff_solver.exe && ./_build/default/test/coeff_solver.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module C = Linarith.CoeffSolver

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let var (v, s) = Term.mk_var v s
let i k = T_int.mk_int (Z.of_int k)

let value sol v =
  match List.Assoc.find sol v ~equal:Ident.tvar_equal with
  | Some t -> Z.to_int (T_int.let_int (Evaluator.simplify_term t))
  | None -> 0

let holds phi sol =
  Formula.is_true @@ Evaluator.simplify
  @@ Formula.subst (Map.Poly.of_alist_exn sol) phi

let () =
  let rng = Random.State.make [| 3011 |] in
  for trial = 1 to 60 do
    let k = 2 + Random.State.int rng 3 in
    let us =
      List.init k ~f:(fun j -> (Ident.Tvar (sprintf "c%d" j), T_int.SInt))
    in
    let planted = List.map us ~f:(fun _ -> Random.State.int rng 3 - 1) in
    let rows =
      List.init
        (1 + Random.State.int rng 3)
        ~f:(fun _ -> List.map us ~f:(fun _ -> Random.State.int rng 7 - 3))
    in
    let dot r xs =
      List.fold2_exn r xs ~init:0 ~f:(fun acc a x -> acc + (a * x))
    in
    let lhs r =
      T_int.mk_sum (i 0)
        (List.map2_exn r us ~f:(fun a u -> T_int.mk_mul (i a) (var u)))
    in
    (* each row an equation or an inequality the planted point satisfies *)
    let phi =
      Formula.and_of
        (List.map rows ~f:(fun r ->
             let v = dot r planted in
             if Random.State.bool rng then Formula.eq (lhs r) (i v)
             else Formula.leq (lhs r) (i (v + Random.State.int rng 2))))
    in
    let tag = sprintf "trial %d (%s)" trial (Formula.str_of phi) in
    if Option.is_some (Sys.getenv "COEFF_TRACE") then printf "%s\n%!" tag;
    let zeros =
      List.filter_map (List.zip_exn us planted) ~f:(fun (u, p) ->
          if p = 0 then Some (fst u) else None)
    in
    (match C.solve ~id:None us phi with
    | Solved sol -> check (tag ^ ": an assignment satisfies") (holds phi sol)
    | _ -> check (tag ^ ": solved") false);
    List.iter [ C.Bounds; C.Values ] ~f:(fun small_by ->
        match C.solve ~small:1 ~small_by ~id:None us phi with
        | Solved sol ->
            check (tag ^ ": small satisfies") (holds phi sol);
            check
              (tag ^ ": small within [-1, 1]")
              (List.for_all us ~f:(fun (u, _) -> abs (value sol u) <= 1))
        | _ -> check (tag ^ ": small solved") false);
    (match C.solve ~prefer_zero:zeros ~id:None us phi with
    | Solved sol ->
        check (tag ^ ": masked satisfies") (holds phi sol);
        check
          (tag ^ ": the planted zeros are kept")
          (List.for_all zeros ~f:(fun u -> value sol u = 0))
    | _ -> check (tag ^ ": masked solved") false);
    if Option.is_some (Sys.getenv "COEFF_TRACE") then printf "  opt\n%!";
    match C.solve ~mode:C.Min_abs ~id:None us phi with
    | Solved sol ->
        check (tag ^ ": optimised satisfies") (holds phi sol);
        let l1 =
          List.sum (module Int) us ~f:(fun (u, _) -> abs (value sol u))
        in
        check
          (tag ^ ": optimised no larger than the planted point")
          (l1 <= List.sum (module Int) planted ~f:abs)
    | _ -> check (tag ^ ": optimised solved") false
  done

let () =
  let x = (Ident.Tvar "x", T_int.SInt) and y = (Ident.Tvar "y", T_int.SInt) in
  let s = T_int.mk_add (var x) (var y) in
  let none = Formula.and_of [ Formula.eq s (i 1); Formula.eq s (i 2) ] in
  List.iter [ C.Z3; C.Min_abs ] ~f:(fun mode ->
      check "an unsatisfiable system has no solution"
        (match C.solve ~mode ~id:None [ x; y ] none with
        | No_solution -> true
        | _ -> false));
  let pinned =
    Formula.and_of [ Formula.eq (var x) (i 2); Formula.eq (var y) (i (-1)) ]
  in
  check "a right assignment passes the check"
    (Option.is_some
       (C.checked ~timeout:None ~id:None pinned
          [ (fst x, i 2); (fst y, i (-1)) ]));
  check "a corrupted assignment is rejected"
    (Option.is_none
       (C.checked ~timeout:None ~id:None pinned
          [ (fst x, i 3); (fst y, i (-1)) ]))

(* a template atom implied by a region *)
let () =
  let x = (Ident.Tvar "x", T_int.SInt) and y = (Ident.Tvar "y", T_int.SInt) in
  let region =
    Formula.and_of
      [
        Formula.leq (i 0) (var x);
        Formula.leq (var x) (i 2);
        Formula.eq (var y) (var x);
      ]
  in
  let rows =
    Option.value_exn (Linarith.Rows.region_rows_over [ x; y ] region)
  in
  let a = Linarith.Template.atom ~prefix:"TPL_" [ x; y ] in
  let t = [ [ a ] ] in
  let phi =
    Formula.and_of (Linarith.Template.implied_by ~prefix:"TPM_" rows a)
  in
  let unknowns = Set.to_list (Formula.term_sort_env_of phi) in
  (match C.solve ~small:2 ~id:None unknowns phi with
  | Solved sol ->
      let inst = Linarith.Template.instantiate t sol in
      check "the instantiated atom is implied by the region"
        (Z3Smt.Z3interface.is_valid ~id:None (get_fenv ())
           (Formula.mk_imply region inst))
  | _ -> check "the template statement is solved" false);
  (* the same atom asked to exclude (3, 3) as well *)
  let excl =
    Formula.subst
      (Map.Poly.of_alist_exn [ (fst x, i 3); (fst y, i 3) ])
      (Formula.mk_neg (Linarith.Template.formula t))
  in
  let phi2 = Formula.and_of [ phi; excl ] in
  let unknowns2 = Set.to_list (Formula.term_sort_env_of phi2) in
  match C.solve ~small:3 ~id:None unknowns2 phi2 with
  | Solved sol ->
      let inst = Linarith.Template.instantiate t sol in
      check "the separating atom is implied by the region"
        (Z3Smt.Z3interface.is_valid ~id:None (get_fenv ())
           (Formula.mk_imply region inst));
      check "the separating atom excludes (3, 3)"
        (Formula.is_false @@ Evaluator.simplify
        @@ Formula.subst
             (Map.Poly.of_alist_exn [ (fst x, i 3); (fst y, i 3) ])
             inst)
  | _ -> check "the separating statement is solved" false

(* Coefficient unknowns and program variables have distinct ownership. *)
let () =
  let next = Atomic.get Ident.tvar_count in
  let prefix = "scope_collision_" in
  let x = (Ident.Tvar (prefix ^ Int.to_string next), T_int.SInt) in
  let a = Linarith.Template.atom ~prefix [ x ] in
  let unknowns = Linarith.Template.unknowns_of_atom a in
  check "template unknowns avoid the next fresh-looking program name"
    (List.for_all unknowns ~f:(fun (v, _) -> not (Ident.tvar_equal v (fst x))));
  check "all template unknowns remain distinct"
    (Set.length (Set.Poly.of_list (List.map unknowns ~f:fst))
    = List.length unknowns);
  let independent =
    if List.exists unknowns ~f:(fun (v, _) -> Ident.tvar_equal v (fst x)) then
      false
    else
      let at value =
        let assignment =
          Map.Poly.of_alist_exn
            ((fst x, i value)
            :: (fst a.const, i (-7))
            :: List.map a.coeffs ~f:(fun (v, _) -> (v, i 2)))
        in
        Evaluator.simplify
          (Formula.subst assignment (Linarith.Template.atom_formula a))
      in
      Formula.is_false (at 3) && Formula.is_true (at 4)
  in
  check "program value and coefficient value substitute independently"
    independent;
  let malformed width =
    try
      ignore
        (Linarith.Template.implied_by ~prefix:"scope_rows_"
           [ (List.init width ~f:(fun _ -> Z.one), Z.zero) ]
           a);
      false
    with Invalid_argument _ | Failure _ -> true
  in
  check "short template row is refused" (malformed 0);
  check "overlong template row is refused" (malformed 2);
  let correct =
    try
      ignore
        (Linarith.Template.implied_by ~prefix:"scope_rows_"
           [ ([ Z.one ], Z.zero) ]
           a);
      true
    with _ -> false
  in
  check "matching template row remains supported" correct;
  let counter = Atomic.get Ident.tvar_count in
  let multiplier_prefix = "multiplier_collision_" in
  let coefficient = Ident.Tvar (multiplier_prefix ^ Int.to_string counter) in
  let manual : Linarith.Template.atom =
    {
      vars = [ x ];
      coeffs = [ (coefficient, T_int.SInt) ];
      const = (Ident.Tvar "multiplier_const", T_int.SInt);
    }
  in
  let condition =
    Formula.and_of
      (Linarith.Template.implied_by ~prefix:multiplier_prefix
         [ ([ Z.one ], Z.zero) ]
         manual)
  in
  let names =
    Formula.term_sort_env_of condition |> Set.to_list |> List.map ~f:fst
  in
  check "implication multipliers remain distinct from template coefficients"
    (List.exists names ~f:(fun name ->
         String.is_prefix (Ident.name_of_tvar name) ~prefix:multiplier_prefix
         && not (Ident.tvar_equal name coefficient)))

(* Separator coefficients must stay distinct from known function names. *)
let () =
  let open Ast.LogicOld in
  let saved = get_fenv () in
  Exn.protect
    ~finally:(fun () -> set_fenv saved)
    ~f:(fun () ->
      let xs = [ Ident.Tvar "sep_probe_x"; Ident.Tvar "sep_probe_y" ] in
      let point x y = [ Q.of_int x; Q.of_int y ] in
      let pos = [ point 0 1; point 1 2 ] in
      let neg = [ point 1 0; point 2 1 ] in
      let run label fenv =
        set_fenv fenv;
        match Linarith.Separate.separator ~real:false xs pos neg with
        | None -> check ("separator with " ^ label) false
        | Some g ->
            let holds p =
              Formula.is_true @@ Evaluator.simplify
              @@ Formula.subst
                   (Map.Poly.of_alist_exn
                      (List.map2_exn xs p ~f:(fun x q ->
                           (x, T_int.mk_int (Q.to_bigint q)))))
                   g
            in
            let correct =
              List.for_all pos ~f:holds
              && List.for_all neg ~f:(fun p -> not (holds p))
            in
            printf "SEPARATE_PROBE %s guard=%s correct=%b\n%!" label
              (Formula.str_of g) correct;
            check ("separator with " ^ label) correct
        | exception exn ->
            printf "SEPARATE_PROBE %s exception=%s\n%!" label
              (Exn.to_string exn);
            check ("separator with " ^ label) false
      in
      run "clean" Map.Poly.empty;
      List.iter [ false; true ] ~f:(fun boolean ->
          let next = Atomic.get Ident.tvar_count in
          let name = Ident.Tvar ("sep_w" ^ Int.to_string next) in
          let sort, body =
            if boolean then (T_bool.SBool, T_bool.mk_true ())
            else (T_int.SInt, T_int.mk_int (Z.of_int (-1)))
          in
          run
            (if boolean then "Boolean same spelling"
             else "integer same spelling")
            (Map.Poly.singleton name ([], sort, body, true, Formula.mk_true ()))))

let () =
  printf "%d ok, %d violations\n" !oks !fails;
  if !fails > 0 then exit 1
