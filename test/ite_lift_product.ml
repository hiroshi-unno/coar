(* Does [Evaluator.simplify] lift conditionals without multiplying them
   ([Evaluator.lift_without_product], on by default), and is its result still
   equivalent to its input?

   [simplify_term] and [simplify_atom] lift a conditional out of an
   application, [f t (ite c a b)] to [ite c (f t a) (f t b)].  When [t] is a
   conditional too, lifting both puts the product of their leaves into the
   result, and an application nested in a branch multiplies again.  With the
   switch on, an application of two conditionals is lifted only when they test
   one condition (lifted together) and is otherwise kept.

   Checked here, all with the switch on unless said:
   1. a family of sums of conditionals nested [depth] levels: the result is
      within three times the input's size, and Z3 finds it equivalent to the
      input; with the switch off the same input grows past fifty times (the
      product the switch removes, shown so the check cannot pass vacuously);
   2. two conditionals on one condition under an application and under a
      comparison: lifted together, so the two branches' sides meet pairwise
      ([x + z], [y + w]) and never across ([x + w]); equivalent by Z3;
   2b. a [Case] beside an [ite], or among an [ite]'s leaves, is still lifted
      and eliminated: no [Case] is left in the result (the Z3 encoding takes
      none), and the result is equivalent by Z3 to the switch-off result;
   3. the formula that did not simplify within 200 s on the upper-bound
      probe's grouped question of a Thrust benchmark (three-way conditionals
      from reads of two-element concatenations nested in constructors of two
      arguments; 142,236 nodes as read, 16.3 million after the simplification
      with the switch off, which took 198 s of CPU): read from
      [benchmarks/QSMT/simple/ite_lift_nested_constructors_sat.smt2], simplified
      within [budget] seconds of CPU, to fewer nodes than it had, and Z3
      finds the result equivalent to it (a 60 s budget; an undecided answer is
      reported as such and fails the check, since it was decided when this
      was written).

   Build and run from the repository root with
     dune build test/ite_lift_product.exe && ./_build/default/test/ite_lift_product.exe
   Expected: every line "ok", and "N ok, 0 failed". *)
open Core
open Ast
open Ast.LogicOld

let failures = ref 0
let oks = ref 0

let check name ok detail =
  if ok then incr oks else incr failures;
  printf "%-6s %-58s %s\n%!" (if ok then "ok" else "FAILED") name detail

let var name = Term.mk_var (Ident.Tvar name) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)

let with_switch b f =
  let saved = Atomic.get Evaluator.lift_without_product in
  Atomic.set Evaluator.lift_without_product b;
  Exn.protect ~f ~finally:(fun () ->
      Atomic.set Evaluator.lift_without_product saved)

(* every free variable is an integer here, or is declared in [senv] *)
let equivalent ?(timeout = 20_000) phi psi =
  let q = Formula.mk_neg (Formula.mk_iff phi psi) in
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some timeout) ~id:None
      (LogicOld.get_fenv ()) [ q ]
  with
  | `Unsat -> `Equivalent
  | `Sat _ -> `Different
  | _ -> `Undecided

let str_of_equiv = function
  | `Equivalent -> "equivalent by Z3"
  | `Different -> "DIFFERENT by Z3"
  | `Undecided -> "undecided by Z3"

(* 1.  t_0 = x;  t_{k+1} = ite (k <= j) t_k a_k + ite (j <= y_k) u_k b_k,
   under the comparison [t_depth >= 0]: two conditionals on different
   conditions under one addition at every level *)
let nested_sums depth =
  let j = var "j" in
  let rec go k t =
    if k = depth then t
    else
      let s = Int.to_string k in
      go (k + 1)
        (T_int.mk_add
           (T_bool.mk_if_then_else
              (T_bool.of_formula (Formula.leq (int k) j))
              t
              (var ("a" ^ s)))
           (T_bool.mk_if_then_else
              (T_bool.of_formula (Formula.leq j (var ("y" ^ s))))
              (var ("u" ^ s))
              (var ("b" ^ s))))
  in
  Formula.geq (go 0 (var "x")) (int 0)

let check_nested_sums () =
  List.iter [ 4; 8; 12 ] ~f:(fun depth ->
      let phi = nested_sums depth in
      let n = Formula.ast_size phi in
      let on = with_switch true (fun () -> Evaluator.simplify phi) in
      let n_on = Formula.ast_size on in
      check
        (sprintf "nested sums, depth %d: linear size" depth)
        (n_on <= 3 * n)
        (sprintf "%d nodes -> %d" n n_on);
      let e = equivalent phi on in
      check
        (sprintf "nested sums, depth %d: equivalent" depth)
        Poly.(e = `Equivalent)
        (str_of_equiv e);
      if depth = 12 then
        let off = with_switch false (fun () -> Evaluator.simplify phi) in
        let n_off = Formula.ast_size off in
        check "nested sums, depth 12, switch off: the product"
          (n_off > 50 * n)
          (sprintf "%d nodes -> %d" n n_off))

(* 2.  ite c x y + ite c z w >= 0, and ite c x y <= ite c z w *)
let check_one_condition () =
  let c = T_bool.of_formula (Formula.leq (var "j") (int 0)) in
  let x = var "x" and y = var "y" and z = var "z" and w = var "w" in
  List.iter
    [
      ( "one condition under an addition",
        [ "x + w"; "w + x"; "y + z"; "z + y" ],
        [ [ "x + z"; "z + x" ]; [ "y + w"; "w + y" ] ],
        Formula.geq
          (T_int.mk_add
             (T_bool.mk_if_then_else c x y)
             (T_bool.mk_if_then_else c z w))
          (int 0) );
      ( "one condition under a comparison",
        [ "x <= w"; "w >= x"; "y <= z"; "z >= y" ],
        [ [ "x <= z"; "z >= x" ]; [ "y <= w"; "w >= y" ] ],
        Formula.leq
          (T_bool.mk_if_then_else c x y)
          (T_bool.mk_if_then_else c z w) );
    ]
    ~f:(fun (name, mixed_pairs, joined_pairs, phi) ->
      let on = Evaluator.simplify phi in
      (* lifted together: the branches' sides meet pairwise, x with z and y
         with w, and never x with w or y with z *)
      let printed = Formula.str_of on in
      let mixed =
        List.filter mixed_pairs ~f:(fun p ->
            String.is_substring printed ~substring:p)
      in
      let joined =
        List.for_all joined_pairs
          ~f:
            (List.exists ~f:(fun p -> String.is_substring printed ~substring:p))
      in
      check
        (name ^ ": lifted together")
        (List.is_empty mixed && joined)
        (sprintf "%s%s%s"
           (if List.is_empty mixed then ""
            else "mixed: " ^ String.concat ~sep:", " mixed ^ "; ")
           (if joined then "" else "not lifted; ")
           printed);
      let e = equivalent phi on in
      check (name ^ ": equivalent") Poly.(e = `Equivalent) (str_of_equiv e))

(* 2b.  a [Case] beside or below an [ite]: still lifted out of every
   application and eliminated at its atom, since the Z3 encoding has no case
   for [Case] (a [Case] left inside an atom is "not supported" there) *)
let rec has_case = function
  | Term.FunApp (T_int.Case _, _, _) -> true
  | Term.FunApp (T_bool.Formula phi, ts, _) ->
      formula_has_case phi || List.exists ts ~f:has_case
  | Term.FunApp (_, ts, _) -> List.exists ts ~f:has_case
  | Term.Var _ -> false
  | Term.LetTerm (_, _, d, b, _) -> has_case d || has_case b

and formula_has_case phi =
  let found = ref false in
  ignore
    (Formula.map_term phi ~f:(fun t ->
         if has_case t then found := true;
         t));
  !found

let check_case_lifted () =
  let j = var "j" and k = var "k" in
  let case = T_int.mk_case 2 k [ var "x"; var "y" ] in
  let ite1 =
    T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.leq j (int 0)))
      case (var "z")
  in
  let ite2 =
    T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.leq j (var "w")))
      (var "u") (var "v")
  in
  List.iter
    [
      ( "a Case leaf of an ite beside an ite",
        Formula.geq (T_int.mk_add ite1 ite2) (int 0) );
      ("a Case beside an ite", Formula.geq (T_int.mk_add case ite2) (int 0));
      ("a Case leaf of an ite against an ite", Formula.leq ite1 ite2);
    ]
    ~f:(fun (name, phi) ->
      let on = Evaluator.simplify phi in
      check (name ^ ": no Case left")
        (not (formula_has_case on))
        (Formula.str_of on);
      (* the input holds a [Case], which Z3 cannot be asked about, so the
         result is compared with the switch-off result, Case-free *)
      let off = with_switch false (fun () -> Evaluator.simplify phi) in
      let e = equivalent off on in
      check (name ^ ": equivalent") Poly.(e = `Equivalent) (str_of_equiv e))

(* 3.  the formula of the grouped question *)
let budget = 10.0

let check_dumped () =
  let file = "benchmarks/QSMT/simple/ite_lift_nested_constructors_sat.smt2" in
  let phi =
    SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
    |> Formula.elim_let
  in
  (* the reader closes the file's constants existentially; the question is
     about the matrix *)
  let phi =
    match phi with
    | Formula.Bind (Formula.Exists, _, body, _) -> body
    | phi -> phi
  in
  let n = Formula.ast_size phi in
  (* ITE_LIFT_PRODUCT_OFF=1: the dumped formula with the switch off as well, a
     demonstration of what the check guards against rather than a check (it
     did not return within 200 s in the solver; run it under a time limit) *)
  if Option.is_some (Sys.getenv "ITE_LIFT_PRODUCT_OFF") then (
    printf "simplifying the grouped question with the switch off...\n%!";
    let cpu0 = Stdlib.Sys.time () in
    let off = with_switch false (fun () -> Evaluator.simplify phi) in
    printf "switch off: %d nodes -> %d in %.2f s CPU\n%!" n
      (Formula.ast_size off)
      (Stdlib.Sys.time () -. cpu0));
  let started = Time_float.now () in
  let cpu0 = Stdlib.Sys.time () in
  let on = Evaluator.simplify phi in
  let cpu = Stdlib.Sys.time () -. cpu0 in
  let wall =
    Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) started)
  in
  let n_on = Formula.ast_size on in
  check "grouped question: simplified within the budget"
    Float.(cpu <= budget)
    (sprintf "%d nodes -> %d in %.2f s CPU (%.2f s wall), budget %.0f s" n n_on
       cpu wall budget);
  check "grouped question: not grown" (n_on <= n)
    (sprintf "%d nodes -> %d" n n_on);
  let e = equivalent ~timeout:60_000 phi on in
  check "grouped question: equivalent" Poly.(e = `Equivalent) (str_of_equiv e)

let () =
  printf "Z3 version: %s\n%!" Z3.Version.to_string;
  check_nested_sums ();
  check_one_condition ();
  check_case_lifted ();
  check_dumped ();
  printf "%d ok, %d failed\n" !oks !failures;
  if !failures > 0 then exit 1
