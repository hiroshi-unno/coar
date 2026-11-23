(* Does the [Yices_model_itp] leaf of binary interpolation give interpolants,
   and only interpolants, on arithmetic queries including nonlinear ones?
   For a pair [A], [B] with [A /\ B] unsatisfiable the leaf is asked through
   [Interpolant.binary] with [phi1 = A] and [phi2 = not B]; every answer [I]
   is checked here by Z3, independently of the leaf's own check: [A => I]
   valid, [I /\ B] unsatisfiable, and the free variables of [I] among those
   [A] and [B] share.

   - Nonlinear real pairs the leaf must answer: a parabola region against a
     half-line, a disc against a half-plane, a region above a parabola
     against one below the axis, two disjoint discs.
   - Linear real pairs it must answer, also answered by [Farkas_lra] (both
     answers checked).
   - A pair it must decline: [x * x = 2 /\ x > 0] against [x < 1], whose only
     model gives the shared [x] the irrational value of the square root of
     2, which Yices's [check-sat-assuming-model] cannot take.
   - A satisfiable pair, where it must answer that no interpolant exists.
   - A nonlinear integer pair, checked for soundness only (answered or
     declined).
   - The checks can fail: [true] for a satisfiable [B] fails them.
   Prints "SKIP" and passes when [yices-smt2] is absent.  Ends with
   "DONE <failures> failures of <checks> checks"; exit status 1 iff a check
   failed.  Build and run with
     dune build test/yices_itp.exe && ./_build/default/test/yices_itp.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module I = Interpolation.Interpolant

let fails = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr fails;
    printf "FAIL %s\n%!" name)

let valid phi = Z3Smt.Z3interface.is_valid ~id:None (get_fenv ()) phi
let fvs phi = Set.Poly.map (Formula.term_sort_env_of phi) ~f:fst

let shared a b =
  Set.to_list
    (Set.inter (Formula.term_sort_env_of a) (Formula.term_sort_env_of b))

let is_interpolant a b itp =
  valid (Formula.mk_imply a itp)
  && valid (Formula.mk_neg (Formula.and_of [ itp; b ]))
  && Set.is_subset (fvs itp) ~of_:(Set.inter (fvs a) (fvs b))

(* a formula from SMT-LIB text over the named variables of one sort *)
let formula sort names text =
  let uni_senv =
    Map.Poly.of_alist_exn (List.map names ~f:(fun n -> (Ident.Tvar n, sort)))
  in
  Typeinf.typeinf_formula ~print:(fun _ -> ()) ~default:(Some sort)
  @@ Formula.and_of @@ fst
  @@ SMT.Smtlib2.from_string ~print:(fun _ -> ()) ~inline:false ~uni_senv
  @@ sprintf "(assert %s)" text

let r = formula T_real.SReal

let ask leaf a b =
  I.binary ~leaves:[ leaf ]
    ~solve_chc:(fun ~bpvs:_ _ -> failwith "no CHC solver in this test")
    ~qelim:Fn.id (shared a b) a (Formula.mk_neg b)

let yices = I.Yices_model_itp 16

let must_answer ?(also_farkas = false) name a b =
  (match ask yices a b with
  | I.Interpolant itp ->
      check (name ^ ": interpolant") (is_interpolant a b itp);
      printf "  %s: %s\n%!" name (Formula.str_of itp)
  | I.No_interpolant -> check (name ^ ": answered, not 'none'") false
  | I.Declined -> check (name ^ ": answered, not declined") false);
  if also_farkas then
    match ask I.Farkas_lra a b with
    | I.Interpolant itp ->
        check (name ^ ": Farkas interpolant") (is_interpolant a b itp)
    | _ -> check (name ^ ": Farkas answered") false

let () =
  if not (Yices.YicesSmt.available ()) then (
    print_endline "SKIP: no yices-smt2 in the working directory or on the PATH";
    print_endline "DONE 0 failures of 0 checks";
    exit 0);
  (* the checks themselves can fail *)
  check "a non-interpolant is rejected"
    (not
       (is_interpolant (r [ "x" ] "(> x 0.0)") (r [ "x" ] "(< x 1.0)")
          (Formula.mk_true ())));
  (* nonlinear real pairs *)
  must_answer "parabola strip / half-line"
    (r [ "u"; "x" ] "(and (> (* u u) (+ x 1.0)) (< u 1.0) (> u (- 1.0)))")
    (r [ "x" ] "(>= x 0.0)");
  must_answer "disc / half-plane"
    (r [ "x"; "y" ] "(< (+ (* x x) (* y y)) 1.0)")
    (r [ "x"; "z" ] "(and (> x 2.0) (= z x))");
  must_answer "above parabola / below axis"
    (r [ "x"; "y" ] "(>= y (+ (* x x) 1.0))")
    (r [ "y"; "z" ] "(and (<= y 0.0) (= z (* y y)))");
  must_answer "two discs"
    (r [ "x"; "y" ] "(<= (+ (* x x) (* y y)) 1.0)")
    (r [ "x"; "y" ] "(<= (+ (* (- x 3.0) (- x 3.0)) (* y y)) 1.0)");
  (* linear real pairs, compared with Farkas *)
  must_answer ~also_farkas:true "chain"
    (r [ "x"; "y"; "a" ] "(and (<= x y) (<= y a) (<= a 0.0))")
    (r [ "x"; "b" ] "(and (>= x b) (>= b 1.0))");
  must_answer ~also_farkas:true "wedge"
    (r [ "x"; "y" ] "(and (<= (+ x y) 1.0) (<= (- x y) 0.0))")
    (r [ "x"; "y" ] "(and (>= x 1.0) (<= y 0.0))");
  (* an irrational model value: declined *)
  (match
     ask yices
       (r [ "x" ] "(and (= (* x x) 2.0) (> x 0.0))")
       (r [ "x" ] "(< x 1.0)")
   with
  | I.Declined ->
      check "irrational value: declined" true;
      printf "  irrational value: declined\n%!"
  | I.Interpolant itp ->
      printf "  irrational value: answered %s\n%!" (Formula.str_of itp);
      (* if Z3 ever finds another route, an answer must still be sound *)
      check "irrational value: sound if answered"
        (is_interpolant
           (r [ "x" ] "(and (= (* x x) 2.0) (> x 0.0))")
           (r [ "x" ] "(< x 1.0)") itp)
  | I.No_interpolant -> check "irrational value: not 'none'" false);
  (* a satisfiable pair: no interpolant *)
  (match ask yices (r [ "x" ] "(> x 0.0)") (r [ "x" ] "(< x 1.0)") with
  | I.No_interpolant -> check "satisfiable pair: none" true
  | _ -> check "satisfiable pair: none" false);
  (* nonlinear integers: sound when answered *)
  (let i = formula T_int.SInt in
   let a = i [ "x" ] "(>= x 2)"
   and b = i [ "x"; "y" ] "(and (<= (* x x) 3) (= y x))" in
   match ask yices a b with
   | I.Interpolant itp ->
       check "integer pair: sound" (is_interpolant a b itp);
       printf "  integer pair: %s\n%!" (Formula.str_of itp)
   | I.Declined -> printf "  integer pair: declined\n%!"
   | I.No_interpolant -> check "integer pair: not 'none'" false);
  printf "DONE %d failures of %d checks\n" !fails !checks;
  exit (if !fails = 0 then 0 else 1)
