(* Does CoAR's cvc5 back end ([Cvc5.Cvc5Smt], [Cvc5.Cvc5Validity]) read cvc5's
   answers exactly, and does the [Cvc5_itp] interpolation leaf give
   interpolants, and only interpolants?

   - Exact model values: [x * x = 2, x > 0] must come back as the root of
     [x^2 - 2] in an interval inside [(1, 2)] containing exactly that root
     (checked by the sign change of the polynomial at the two ends and by its
     derivative keeping one sign between them), a cubic root likewise, a
     rational and a negative integer as such.
   - Interpolants: the nonlinear and linear real pairs of the Yices leaf's
     test, asked through [Interpolant.binary] with [phi1 = A] and
     [phi2 = not B]; every answer checked here by Z3 ([A => I] valid,
     [I /\ B] unsatisfiable, the free variables of [I] shared).  A pair cvc5
     reports no interpolant for is acceptable only as declined (cvc5's search
     is not complete), never as a wrong answer.
   - A satisfiable pair, where the leaf must answer that no interpolant
     exists.
   - Validity ([Cvc5Validity.valid_within], the PCSat path, unchanged by its
     move): a valid formula proved, an invalid one not.
   - The checks can fail: [true] for a satisfiable [B] fails them.
   Prints "SKIP" and passes when cvc5 is absent.  Ends with
   "DONE <failures> failures of <checks> checks"; exit status 1 iff a check
   failed.  Build and run with
     dune build test/cvc5_backend.exe && ./_build/default/test/cvc5_backend.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module I = Interpolation.Interpolant
module C = Cvc5.Cvc5Smt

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

let formula sort names text =
  let uni_senv =
    Map.Poly.of_alist_exn (List.map names ~f:(fun n -> (Ident.Tvar n, sort)))
  in
  Typeinf.typeinf_formula ~print:(fun _ -> ()) ~default:(Some sort)
  @@ Formula.and_of @@ fst
  @@ SMT.Smtlib2.from_string ~print:(fun _ -> ()) ~inline:false ~uni_senv
  @@ sprintf "(assert %s)" text

let r = formula T_real.SReal
let ms = 10000

let ask leaf a b =
  I.binary ~leaves:[ leaf ]
    ~solve_chc:(fun ~bpvs:_ _ -> failwith "no CHC solver in this test")
    ~qelim:Fn.id (shared a b) a (Formula.mk_neg b)

(* the value at [q] of the polynomial with coefficients [cs] *)
let qpow q k = Q.make (Z.pow (Q.num q) k) (Z.pow (Q.den q) k)

let eval cs q =
  Array.foldi cs ~init:Q.zero ~f:(fun k acc c -> Q.add acc (Q.mul c (qpow q k)))

let deriv cs =
  Array.init
    (Int.max 1 (Array.length cs - 1))
    ~f:(fun k ->
      if k + 1 < Array.length cs then Q.mul (Q.of_int (k + 1)) cs.(k + 1)
      else Q.zero)

(* one root in (lo, hi): the polynomial changes sign at the ends and its
   derivative's roots are not inside -- checked crudely by the derivative's
   sign at both ends and the midpoint agreeing (enough for the small cases
   here, which all have a derivative of constant sign near the root) *)
let isolates cs lo hi =
  let sgn q = Q.sign q in
  let d = deriv cs in
  let mid = Q.div (Q.add lo hi) (Q.of_int 2) in
  sgn (eval cs lo) * sgn (eval cs hi) < 0
  && sgn (eval d lo) = sgn (eval d hi)
  && sgn (eval d lo) = sgn (eval d mid)
  && sgn (eval d lo) <> 0

let algebraic_case name text ~var ~expect_coeffs ~inside =
  let x = Ident.Tvar var in
  match C.check_sat ~ms ~report:[ (x, T_real.SReal) ] (r [ var ] text) with
  | `Sat [ (_, C.Algebraic { coeffs; lo; hi }) ] ->
      let lo_in, hi_in = inside in
      check (name ^ ": polynomial") (Array.equal Q.equal coeffs expect_coeffs);
      check (name ^ ": interval inside") Q.(lo >= lo_in && hi <= hi_in);
      check (name ^ ": isolating") (isolates coeffs lo hi);
      printf "  %s: root of [%s] in (%s, %s)\n%!" name
        (String.concat ~sep:"; "
           (Array.to_list (Array.map coeffs ~f:Q.to_string)))
        (Q.to_string lo) (Q.to_string hi)
  | `Sat _ -> check (name ^ ": an algebraic value") false
  | `Unsat -> check (name ^ ": sat") false
  | `Unknown why ->
      printf "  %s: unknown (%s)\n%!" name why;
      check (name ^ ": answered") false

let must_answer_or_decline name a b =
  match ask (I.Cvc5_itp ms) a b with
  | I.Interpolant itp ->
      check (name ^ ": interpolant") (is_interpolant a b itp);
      printf "  %s: %s\n%!" name (Formula.str_of itp)
  | I.No_interpolant -> check (name ^ ": not 'none'") false
  | I.Declined -> printf "  %s: declined\n%!" name

let must_answer name a b =
  match ask (I.Cvc5_itp ms) a b with
  | I.Interpolant itp ->
      check (name ^ ": interpolant") (is_interpolant a b itp);
      printf "  %s: %s\n%!" name (Formula.str_of itp)
  | I.No_interpolant -> check (name ^ ": answered, not 'none'") false
  | I.Declined -> check (name ^ ": answered, not declined") false

let () =
  if not (C.available ()) then (
    print_endline "SKIP: no cvc5 in the working directory or on the PATH";
    print_endline "DONE 0 failures of 0 checks";
    exit 0);
  check "a non-interpolant is rejected"
    (not
       (is_interpolant (r [ "x" ] "(> x 0.0)") (r [ "x" ] "(< x 1.0)")
          (Formula.mk_true ())));
  (* exact values *)
  algebraic_case "square root of 2" "(and (= (* x x) 2.0) (> x 0.0))" ~var:"x"
    ~expect_coeffs:[| Q.of_int (-2); Q.zero; Q.one |]
    ~inside:(Q.one, Q.of_int 2);
  algebraic_case "cube root of -3" "(= (* x x x) (- 3.0))" ~var:"x"
    ~expect_coeffs:[| Q.of_int 3; Q.zero; Q.zero; Q.one |]
    ~inside:(Q.of_int (-2), Q.of_int (-1));
  (match
     C.check_sat ~ms
       ~report:[ (Ident.Tvar "y", T_real.SReal) ]
       (r [ "y" ] "(= (* 3.0 y) 1.0)")
   with
  | `Sat [ (_, C.Rational q) ] -> check "one third" (Q.equal q (Q.of_ints 1 3))
  | _ -> check "one third: a rational" false);
  (match
     C.check_sat ~ms
       ~report:[ (Ident.Tvar "n", T_int.SInt) ]
       (formula T_int.SInt [ "n" ] "(and (= (* n n) 49) (< n 0))")
   with
  | `Sat [ (_, C.Integer z) ] -> check "minus seven" (Z.equal z (Z.of_int (-7)))
  | _ -> check "minus seven: an integer" false);
  (match C.check_sat ~ms ~report:[] (r [ "x" ] "(and (> x 1.0) (< x 0.0))") with
  | `Unsat -> check "unsat" true
  | _ -> check "unsat" false);
  (* interpolants: nonlinear real pairs *)
  must_answer "parabola strip / half-line"
    (r [ "u"; "x" ] "(and (> (* u u) (+ x 1.0)) (< u 1.0) (> u (- 1.0)))")
    (r [ "x" ] "(>= x 0.0)");
  must_answer_or_decline "disc / half-plane"
    (r [ "x"; "y" ] "(< (+ (* x x) (* y y)) 1.0)")
    (r [ "x"; "z" ] "(and (> x 2.0) (= z x))");
  must_answer_or_decline "above parabola / below axis"
    (r [ "x"; "y" ] "(>= y (+ (* x x) 1.0))")
    (r [ "y"; "z" ] "(and (<= y 0.0) (= z (* y y)))");
  must_answer_or_decline "two discs"
    (r [ "x"; "y" ] "(<= (+ (* x x) (* y y)) 1.0)")
    (r [ "x"; "y" ] "(<= (+ (* (- x 3.0) (- x 3.0)) (* y y)) 1.0)");
  (* linear real pairs *)
  must_answer "chain"
    (r [ "x"; "y"; "a" ] "(and (<= x y) (<= y a) (<= a 0.0))")
    (r [ "x"; "b" ] "(and (>= x b) (>= b 1.0))");
  must_answer_or_decline "wedge"
    (r [ "x"; "y" ] "(and (<= (+ x y) 1.0) (<= (- x y) 0.0))")
    (r [ "x"; "y" ] "(and (>= x 1.0) (<= y 0.0))");
  (* a satisfiable pair: no interpolant *)
  (match
     ask (I.Cvc5_itp ms) (r [ "x" ] "(> x 0.0)") (r [ "x" ] "(< x 1.0)")
   with
  | I.No_interpolant -> check "satisfiable pair: none" true
  | _ -> check "satisfiable pair: none" false);
  (* validity through the moved PCSat path *)
  let v phi = Cvc5.Cvc5Validity.valid_within ~ms ~id:None (get_fenv ()) phi in
  check "valid: x*x >= 0" (v (r [ "x" ] "(>= (* x x) 0.0)"));
  check "invalid: x > 0 not proved" (not (v (r [ "x" ] "(> x 0.0)")));
  printf "DONE %d failures of %d checks\n" !fails !checks;
  exit (if !fails = 0 then 0 else 1)
