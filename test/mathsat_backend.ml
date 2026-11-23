(* CoAR's MathSAT back end ([MathSAT.MathsatSmt]) and its interpolation leaf
   ([Interpolant.Mathsat_itp]).

   - Satisfiability round trip: a formula over reals, integers and Booleans is
     printed, decided by MathSAT, and the values read back must be exact and
     satisfy the formula (checked by Z3 after substitution); an unsatisfiable
     formula must be answered [`Unsat].
   - The divisibility predicate of MathSAT's integer interpolants is read
     through [mod]: [((_ divisible 3) (+ x 1))] must read as a formula
     equivalent to [(x + 1) mod 3 = 0].
   - Interpolants through [Interpolant.binary ~leaves:[Mathsat_itp _]]: for a
     pair [A], [B] with [A /\ B] unsatisfiable, every answer [I] is checked
     here by Z3, independently of the leaf's own check ([A => I] valid,
     [I /\ B] unsatisfiable, free variables among those [A] and [B] share).
     Linear real pairs; the integer pair [z = 2x] against [z = 2y + 1], which
     [Farkas_lia] must decline and MathSAT must answer (with a divisibility
     interpolant); a mixed integer/real pair.
   - A satisfiable pair must be answered "no interpolant"; a nonlinear pair,
     which MathSAT refuses to interpolate, must be declined (or, if ever
     answered, soundly).
   - The checks can fail: [true] for a satisfiable [B] fails them.

   Prints "SKIP" and passes when neither [mathsat] nor the OptiMathSAT
   executable is found ([./mathsat], [mathsat] on the PATH,
   [./optimathsat.exe], [optimathsat]).  Ends with
   "DONE <failures> failures of <checks> checks"; exit status 1 iff a check
   failed.  Build and run from the repository root with
     dune build test/mathsat_backend.exe && ./_build/default/test/mathsat_backend.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module I = Interpolation.Interpolant
module M = MathSAT.MathsatSmt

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

(* a formula from SMT-LIB text over the named, sorted variables *)
let formula senv text =
  let uni_senv =
    Map.Poly.of_alist_exn (List.map senv ~f:(fun (n, s) -> (Ident.Tvar n, s)))
  in
  Typeinf.typeinf_formula ~print:(fun _ -> ()) ~default:(Some T_real.SReal)
  @@ Formula.and_of @@ fst
  @@ SMT.Smtlib2.from_string ~print:(fun _ -> ()) ~inline:false ~uni_senv
  @@ sprintf "(assert %s)" text

let r names = formula (List.map names ~f:(fun n -> (n, T_real.SReal)))
let i names = formula (List.map names ~f:(fun n -> (n, T_int.SInt)))

let ask leaf a b =
  I.binary ~leaves:[ leaf ]
    ~solve_chc:(fun ~bpvs:_ _ -> failwith "no CHC solver in this test")
    ~qelim:Fn.id (shared a b) a (Formula.mk_neg b)

let mathsat = I.Mathsat_itp 30000

let must_answer name a b =
  match ask mathsat a b with
  | I.Interpolant itp ->
      check (name ^ ": interpolant") (is_interpolant a b itp);
      printf "  %s: %s\n%!" name (Formula.str_of itp)
  | I.No_interpolant -> check (name ^ ": answered, not 'none'") false
  | I.Declined -> check (name ^ ": answered, not declined") false

let term_of_value = function
  | M.Bool b ->
      T_bool.of_formula (if b then Formula.mk_true () else Formula.mk_false ())
  | M.Integer z -> T_int.mk_int z
  | M.Rational q -> T_real.mk_real q

let () =
  if not (M.available ()) then (
    print_endline "SKIP: no mathsat or optimathsat executable found";
    print_endline "DONE 0 failures of 0 checks";
    exit 0);
  (* the checks themselves can fail *)
  check "a non-interpolant is rejected"
    (not
       (is_interpolant (r [ "x" ] "(> x 0.0)") (r [ "x" ] "(< x 1.0)")
          (Formula.mk_true ())));
  (* satisfiability round trip with exact values *)
  (let senv =
     [
       ("x", T_real.SReal);
       ("y", T_real.SReal);
       ("n", T_int.SInt);
       ("b", T_bool.SBool);
     ]
   in
   let phi =
     formula senv
       "(and (< (* 3.0 x) 1.0) (> x (- 2.0)) (= (* 3.0 y) 1.0) (= n (- 5)) (> \
        (+ x y) (/ 1.0 7.0)) b)"
   in
   let report = List.map senv ~f:(fun (n, s) -> (Ident.Tvar n, s)) in
   match M.check_sat ~wall_s:30 ~report phi with
   | `Sat vals ->
       let sub =
         Map.Poly.of_alist_exn
           (List.map vals ~f:(fun (x, v) -> (x, term_of_value v)))
       in
       check "round trip: every variable valued"
         (List.length vals = List.length report);
       check "round trip: values satisfy the formula"
         (valid (Formula.subst sub phi));
       printf "  round trip: %s\n%!"
         (String.concat ~sep:", "
            (List.map vals ~f:(fun (x, v) ->
                 Ident.name_of_tvar x ^ " = " ^ Term.str_of (term_of_value v))))
   | `Unsat -> check "round trip: sat, not unsat" false
   | `Unknown why -> check ("round trip: sat, not unknown: " ^ why) false);
  (match
     M.check_sat ~wall_s:30 ~report:[]
       (i [ "x"; "y" ] "(and (= (* 2 x) (+ (* 2 y) 1)))")
   with
  | `Unsat -> check "integer parity: unsat" true
  | _ -> check "integer parity: unsat" false);
  (* the divisibility predicate read through mod *)
  (let x = Ident.Tvar "x" in
   let args = [ (x, T_int.SInt) ] in
   let read =
     ExternalSmt.SmtText.read_formula ~args ~rename:Fn.id
       ~back:(Map.Poly.singleton x (Term.mk_var x T_int.SInt))
       (M.rewrite_divisible (Sexp.of_string "((_ divisible 3) (+ x 1))"))
   in
   match read with
   | Ok phi ->
       check "divisible read as mod"
         (valid (Formula.mk_iff phi (i [ "x" ] "(= (mod (+ x 1) 3) 0)")))
   | Error why -> check ("divisible read: " ^ why) false);
  (* linear real pairs *)
  must_answer "chain"
    (r [ "x"; "y"; "a" ] "(and (<= x y) (<= y a) (<= a 0.0))")
    (r [ "x"; "b" ] "(and (>= x b) (>= b 1.0))");
  must_answer "wedge"
    (r [ "x"; "y" ] "(and (<= (+ x y) 1.0) (<= (- x y) 0.0))")
    (r [ "x"; "y" ] "(and (>= x 1.0) (<= y 0.0))");
  must_answer "disjunctive"
    (r [ "x"; "w" ] "(and (< x 0.0) (or (< w 1.0) (> w 3.0)) (= w (+ x 1.0)))")
    (r [ "x"; "z" ] "(and (> x z) (> z 0.0))");
  (* an integer-only separation: Farkas_lia declines, MathSAT answers *)
  (let a = i [ "z"; "x" ] "(= z (* 2 x))"
   and b = i [ "z"; "y" ] "(= z (+ (* 2 y) 1))" in
   (match ask I.Farkas_lia a b with
   | I.Declined -> printf "  parity: Farkas_lia declined\n%!"
   | I.Interpolant itp ->
       check "parity: Farkas_lia sound if answered" (is_interpolant a b itp)
   | I.No_interpolant -> check "parity: Farkas_lia not 'none'" false);
   must_answer "parity" a b);
  (* integers and reals mixed *)
  must_answer "mixed"
    (formula
       [ ("n", T_int.SInt); ("x", T_real.SReal) ]
       "(and (>= n 3) (= x (to_real n)))")
    (formula [ ("x", T_real.SReal) ] "(< x 2.5)");
  (* a satisfiable pair: no interpolant *)
  (match ask mathsat (r [ "x" ] "(> x 0.0)") (r [ "x" ] "(< x 1.0)") with
  | I.No_interpolant -> check "satisfiable pair: none" true
  | _ -> check "satisfiable pair: none" false);
  (* a nonlinear pair: MathSAT refuses, so declined; sound if ever answered *)
  (let a = r [ "x"; "y" ] "(= y (* x x))" and b = r [ "y" ] "(< y 0.0)" in
   match ask mathsat a b with
   | I.Declined -> printf "  nonlinear: declined\n%!"
   | I.Interpolant itp ->
       printf "  nonlinear: answered %s\n%!" (Formula.str_of itp);
       check "nonlinear: sound if answered" (is_interpolant a b itp)
   | I.No_interpolant -> check "nonlinear: not 'none'" false);
  printf "DONE %d failures of %d checks\n" !fails !checks;
  exit (if !fails = 0 then 0 else 1)
