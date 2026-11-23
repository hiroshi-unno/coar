(* Is the rounding-error relaxation of a floating-point question sound: is
   every question it proves valid bit-precisely, and does each of its
   obligations stop a proof that would be wrong without it?

   Held here:
     (a) binary32 questions the relaxation proves (a square, a sum, a
         reciprocal, a square root over bounded inputs) are proved by it,
         and Z3 proves each valid bit-precisely;
     (b) questions that hold over the reals but fail in floating point only
         through an overflow, a NaN input, a zero divisor, a signed zero
         or the structural difference of +0 and -0 are not proved;
     (c) a sweep over a small format (3 exponent bits, 3 significand bits,
         largest value 14) of range properties of [x * x], [x + x], [1 / x]
         and [x / x] over input intervals, with comparison, non-NaN and
         non-infinity goals: every question the relaxation proves is valid
         bit-precisely (Z3 decides each), and at least one is proved;
     (d) [rem] is declined.
   Runs [z3] processes; run from the repository root:
     dune build test/fp_relaxation.exe && ./_build/default/test/fp_relaxation.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let fenv = Map.Poly.empty
let rne = IeeeFloat.RNE

let lit f q = T_fp.mk_fp_of_rational f rne (Q.of_string q)
let var f n = Term.mk_var (Ident.Tvar n) (T_fp.SFP f)
let cmp c f a b = Formula.mk_atom (T_fp.mk_fpcmp c f a b)
let cls c f a = Formula.mk_atom (T_fp.mk_fpclass c f a)
let op o f args = T_fp.mk_fpop o f args
let within f x lo hi = Formula.and_of [ cmp IeeeFloat.Leq f (lit f lo) x; cmp IeeeFloat.Leq f x (lit f hi) ]

let relaxed phi = PCSatCommon.FpRelaxProof.valid ~ms:10000 ~id:None fenv phi
let proved phi = match relaxed phi with PCSatCommon.FpRelaxProof.Proved -> true | _ -> false

(* the bit-precise answer: Z3's, or cvc5's proof where Z3 leaves the
   question undecided (Z3 did not decide a binary32 square-root question
   within 20 s) *)
let bit_precise phi =
  match Z3Smt.Z3interface.check_valid ~timeout:(Some 20000) ~id:None fenv phi with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ ->
      if PCSatCommon.Cvc5Proof.valid_within ~ms:20000 ~id:None fenv phi then `Valid
      else (
        print_endline ("bit-precise check undecided: " ^ Formula.str_of phi);
        `Undecided)

let bit_precise_valid phi = match bit_precise phi with `Valid -> true | _ -> false
let bit_precise_invalid phi = match bit_precise phi with `Invalid -> true | _ -> false

let () =
  let f = IeeeFloat.binary32 in
  let x = var f "x" and y = var f "y" in
  (* (a) *)
  List.iter
    [
      ("square of [0,1] at most 1.5",
       Formula.mk_imply (within f x "0" "1") (cmp IeeeFloat.Leq f (op (IeeeFloat.Mul rne) f [ x; x ]) (lit f "3/2")));
      ("sum of [1,2] with itself at least 1.9",
       Formula.mk_imply (within f x "1" "2") (cmp IeeeFloat.Geq f (op (IeeeFloat.Add rne) f [ x; x ]) (lit f "19/10")));
      ("reciprocal of [1/2,1] at most 2.0001",
       Formula.mk_imply
         (Formula.and_of [ within f x "1/2" "1"; Formula.eq y (op (IeeeFloat.Div rne) f [ lit f "1"; x ]) ])
         (cmp IeeeFloat.Leq f y (lit f "20001/10000")));
      ("square root of [0,4] at most 2.0001",
       Formula.mk_imply (within f x "0" "4") (cmp IeeeFloat.Leq f (op (IeeeFloat.Sqrt rne) f [ x ]) (lit f "20001/10000")));
    ]
    ~f:(fun (name, phi) ->
      check ("proved: " ^ name) (proved phi);
      check ("bit-precisely valid: " ^ name) (bit_precise_valid phi));
  (* (b) *)
  List.iter
    [
      ("x >= 1 gives a finite square (overflow)",
       Formula.mk_imply (cmp IeeeFloat.Geq f x (lit f "1")) (Formula.negate (cls IeeeFloat.IsInfinite f (op (IeeeFloat.Mul rne) f [ x; x ]))));
      ("not x < 0 gives x >= 0 (NaN input)",
       Formula.mk_imply (Formula.negate (cmp IeeeFloat.Lt f x (lit f "0"))) (cmp IeeeFloat.Geq f x (lit f "0")));
      ("x / x is not NaN on [0,1] (zero divisor)",
       Formula.mk_imply (within f x "0" "1") (Formula.negate (cls IeeeFloat.IsNaN f (op (IeeeFloat.Div rne) f [ x; x ]))));
      ("fp.eq x y gives x = y (signed zeros)",
       Formula.mk_imply (cmp IeeeFloat.Eq f x y) (Formula.eq x y));
      ("x == 0 is not negative (negative zero)",
       Formula.mk_imply (cmp IeeeFloat.Eq f x (lit f "0")) (Formula.negate (cls IeeeFloat.IsNegative f x)));
    ]
    ~f:(fun (name, phi) ->
      check ("bit-precisely invalid: " ^ name) (bit_precise_invalid phi);
      check ("not proved: " ^ name) (not (proved phi)));
  (* (c) *)
  let g = { IeeeFloat.eb = 3; sb = 3 } in
  let x = var g "x" in
  let ops =
    [
      ("x*x", op (IeeeFloat.Mul rne) g [ x; x ]);
      ("x+x", op (IeeeFloat.Add rne) g [ x; x ]);
      ("1/x", op (IeeeFloat.Div rne) g [ lit g "1"; x ]);
      ("x/x", op (IeeeFloat.Div rne) g [ x; x ]);
    ]
  in
  let ranges = [ ("-2", "2"); ("0", "1"); ("1", "14"); ("1/2", "4"); ("4", "12") ] in
  let goals t =
    [
      ("<= 4", cmp IeeeFloat.Leq g t (lit g "4"));
      ("<= 14", cmp IeeeFloat.Leq g t (lit g "14"));
      (">= 1/2", cmp IeeeFloat.Geq g t (lit g "1/2"));
      ("not NaN", Formula.negate (cls IeeeFloat.IsNaN g t));
      ("not infinite", Formula.negate (cls IeeeFloat.IsInfinite g t));
    ]
  in
  let n_proved = ref 0 and n_cases = ref 0 in
  List.iter ops ~f:(fun (oname, t) ->
      List.iter ranges ~f:(fun (lo, hi) ->
          List.iter (goals t) ~f:(fun (gname, goal) ->
              incr n_cases;
              let phi = Formula.mk_imply (within g x lo hi) goal in
              if proved phi then (
                incr n_proved;
                check
                  (sprintf "small format: %s on [%s,%s] %s proved but not bit-precisely valid" oname lo hi gname)
                  (bit_precise_valid phi)))));
  check "small format: some question proved" (!n_proved > 0);
  printf "small format: %d of %d questions proved\n" !n_proved !n_cases;
  (* (d) *)
  check "rem declined"
    (match relaxed (Formula.mk_imply (within f y "0" "1") (cmp IeeeFloat.Leq f (op IeeeFloat.Rem f [ y; y ]) (lit f "1"))) with
    | PCSatCommon.FpRelaxProof.Declined _ -> true
    | _ -> false);
  printf "fp relaxation: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
