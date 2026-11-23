(* Does the exact folding of [IeeeFloat] give, on the x86 extended format
   ({eb = 15; sb = 64}, LLVM's x86_fp80 read as SMT-LIB's FloatingPoint 15 64),
   the result Z3 computes for the same literals?

   For random patterns, weighted towards the exponent's ends (zero,
   subnormals, the largest finite values, the infinities and NaN) and towards
   operands whose results round, overflow or underflow, it checks against
   Z3's simplifier:
     (a) [fold_op] of fp.add, fp.sub, fp.mul, fp.div under RNE, fp.neg and
         fp.abs: the same value (any NaN for a NaN);
     (b) [fold_cmp] of fp.lt, fp.leq, fp.eq and [fold_cls] of the six
         classes;
     (c) [fold_conv] between binary64 and the extended format both ways, from
         a 64-bit signed bit-vector, and to a 64-bit signed bit-vector where
         the fold answers (it declines out of range, where SMT-LIB leaves the
         result open).
   A fold that declines ([None]) counts as a violation in (a), (b) and in the
   conversions other than the one to a bit-vector.  Exits 1 on any violation.
     dune build test/fp_fold_x87.exe && ./_build/default/test/fp_fold_x87.exe *)
open Core
open Ast

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    if !bad <= 20 then print_endline ("VIOLATION " ^ name))

let x87 = { IeeeFloat.eb = 15; sb = 64 }
let f64 = IeeeFloat.binary64
let ctx = Z3.mk_context []
let rne = Z3.FloatingPoint.RoundingMode.mk_rne ctx
let sort_of (f : IeeeFloat.fmt) = Z3.FloatingPoint.mk_sort ctx f.eb f.sb
let bvnum w z = Z3.BitVector.mk_numeral ctx (Z.to_string z) w

(* the Z3 literal of a pattern of [f] *)
let z3_of (f : IeeeFloat.fmt) bits =
  let p = f.sb - 1 in
  Z3.FloatingPoint.mk_fp ctx
    (bvnum 1 (Z.extract bits (f.eb + p) 1))
    (bvnum f.eb (Z.extract bits p f.eb))
    (bvnum p (Z.extract bits 0 p))

let simp e = Z3.Expr.simplify e None

let z3_bool e =
  match Z3.Boolean.get_bool_value (simp e) with
  | Z3enums.L_TRUE -> true
  | Z3enums.L_FALSE -> false
  | Z3enums.L_UNDEF -> failwith ("not a constant: " ^ Z3.Expr.to_string e)

let z3_bv e = Z.of_string (Z3.BitVector.numeral_to_string (simp e))

(* the pattern Z3 computes for [e] of format [f]: the canonical NaN for any
   NaN, so that it compares with the fold's *)
let z3_bits (f : IeeeFloat.fmt) e =
  if z3_bool (Z3.FloatingPoint.mk_is_nan ctx e) then IeeeFloat.canonical_nan f
  else z3_bv (Z3.FloatingPoint.mk_to_ieee_bv ctx e)

let rand_bits = Random.State.make [| 20261117 |]

let random_z w =
  let rec go acc k =
    if k <= 0 then acc
    else
      go
        (Z.logor (Z.shift_left acc 30)
           (Z.of_int (Random.State.int rand_bits (1 lsl 30))))
        (k - 30)
  in
  Z.extract (go Z.zero w) 0 w

(* a pattern of [f], its biased exponent drawn near the ends or near the
   middle, or uniformly *)
let random_pattern (f : IeeeFloat.fmt) =
  let p = f.sb - 1 in
  let top = (1 lsl f.eb) - 1 in
  let bexp =
    match Random.State.int rand_bits 8 with
    | 0 -> 0
    | 1 -> top
    | 2 -> Random.State.int rand_bits 3
    | 3 -> top - 1 - Random.State.int rand_bits 3
    | 4 | 5 -> IeeeFloat.bias f - 70 + Random.State.int rand_bits 140
    | _ -> Random.State.int rand_bits (top + 1)
  in
  let frac =
    match Random.State.int rand_bits 6 with
    | 0 -> Z.zero
    | 1 -> Z.pred (Z.shift_left Z.one p)
    | 2 -> Z.shift_left Z.one (Random.State.int rand_bits p)
    | _ -> random_z p
  in
  IeeeFloat.compose f ~neg:(Random.State.bool rand_bits) ~bexp ~frac

let show (f : IeeeFloat.fmt) b = Z.format "%x" b ^ "/" ^ IeeeFloat.str_of_fmt f

let () =
  let n = 3000 in
  let ops =
    [
      ("add", IeeeFloat.Add RNE, fun a b -> Z3.FloatingPoint.mk_add ctx rne a b);
      ("sub", IeeeFloat.Sub RNE, fun a b -> Z3.FloatingPoint.mk_sub ctx rne a b);
      ("mul", IeeeFloat.Mul RNE, fun a b -> Z3.FloatingPoint.mk_mul ctx rne a b);
      ("div", IeeeFloat.Div RNE, fun a b -> Z3.FloatingPoint.mk_div ctx rne a b);
    ]
  in
  for _ = 1 to n do
    let a = random_pattern x87 and b = random_pattern x87 in
    let za = z3_of x87 a and zb = z3_of x87 b in
    List.iter ops ~f:(fun (name, op, mk) ->
        let name = sprintf "%s %s %s" name (show x87 a) (show x87 b) in
        match IeeeFloat.fold_op op x87 [ a; b ] with
        | None -> check (name ^ ": not folded") false
        | Some r ->
            check name
              (Z.equal (IeeeFloat.normalize x87 r) (z3_bits x87 (mk za zb))));
    (match IeeeFloat.fold_op Neg x87 [ a ] with
    | Some r ->
        check
          ("neg " ^ show x87 a)
          (Z.equal
             (IeeeFloat.normalize x87 r)
             (z3_bits x87 (Z3.FloatingPoint.mk_neg ctx za)))
    | None -> check "neg: not folded" false);
    (match IeeeFloat.fold_op Abs x87 [ a ] with
    | Some r ->
        check
          ("abs " ^ show x87 a)
          (Z.equal
             (IeeeFloat.normalize x87 r)
             (z3_bits x87 (Z3.FloatingPoint.mk_abs ctx za)))
    | None -> check "abs: not folded" false);
    List.iter
      [
        ("lt", IeeeFloat.Lt, Z3.FloatingPoint.mk_lt);
        ("leq", IeeeFloat.Leq, Z3.FloatingPoint.mk_leq);
        ("eq", IeeeFloat.Eq, Z3.FloatingPoint.mk_eq);
      ]
      ~f:(fun (name, c, mk) ->
        match IeeeFloat.fold_cmp c x87 a b with
        | Some v ->
            check
              (sprintf "%s %s %s" name (show x87 a) (show x87 b))
              (Bool.equal v (z3_bool (mk ctx za zb)))
        | None -> check (name ^ ": not folded") false);
    List.iter
      [
        ("isNaN", IeeeFloat.IsNaN, Z3.FloatingPoint.mk_is_nan);
        ("isInfinite", IeeeFloat.IsInfinite, Z3.FloatingPoint.mk_is_infinite);
        ("isZero", IeeeFloat.IsZero, Z3.FloatingPoint.mk_is_zero);
        ("isNormal", IeeeFloat.IsNormal, Z3.FloatingPoint.mk_is_normal);
        ("isSubnormal", IeeeFloat.IsSubnormal, Z3.FloatingPoint.mk_is_subnormal);
        ("isNegative", IeeeFloat.IsNegative, Z3.FloatingPoint.mk_is_negative);
      ]
      ~f:(fun (name, c, mk) ->
        match IeeeFloat.fold_cls c x87 a with
        | Some v ->
            check
              (sprintf "%s %s" name (show x87 a))
              (Bool.equal v (z3_bool (mk ctx za)))
        | None -> check (name ^ ": not folded") false);
    (* to and from binary64 *)
    (match IeeeFloat.fold_conv (ToFP (x87, f64, RNE)) (`FP a) with
    | Some (`FP r) ->
        check
          ("x87->f64 " ^ show x87 a)
          (Z.equal
             (IeeeFloat.normalize f64 r)
             (z3_bits f64
                (Z3.FloatingPoint.mk_to_fp_float ctx rne za (sort_of f64))))
    | _ -> check "x87->f64: not folded" false);
    let d = random_pattern f64 in
    (match IeeeFloat.fold_conv (ToFP (f64, x87, RNE)) (`FP d) with
    | Some (`FP r) ->
        check
          ("f64->x87 " ^ show f64 d)
          (Z.equal
             (IeeeFloat.normalize x87 r)
             (z3_bits x87
                (Z3.FloatingPoint.mk_to_fp_float ctx rne (z3_of f64 d)
                   (sort_of x87))))
    | _ -> check "f64->x87: not folded" false);
    (* from and to a 64-bit signed bit-vector *)
    let i = random_z 64 in
    (match IeeeFloat.fold_conv (OfSBV (64, x87, RNE)) (`BV i) with
    | Some (`FP r) ->
        check
          ("sbv64->x87 " ^ Z.format "%x" i)
          (Z.equal
             (IeeeFloat.normalize x87 r)
             (z3_bits x87
                (Z3.FloatingPoint.mk_to_fp_signed ctx rne (bvnum 64 i)
                   (sort_of x87))))
    | _ -> check "sbv64->x87: not folded" false);
    match IeeeFloat.fold_conv (ToSBV (x87, 64, RNE)) (`FP a) with
    | Some (`BV r) ->
        check
          ("x87->sbv64 " ^ show x87 a)
          (Z.equal r (z3_bv (Z3.FloatingPoint.mk_to_sbv ctx rne za 64)))
    | Some _ -> check "x87->sbv64: not a bit-vector" false
    | None -> ()
  done;
  printf "DONE %d failures of %d checks\n" !bad (!ok + !bad);
  if !bad > 0 then exit 1
