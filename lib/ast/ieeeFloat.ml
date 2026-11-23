(* IEEE 754 binary floating-point formats as the SMT-LIB FloatingPoint theory
   has them (C. Brain, C. Tinelli, P. Ruemmer, T. Wahl, "An Automatable Formal
   Semantics for IEEE-754 Floating-Point Arithmetic", ARITH 2015; the SMT-LIB
   standard's FloatingPoint theory): the data the term languages attach to their
   floating-point symbols -- a format, a rounding mode, which operation,
   conversion, comparison or classification -- and exact conversions between a
   value's bit pattern and a rational.

   Nothing here knows about terms.  The functions are pure and total on the
   inputs their contracts name.

   A format [{ eb; sb }] is SMT-LIB's [(_ FloatingPoint eb sb)]: [eb] exponent
   bits and [sb] significand bits counting the hidden bit, so binary32 is
   [{ eb = 8; sb = 24 }].  A bit pattern is a non-negative [Z.t] below
   [2^(eb+sb)]: the sign bit, then the [eb] biased-exponent bits, then the
   [sb - 1] trailing significand bits, as IEEE 754-2019 § 3.4 lays them out.

   SMT-LIB has one NaN per format (its NaN carries no payload and no sign), and
   so do the term languages: a literal is kept by a bit pattern, and every
   pattern of a NaN is stored as [canonical_nan] ([normalize]).  A bit pattern
   is therefore a faithful key for a literal's value, with [+0] and [-0]
   distinct, as the theory has them. *)
open Core

(** Rounding modes, SMT-LIB's five *)
type rm = RNE | RNA | RTP | RTN | RTZ [@@deriving eq, ord]

type fmt = { eb : int; sb : int } [@@deriving eq, ord]

(** Operations whose arguments and result are all of one format.  The rounding
    mode is part of the symbol (an operation that rounds carries it), never a
    term: no reading of C or LLVM IR in scope rounds by a mode computed at run
    time. *)
type op =
  | Neg
  | Abs
  | Add of rm
  | Sub of rm
  | Mul of rm
  | Div of rm
  | Fma of rm
  | Sqrt of rm
  | Rem
  | RoundToIntegral of rm
  | Min
  | Max
[@@deriving eq, ord]

(** Conversions, each with the formats and widths of both sides *)
type conv =
  | ToFP of fmt * fmt * rm  (** from one format to another *)
  | OfReal of fmt * rm  (** a real, rounded *)
  | OfSBV of int * fmt * rm  (** a signed bit-vector of the given width *)
  | OfUBV of int * fmt * rm  (** an unsigned bit-vector of the given width *)
  | OfBits of fmt
      (** reinterpretation of a bit-vector of width [eb + sb] as a pattern:
          SMT-LIB's [((_ to_fp eb sb) b)] for a single bit-vector argument;
          every NaN pattern denotes the one NaN *)
  | ToReal of fmt  (** the exact value; unspecified on infinities and NaN *)
  | ToRealOrZero of fmt
      (** the exact value of a finite float, 0 of NaN and of the infinities:
          [fp.to_real] under its guard, total and fixed by the theory.  Not an
          SMT-LIB symbol (it is encoded as that [ite]); the templates use it,
          so that a candidate solution does not depend on how a model reads
          [fp.to_real] where SMT-LIB leaves it open *)
  | ToBitsOrZero of fmt
      (** the bit pattern of a non-NaN float, as a bit-vector of width
          [eb + sb], and 0 of NaN: total and fixed by the theory (a non-NaN
          value has exactly one pattern).  Not an SMT-LIB symbol (encoded
          with Z3's [fp.to_ieee_bv] under the NaN test); it is the ranking
          vocabulary of the templates: on the positive non-NaN floats the
          pattern, read as an unsigned integer, orders as the value does
          (IEEE 754-2019, 3.4) *)
  | ToSBV of fmt * int * rm
      (** rounded to an integer, as a signed bit-vector of the given width;
          unspecified when the rounded value does not fit, or on infinities
          and NaN *)
  | ToUBV of fmt * int * rm  (** as [ToSBV], unsigned *)
[@@deriving eq, ord]

(** Comparisons in the IEEE sense: every one is false when an argument is NaN,
    and [Eq] is [fp.eq] ([+0] equals [-0], NaN equals nothing), unlike the
    structural equality [=] of the term language *)
type cmp = Leq | Lt | Geq | Gt | Eq [@@deriving eq, ord]

type cls =
  | IsNaN
  | IsInfinite
  | IsZero
  | IsNormal
  | IsSubnormal
  | IsNegative
  | IsPositive
[@@deriving eq, ord]

let binary32 = { eb = 8; sb = 24 }
let binary64 = { eb = 11; sb = 53 }

(** [width f] is the bit-vector width of a pattern of [f] *)
let width f = f.eb + f.sb

(** [valid_fmt f] is SMT-LIB's condition on a format: [eb > 1], [sb > 1] *)
let valid_fmt f = f.eb > 1 && f.sb > 1

let bias f = (1 lsl (f.eb - 1)) - 1
let arity_of_op = function
  | Neg | Abs | Sqrt _ | RoundToIntegral _ -> 1
  | Add _ | Sub _ | Mul _ | Div _ | Rem | Min | Max -> 2
  | Fma _ -> 3

(** [true] for the operations whose result SMT-LIB leaves open on some
    arguments: [fp.min]/[fp.max] of [+0] and [-0] (either zero may be
    returned) *)
let op_underspecified = function Min | Max -> true | _ -> false

(** [true] for the conversions whose result SMT-LIB leaves open on some
    arguments (see [conv]) *)
let conv_underspecified = function
  | ToReal _ | ToSBV _ | ToUBV _ -> true
  | ToFP _ | OfReal _ | OfSBV _ | OfUBV _ | OfBits _ | ToRealOrZero _
  | ToBitsOrZero _ ->
      false

let str_of_rm = function
  | RNE -> "RNE"
  | RNA -> "RNA"
  | RTP -> "RTP"
  | RTN -> "RTN"
  | RTZ -> "RTZ"

(** SMT-LIB's short and long names of the five rounding modes *)
let rm_of_string = function
  | "RNE" | "roundNearestTiesToEven" -> Some RNE
  | "RNA" | "roundNearestTiesToAway" -> Some RNA
  | "RTP" | "roundTowardPositive" -> Some RTP
  | "RTN" | "roundTowardNegative" -> Some RTN
  | "RTZ" | "roundTowardZero" -> Some RTZ
  | _ -> None

(** [str_of_fmt f] is [float32]/[float64] for the two binary formats C uses,
    [fp<eb>_<sb>] otherwise; [fmt_of_string] reads it back *)
let str_of_fmt f =
  if equal_fmt f binary32 then "float32"
  else if equal_fmt f binary64 then "float64"
  else sprintf "fp%d_%d" f.eb f.sb

let fmt_of_string = function
  | "float32" -> Some binary32
  | "float64" -> Some binary64
  | s -> (
      match String.chop_prefix s ~prefix:"fp" with
      | None -> None
      | Some rest -> (
          match String.split rest ~on:'_' with
          | [ e; s ] -> (
              let int x = Option.try_with (fun () -> Int.of_string x) in
              match (int e, int s) with
              | Some eb, Some sb when valid_fmt { eb; sb } -> Some { eb; sb }
              | _ -> None)
          | _ -> None))

let str_of_op = function
  | Neg -> "neg"
  | Abs -> "abs"
  | Add rm -> "add_" ^ str_of_rm rm
  | Sub rm -> "sub_" ^ str_of_rm rm
  | Mul rm -> "mul_" ^ str_of_rm rm
  | Div rm -> "div_" ^ str_of_rm rm
  | Fma rm -> "fma_" ^ str_of_rm rm
  | Sqrt rm -> "sqrt_" ^ str_of_rm rm
  | Rem -> "rem"
  | RoundToIntegral rm -> "roundToIntegral_" ^ str_of_rm rm
  | Min -> "min"
  | Max -> "max"

let str_of_cmp = function
  | Leq -> "leq"
  | Lt -> "lt"
  | Geq -> "geq"
  | Gt -> "gt"
  | Eq -> "eq"

let str_of_cls = function
  | IsNaN -> "isNaN"
  | IsInfinite -> "isInfinite"
  | IsZero -> "isZero"
  | IsNormal -> "isNormal"
  | IsSubnormal -> "isSubnormal"
  | IsNegative -> "isNegative"
  | IsPositive -> "isPositive"

let cls_of_string = function
  | "isNaN" -> Some IsNaN
  | "isInfinite" -> Some IsInfinite
  | "isZero" -> Some IsZero
  | "isNormal" -> Some IsNormal
  | "isSubnormal" -> Some IsSubnormal
  | "isNegative" -> Some IsNegative
  | "isPositive" -> Some IsPositive
  | _ -> None

(** The spellings of the symbols in the term printers of both term languages:
    each names the operation, its rounding mode and its format(s), so that no
    two symbols print alike.  A literal is its format and its bit pattern in
    hexadecimal, zero-padded to the pattern's width. *)

let str_of_literal f bits =
  let hex = Z.format "%x" bits in
  let digits = (width f + 3) / 4 in
  sprintf "%s:0x%s%s" (str_of_fmt f)
    (String.make (Int.max 0 (digits - String.length hex)) '0')
    hex

let str_of_op_sym op f = sprintf "fp.%s:%s" (str_of_op op) (str_of_fmt f)

let str_of_conv_sym = function
  | ToFP (f1, f2, rm) ->
      sprintf "fp.to_fp_%s:%s->%s" (str_of_rm rm) (str_of_fmt f1)
        (str_of_fmt f2)
  | OfReal (f, rm) -> sprintf "fp.of_real_%s:%s" (str_of_rm rm) (str_of_fmt f)
  | OfSBV (w, f, rm) ->
      sprintf "fp.of_sbv%d_%s:%s" w (str_of_rm rm) (str_of_fmt f)
  | OfUBV (w, f, rm) ->
      sprintf "fp.of_ubv%d_%s:%s" w (str_of_rm rm) (str_of_fmt f)
  | OfBits f -> sprintf "fp.of_bits:%s" (str_of_fmt f)
  | ToReal f -> sprintf "fp.to_real:%s" (str_of_fmt f)
  | ToRealOrZero f -> sprintf "fp.to_real_or_zero:%s" (str_of_fmt f)
  | ToBitsOrZero f -> sprintf "fp.to_bits_or_zero:%s" (str_of_fmt f)
  | ToSBV (f, w, rm) ->
      sprintf "fp.to_sbv%d_%s:%s" w (str_of_rm rm) (str_of_fmt f)
  | ToUBV (f, w, rm) ->
      sprintf "fp.to_ubv%d_%s:%s" w (str_of_rm rm) (str_of_fmt f)

let str_of_cmp_sym c f = sprintf "fp.%s:%s" (str_of_cmp c) (str_of_fmt f)
let str_of_cls_sym c f = sprintf "fp.%s:%s" (str_of_cls c) (str_of_fmt f)

(** The argument formats-or-sorts of a conversion, abstractly: [`FP f],
    [`Real] or [`BV w] for its argument and its result *)
let conv_sides = function
  | ToFP (f1, f2, _) -> (`FP f1, `FP f2)
  | OfReal (f, _) -> (`Real, `FP f)
  | OfSBV (w, f, _) | OfUBV (w, f, _) -> (`BV w, `FP f)
  | OfBits f -> (`BV (width f), `FP f)
  | ToReal f | ToRealOrZero f -> (`FP f, `Real)
  | ToBitsOrZero f -> (`FP f, `BV (width f))
  | ToSBV (f, w, _) | ToUBV (f, w, _) -> (`FP f, `BV w)

(** {2 Bit patterns} *)

let pow2 n = Z.shift_left Z.one n
let mask n = Z.pred (pow2 n)

(** [compose f ~neg ~bexp ~frac] is the pattern with that sign, biased
    exponent and trailing significand.  Assumes [0 <= bexp < 2^eb] and
    [0 <= frac < 2^(sb-1)]. *)
let compose f ~neg ~bexp ~frac =
  let p = f.sb - 1 in
  Z.logor
    (if neg then pow2 (f.eb + p) else Z.zero)
    (Z.logor (Z.shift_left (Z.of_int bexp) p) frac)

(** The sign, biased exponent and trailing significand of a pattern of [f] *)
let split f bits =
  let p = f.sb - 1 in
  ( Z.testbit bits (f.eb + p),
    Z.to_int (Z.extract bits p f.eb),
    Z.extract bits 0 p )

let canonical_nan f =
  compose f ~neg:false ~bexp:((1 lsl f.eb) - 1) ~frac:(pow2 (f.sb - 2))

let zero f ~neg = compose f ~neg ~bexp:0 ~frac:Z.zero
let infinity f ~neg = compose f ~neg ~bexp:((1 lsl f.eb) - 1) ~frac:Z.zero

let is_nan f bits =
  let _, bexp, frac = split f bits in
  bexp = (1 lsl f.eb) - 1 && not (Z.equal frac Z.zero)

(** [normalize f bits] is [bits] reduced below [2^(eb+sb)], with every NaN
    pattern replaced by [canonical_nan f]: the one spelling of a literal *)
let normalize f bits =
  let bits = Z.logand bits (mask (width f)) in
  if is_nan f bits then canonical_nan f else bits

(** A value of the theory: the one NaN, a signed infinity, a signed zero, or a
    non-zero finite rational *)
type value = NaN | Inf of bool | Zero of bool | Finite of Q.t

(** [decode f bits] is the value a pattern denotes (IEEE 754-2019 § 3.4).
    Total on patterns below [2^(eb+sb)]. *)
let decode f bits =
  let neg, bexp, frac = split f bits in
  let p = f.sb - 1 in
  let signed q = if neg then Q.neg q else q in
  let scale m e =
    if e >= 0 then Q.of_bigint (Z.shift_left m e)
    else Q.make m (pow2 (-e))
  in
  if bexp = (1 lsl f.eb) - 1 then
    if Z.equal frac Z.zero then Inf neg else NaN
  else if bexp = 0 then
    if Z.equal frac Z.zero then Zero neg
    else Finite (signed @@ scale frac (1 - bias f - p))
  else Finite (signed @@ scale (Z.add frac (pow2 p)) (bexp - bias f - p))

let largest_finite f ~neg =
  compose f ~neg ~bexp:((1 lsl f.eb) - 2) ~frac:(mask (f.sb - 1))

(** [round f rm q] is the pattern of the value of [f] that rounding the
    rational [q] by [rm] gives (IEEE 754-2019 § 4.3; overflow per § 7.4: to
    infinity for RNE and RNA, to the largest finite value for RTZ, and by the
    direction for RTP and RTN).  A rational rounding to zero keeps its sign, and
    [q = 0] gives [+0].  Exact: computed over the rationals, never through a
    machine float. *)
let round f rm q =
  if Q.equal q Q.zero then zero f ~neg:false
  else
    let neg = Q.sign q < 0 in
    let a = Q.abs q in
    let p = f.sb - 1 in
    let qpow2 e =
      if e >= 0 then Q.of_bigint (pow2 e) else Q.make Z.one (pow2 (-e))
    in
    (* 2^e <= a < 2^(e+1): the estimate from the bit lengths is e or e + 1 *)
    let e0 = Z.numbits (Q.num a) - Z.numbits (Q.den a) in
    let e = if Q.lt a (qpow2 e0) then e0 - 1 else e0 in
    let emin = 1 - bias f in
    let e = Int.max e emin in
    let scaled = Q.div a (qpow2 (e - p)) in
    let m = Z.fdiv (Q.num scaled) (Q.den scaled) in
    let r = Q.sub scaled (Q.of_bigint m) in
    let half = Q.make Z.one (Z.of_int 2) in
    let up =
      match rm with
      | RNE -> Q.gt r half || (Q.equal r half && Z.is_odd m)
      | RNA -> Q.geq r half
      | RTZ -> false
      | RTP -> (not neg) && Q.sign r > 0
      | RTN -> neg && Q.sign r > 0
    in
    let m = if up then Z.succ m else m in
    let m, e = if Z.equal m (pow2 (p + 1)) then (Z.shift_right m 1, e + 1) else (m, e) in
    if e > bias f then
      let to_inf =
        match rm with
        | RNE | RNA -> true
        | RTZ -> false
        | RTP -> not neg
        | RTN -> neg
      in
      if to_inf then infinity f ~neg else largest_finite f ~neg
    else if Z.lt m (pow2 p) then
      (* only at [e = emin]: a subnormal or zero *)
      compose f ~neg ~bexp:0 ~frac:m
    else compose f ~neg ~bexp:(e + bias f) ~frac:(Z.sub m (pow2 p))

(** The pattern of an OCaml (binary64) float, exactly *)
let bits_of_float64 x = Z.logand (Z.of_int64 (Int64.bits_of_float x)) (mask 64)

let float64_of_bits b =
  let b = Z.logand b (mask 64) in
  Int64.float_of_bits
    (if Z.testbit b 63 then Z.to_int64 (Z.sub b (pow2 64)) else Z.to_int64 b)

(** [float_of_bits f b] is the binary64 float with the value of [b] when [f]
    is binary32 or binary64 (every binary32 value is a binary64 value);
    [None] for other formats *)
let float_of_bits f b =
  if equal_fmt f binary64 then Some (float64_of_bits b)
  else if equal_fmt f binary32 then
    Some
      (match decode f b with
      | NaN -> Float.nan
      | Inf neg -> if neg then Float.neg_infinity else Float.infinity
      | Zero neg -> if neg then -0.0 else 0.0
      | Finite q -> Q.to_float q (* exact: a binary32 value is a binary64 value *))
  else None

(** [bits_of_float f x] is the pattern of [x] rounded to [f] by RNE, for
    [f] binary32 or binary64; [None] otherwise.  Exact (rounded from the
    rational value of [x]). *)
let bits_of_float f x =
  if equal_fmt f binary64 then Some (normalize f (bits_of_float64 x))
  else if equal_fmt f binary32 then
    Some
      (if Float.is_nan x then canonical_nan f
       else if Float.is_inf x then infinity f ~neg:Float.(x < 0.0)
       else if Float.(x = 0.0) then zero f ~neg:(Stdlib.Float.sign_bit x)
       else round f RNE (Q.of_float x))
  else None

(** {2 Folding}

    Exact evaluation of an operation on literals, for the evaluator.  Only
    binary32, binary64 and x86's extended format ([x87_extended]) are folded,
    and an operation that rounds is folded only under RNE; every other case
    answers [None] and the term stays as it is.  Each result is computed over the rationals and rounded by [round], so
    it is IEEE 754's correctly rounded result whatever rounding mode the
    process's own floating-point unit is in.  A result SMT-LIB leaves open
    ([fp.to_real] of an infinity or NaN, [fp.to_sbv]/[fp.to_ubv] out of range,
    [fp.min]/[fp.max] of two zeros of opposite signs) is never folded. *)

(* x86's extended format, LLVM's [x86_fp80]: the same values as SMT-LIB's
   [(_ FloatingPoint 15 64)] (64-bit precision, exponents -16382 to 16383,
   subnormals); only its encoding in memory, with an explicit integer bit,
   differs, and folding works on SMT-LIB's patterns *)
let x87_extended = { eb = 15; sb = 64 }

let foldable_fmt f =
  equal_fmt f binary32 || equal_fmt f binary64 || equal_fmt f x87_extended

let sign_of = function
  | NaN -> false
  | Inf n | Zero n -> n
  | Finite q -> Q.sign q < 0

(* the order of the non-NaN values, the zeros equal *)
let compare_values a b =
  let key = function
    | Inf true -> (-1, Q.zero)
    | Inf false -> (1, Q.zero)
    | Zero _ -> (0, Q.zero)
    | Finite q -> (0, q)
    | NaN -> assert false
  in
  let (ka, qa), (kb, qb) = (key a, key b) in
  if ka <> kb then Int.compare ka kb else Q.compare qa qb

(** [fold_op op f args]: the pattern of [op] over the literal patterns [args],
    or [None] when it is not folded (see above).  Folds [Neg], [Abs], and
    [Add], [Sub], [Mul], [Div] under RNE, with IEEE 754's special cases:
    NaN in gives NaN, [inf - inf], [0 * inf], [0 / 0], [inf / inf] give NaN,
    an exact zero sum is [+0] unless both operands are [-0], and a product or
    quotient has the exclusive-or of the signs. *)
let fold_op op f args =
  if (not (foldable_fmt f)) || List.length args <> arity_of_op op then None
  else
    let vs = List.map args ~f:(decode f) in
    let nan = Some (canonical_nan f) in
    let rnd q = Some (round f RNE q) in
    let zero_ neg = Some (zero f ~neg) in
    let inf_ neg = Some (infinity f ~neg) in
    let is_nan_v = function NaN -> true | _ -> false in
    let neg_v = function
      | NaN -> NaN
      | Inf n -> Inf (not n)
      | Zero n -> Zero (not n)
      | Finite q -> Finite (Q.neg q)
    in
    let add x y =
      match (x, y) with
      | Inf a, Inf b -> if Bool.equal a b then inf_ a else nan
      | Inf a, _ | _, Inf a -> inf_ a
      | Zero a, Zero b -> zero_ (a && b)
      | Zero _, Finite q | Finite q, Zero _ -> rnd q
      | Finite p, Finite q ->
          let s = Q.add p q in
          if Q.equal s Q.zero then zero_ false else rnd s
      | _ -> nan
    in
    match (op, vs, args) with
    | (Neg | Abs), [ NaN ], _ -> nan
    | Neg, [ _ ], [ b ] -> Some (Z.logxor b (pow2 (width f - 1)))
    | Abs, [ _ ], [ b ] -> Some (Z.logand b (mask (width f - 1)))
    | _, vs, _ when List.exists vs ~f:is_nan_v -> (
        match op with
        | Add RNE | Sub RNE | Mul RNE | Div RNE -> nan
        | _ -> None)
    | Add RNE, [ x; y ], _ -> add x y
    | Sub RNE, [ x; y ], _ -> add x (neg_v y)
    | Mul RNE, [ x; y ], _ -> (
        let neg = Bool.(sign_of x <> sign_of y) in
        match (x, y) with
        | Inf _, Zero _ | Zero _, Inf _ -> nan
        | Inf _, _ | _, Inf _ -> inf_ neg
        | Zero _, _ | _, Zero _ -> zero_ neg
        | Finite p, Finite q -> rnd (Q.mul p q)
        | _ -> None)
    | Div RNE, [ x; y ], _ -> (
        let neg = Bool.(sign_of x <> sign_of y) in
        match (x, y) with
        | Inf _, Inf _ | Zero _, Zero _ -> nan
        | Inf _, _ -> inf_ neg
        | _, Inf _ | Zero _, _ -> zero_ neg
        | Finite _, Zero _ -> inf_ neg
        | Finite p, Finite q -> rnd (Q.div p q)
        | _ -> None)
    | _ -> None

(** [fold_cmp c f a b]: the comparison of two literal patterns; false when
    either is NaN *)
let fold_cmp c f a b =
  if not (foldable_fmt f) then None
  else
    match (decode f a, decode f b) with
    | NaN, _ | _, NaN -> Some false
    | x, y ->
        let k = compare_values x y in
        Some
          (match c with
          | Leq -> k <= 0
          | Lt -> k < 0
          | Geq -> k >= 0
          | Gt -> k > 0
          | Eq -> k = 0)

(** [fold_cls c f b]: the classification of a literal pattern *)
let fold_cls c f b =
  if not (foldable_fmt f) then None
  else
    let v = decode f b in
    let _, bexp, _ = split f b in
    Some
      (match (c, v) with
      | IsNaN, NaN -> true
      | IsNaN, _ -> false
      | IsInfinite, Inf _ -> true
      | IsInfinite, _ -> false
      | IsZero, Zero _ -> true
      | IsZero, _ -> false
      | IsNormal, Finite _ -> bexp <> 0
      | IsNormal, _ -> false
      | IsSubnormal, Finite _ -> bexp = 0
      | IsSubnormal, _ -> false
      | IsNegative, NaN | IsPositive, NaN -> false
      | IsNegative, x -> sign_of x
      | IsPositive, x -> not (sign_of x))

(** [round_to_integer_rne q]: the integer nearest [q], ties to even *)
let round_to_integer_rne q =
  let n = Z.fdiv (Q.num q) (Q.den q) in
  let r = Q.sub q (Q.of_bigint n) in
  let half = Q.make Z.one (Z.of_int 2) in
  if Q.gt r half || (Q.equal r half && Z.is_odd n) then Z.succ n else n

(** [fold_conv c arg]: a conversion of a literal; the argument and the result
    are [`FP bits], [`Real q] or [`BV bits] (a bit-vector by its unsigned
    pattern).  [None] where not folded, including every result SMT-LIB leaves
    open. *)
let fold_conv c arg =
  match (c, arg) with
  | ToReal f, `FP b when foldable_fmt f -> (
      match decode f b with
      | Finite q -> Some (`Real q)
      | Zero _ -> Some (`Real Q.zero)
      | NaN | Inf _ -> None)
  | ToRealOrZero f, `FP b when foldable_fmt f -> (
      match decode f b with
      | Finite q -> Some (`Real q)
      | Zero _ | NaN | Inf _ -> Some (`Real Q.zero))
  | ToBitsOrZero f, `FP b when foldable_fmt f ->
      Some (`BV (if is_nan f b then Z.zero else b))
  | OfReal (f, RNE), `Real q when foldable_fmt f -> Some (`FP (round f RNE q))
  | ToFP (f1, f2, RNE), `FP b when foldable_fmt f1 && foldable_fmt f2 ->
      Some
        (`FP
           (match decode f1 b with
           | NaN -> canonical_nan f2
           | Inf n -> infinity f2 ~neg:n
           | Zero n -> zero f2 ~neg:n
           | Finite q -> round f2 RNE q))
  | OfUBV (_, f, RNE), `BV b when foldable_fmt f ->
      Some (`FP (round f RNE (Q.of_bigint b)))
  | OfSBV (w, f, RNE), `BV b when foldable_fmt f ->
      let n = if Z.testbit b (w - 1) then Z.sub b (pow2 w) else b in
      Some (`FP (round f RNE (Q.of_bigint n)))
  | OfBits f, `BV b when foldable_fmt f -> Some (`FP (normalize f b))
  | (ToSBV (f, w, RNE) | ToUBV (f, w, RNE)), `FP b when foldable_fmt f -> (
      let signed = match c with ToSBV _ -> true | _ -> false in
      let fits n =
        if signed then Z.geq n (Z.neg (pow2 (w - 1))) && Z.lt n (pow2 (w - 1))
        else Z.geq n Z.zero && Z.lt n (pow2 w)
      in
      let as_bv n = Z.logand n (mask w) in
      match decode f b with
      | Zero _ -> Some (`BV Z.zero)
      | Finite q ->
          let n = round_to_integer_rne q in
          if fits n then Some (`BV (as_bv n)) else None
      | NaN | Inf _ -> None)
  | _ -> None
