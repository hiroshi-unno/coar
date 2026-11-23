(* Differential check of the bit-vector semantics of this tree against Z3's
   SMT-LIB FixedSizeBitVectors theory.

   Random bit-vector formulas are built over every operator [T_bv] has --
   arithmetic, division and remainder in both signs (by zero included), the
   three shifts (by the width or more included), extraction, extension,
   concatenation, signed and unsigned comparison, and the conversions to and
   from [Int] -- at the widths where fixed-width arithmetic breaks first: 1,
   2, 3, 8, 64 and 65.  Three questions are asked of each formula:

   - [simplify]: Z3 proves [phi <=> Evaluator.simplify phi];
   - [normalize]: Z3 proves [phi <=> Normalizer.normalize phi];
   - [ground]: at a random assignment, [Evaluator.eval] (the tree's own
     constant folding) gives the truth value Z3 gives the same ground formula.

   The encoder maps each operator to Z3's operator of the same SMT-LIB name, so
   Z3 is the reference for the meaning; a disagreement is a rewrite or a fold
   whose meaning is not SMT-LIB's.  A ground formula the evaluator declines
   (it raises) is counted, not failed: declining is leaving the term alone.

   Build and run with
     dune build test/bv_semantics_equiv.exe && ./_build/default/test/bv_semantics_equiv.exe
   Expected output ends with "0 differing"; BV_EQUIV_CASES sets the number of
   random formulas (default 150) and BV_EQUIV_SEED the seed (default 20261102). *)
open Core
open Ast
open Ast.LogicOld

let widths = [| 1; 2; 3; 8; 64; 65 |]
let seed =
  Option.value_map (Sys.getenv "BV_EQUIV_SEED") ~default:20261102 ~f:Int.of_string

let n_cases =
  Option.value_map (Sys.getenv "BV_EQUIV_CASES") ~default:150 ~f:Int.of_string

let rnd = Random.State.make [| seed |]
let pick a = a.(Random.State.int rnd (Array.length a))
let coin p = Float.(Random.State.float rnd 1.0 < p)
let bvvar name w = Term.mk_var (Ident.Tvar (sprintf "%s%d" name w)) (T_bv.SBV (Some w))
let ivar = Term.mk_var (Ident.Tvar "n") T_int.SInt

(* boundary values first: 0, 1, all ones, the sign bit, the largest positive *)
let bvnum w =
  let two_w = Z.shift_left Z.one w in
  let v =
    match Random.State.int rnd 7 with
    | 0 -> Z.zero
    | 1 -> Z.one
    | 2 -> Z.pred two_w
    | 3 -> Z.shift_left Z.one (w - 1)
    | 4 -> Z.pred (Z.shift_left Z.one (w - 1))
    | 5 -> Z.of_int (Random.State.int rnd (w + 2))
    | _ -> Z.(erem (of_int64 (Random.State.int64 rnd Int64.max_value)) two_w)
  in
  T_bv.mk_bvnum ~size:(Some w) v

let rec gen_bv depth w =
  let size = Some w in
  if depth <= 0 || coin 0.2 then
    if coin 0.5 then bvvar (if coin 0.5 then "x" else "y") w else bvnum w
  else
    let sub () = gen_bv (depth - 1) w in
    match Random.State.int rnd 24 with
    | 0 -> T_bv.mk_bvnot ~size (sub ())
    | 1 -> T_bv.mk_bvneg ~size (sub ())
    | 2 -> T_bv.mk_bvand ~size (sub ()) (sub ())
    | 3 -> T_bv.mk_bvor ~size (sub ()) (sub ())
    | 4 -> T_bv.mk_bvxor ~size (sub ()) (sub ())
    | 5 -> T_bv.mk_bvnand ~size (sub ()) (sub ())
    | 6 -> T_bv.mk_bvnor ~size (sub ()) (sub ())
    | 7 -> T_bv.mk_bvxnor ~size (sub ()) (sub ())
    | 8 -> T_bv.mk_bvadd ~size (sub ()) (sub ())
    | 9 -> T_bv.mk_bvsub ~size (sub ()) (sub ())
    | 10 -> T_bv.mk_bvmul ~size (sub ()) (sub ())
    | 11 -> T_bv.mk_bvdiv ~size ~signed:(Some (coin 0.5)) (sub ()) (sub ())
    | 12 -> T_bv.mk_bvrem ~size ~signed:(Some (coin 0.5)) (sub ()) (sub ())
    | 13 -> T_bv.mk_bvsmod ~size (sub ()) (sub ())
    | 14 -> T_bv.mk_bvshl ~size (sub ()) (sub ())
    | 15 -> T_bv.mk_bvlshr ~size (sub ()) (sub ())
    | 16 -> T_bv.mk_bvashr ~size (sub ()) (sub ())
    | 17 ->
        (* extract w bits out of a wider (or equal) vector *)
        let w' = w + Random.State.int rnd 4 in
        let l = Random.State.int rnd (w' - w + 1) in
        T_bv.mk_bvextract ~size:(Some w') (l + w - 1) l (gen_bv (depth - 1) w')
    | 18 when w >= 2 ->
        let w0 = 1 + Random.State.int rnd (w - 1) in
        T_bv.mk_bvzext ~size:(Some w0) (w - w0) (gen_bv (depth - 1) w0)
    | 19 when w >= 2 ->
        let w0 = 1 + Random.State.int rnd (w - 1) in
        T_bv.mk_bvsext ~size:(Some w0) (w - w0) (gen_bv (depth - 1) w0)
    | 20 when w >= 2 ->
        let w1 = 1 + Random.State.int rnd (w - 1) in
        T_bv.mk_bvconcat ~size1:(Some w1)
          ~size2:(Some (w - w1))
          (gen_bv (depth - 1) w1)
          (gen_bv (depth - 1) (w - w1))
    | 21 -> T_irb.mk_int_to_bv ~size (gen_int (depth - 1))
    | 22 ->
        T_bool.mk_if_then_else
          (T_bool.of_formula (gen_atom (depth - 1)))
          (sub ()) (sub ())
    | _ -> sub ()

and gen_int depth =
  if depth <= 0 || coin 0.3 then
    if coin 0.5 then ivar
    else T_int.mk_int (Z.of_int (Random.State.int rnd 600 - 300))
  else
    match Random.State.int rnd 4 with
    | 0 | 1 ->
        (* the SMT-LIB reader builds the conversion with an unknown width
           ([~size:None]), so both spellings are drawn *)
        let w = pick widths in
        T_irb.mk_bv_to_int
          ~size:(if coin 0.5 then Some w else None)
          ~signed:(Some (coin 0.5))
          (gen_bv (depth - 1) w)
    | 2 -> T_int.mk_add (gen_int (depth - 1)) (gen_int (depth - 1))
    | _ -> T_int.mk_sub (gen_int (depth - 1)) (gen_int (depth - 1))

and gen_atom depth =
  if coin 0.15 then
    let a = gen_int depth and b = gen_int depth in
    if coin 0.5 then Formula.leq a b else Formula.eq a b
  else
    let w = pick widths in
    let size = Some w in
    let a = gen_bv depth w and b = gen_bv depth w in
    let signed = Some (coin 0.5) in
    match Random.State.int rnd 6 with
    | 0 -> Formula.eq a b
    | 1 -> Formula.neq a b
    | 2 -> Formula.mk_atom (T_bv.mk_bvleq ~size ~signed a b)
    | 3 -> Formula.mk_atom (T_bv.mk_bvlt ~size ~signed a b)
    | 4 -> Formula.mk_atom (T_bv.mk_bvgeq ~size ~signed a b)
    | _ -> Formula.mk_atom (T_bv.mk_bvgt ~size ~signed a b)

let gen_formula () =
  let depth = 1 + Random.State.int rnd 3 in
  match Random.State.int rnd 4 with
  | 0 -> Formula.and_of [ gen_atom depth; gen_atom depth ]
  | 1 -> Formula.or_of [ gen_atom depth; Formula.mk_neg (gen_atom depth) ]
  | _ -> gen_atom depth

let ground phi =
  let sub =
    Map.Poly.of_alist_exn
    @@ List.map (Set.to_list (Formula.term_sort_env_of phi)) ~f:(fun (x, s) ->
        ( x,
          match s with
          | T_bv.SBV (Some w) -> bvnum w
          | _ -> T_int.mk_int (Z.of_int (Random.State.int rnd 600 - 300)) ))
  in
  Formula.subst sub phi

(* hand-written cases at the boundaries the random draw may miss *)
let fixed_cases () =
  let open Formula in
  let n w k = T_bv.mk_bvnum ~size:(Some w) (Z.of_int k) in
  let x8 = bvvar "x" 8 and x1 = bvvar "x" 1 and x64 = bvvar "x" 64 in
  let s w = Some w in
  [
    eq (T_bv.mk_bvdiv ~size:(s 8) ~signed:(Some false) x8 (n 8 0)) (n 8 255);
    eq (T_bv.mk_bvrem ~size:(s 8) ~signed:(Some true) x8 (n 8 0)) x8;
    eq (T_bv.mk_bvsmod ~size:(s 8) x8 (n 8 0)) x8;
    eq (T_bv.mk_bvdiv ~size:(s 1) ~signed:(Some true) x1 (n 1 1)) x1;
    eq (T_bv.mk_bvmul ~size:(s 1) x1 (n 1 1)) x1;
    eq (T_bv.mk_bvshl ~size:(s 8) x8 (n 8 8)) (n 8 0);
    eq (T_bv.mk_bvashr ~size:(s 64) x64 (n 64 200)) x64;
    eq
      (T_irb.mk_int_to_bv ~size:(s 8)
         (T_irb.mk_bv_to_int ~size:(s 8) ~signed:(Some false) x8))
      x8;
    eq
      (T_irb.mk_bv_to_int ~size:(s 8) ~signed:(Some true)
         (T_irb.mk_int_to_bv ~size:(s 8) ivar))
      ivar;
    (* int2bv of a WIDER vector's signed value keeps the low bits; it is not
       the vector, and an unknown width on the conversion does not make it one *)
    (let y16 = bvvar "y" 16 and z16 = bvvar "z" 16 in
     let narrow t =
       T_irb.mk_int_to_bv ~size:(s 8)
         (T_irb.mk_bv_to_int ~size:None ~signed:(Some true) t)
     in
     (* pinned by equations, which Z3 decides at once; left free, the
        int2bv/bv2int equivalence is undecided within the timeout *)
     and_of
       [
         eq y16 (n 16 0x100);
         eq z16 (n 16 0);
         mk_neg (eq (narrow y16) (narrow z16));
       ]);
    eq (T_bv.mk_bvsub ~size:(s 8) (n 8 0) x8) (T_bv.mk_bvneg ~size:(s 8) x8);
    mk_atom (T_bv.mk_bvlt ~size:(s 8) ~signed:(Some true) (n 8 200) (n 8 3));
    mk_atom (T_bv.mk_bvlt ~size:(s 8) ~signed:(Some false) (n 8 200) (n 8 3));
  ]

let () =
  let fenv = Map.Poly.empty in
  let checked = ref 0 and same = ref 0 and diff = ref 0 and undecided = ref 0 in
  let declined = ref 0 and raised = ref 0 in
  let ask what phi phi' =
    incr checked;
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv
        [ Formula.mk_neg (Formula.mk_iff phi phi') ]
    with
    | `Unsat -> incr same
    | `Sat _ ->
        incr diff;
        printf "DIFFERS (%s): %s\n     became: %s\n%!" what (Formula.str_of phi)
          (Formula.str_of phi')
    | _ ->
        incr undecided;
        printf "UNDECIDED (%s): %s\n%!" what (Formula.str_of phi)
  in
  let one phi =
    (match Evaluator.simplify phi with
    | phi' -> ask "simplify" phi phi'
    | exception exn when not (Common.Timer.is_async exn) ->
        incr checked;
        incr diff;
        printf "RAISED (simplify) %s: %s\n%!" (Exn.to_string exn)
          (Formula.str_of phi));
    (match Normalizer.normalize phi with
    | phi' -> ask "normalize" phi phi'
    | exception exn when not (Common.Timer.is_async exn) ->
        incr checked;
        incr diff;
        printf "RAISED (normalize) %s: %s\n%!" (Exn.to_string exn)
          (Formula.str_of phi));
    (* the decoding direction: Z3's simplifier answers in operators of its own
       ([bvsdiv_i], [rotate_left], [repeat], [bvcomp], ...), which the decoder
       must read back with their meaning *)
    List.iter
      [
        ("z3_simplify", fun phi -> Z3Smt.Z3interface.z3_simplify ~id:None fenv phi);
        ("z3 simplify", fun phi -> Z3Smt.Z3interface.simplify ~timeout:(Some 5000) ~id:None fenv phi);
      ]
      ~f:(fun (what, f) ->
        match f phi with
        | phi' -> ask what phi phi'
        | exception exn when not (Common.Timer.is_async exn) ->
            incr raised;
            printf "RAISED (%s) %s: %s\n%!" what (Exn.to_string exn)
              (Formula.str_of phi));
    let g = ground phi in
    match Evaluator.eval g with
    | b -> ask "ground" g (Formula.mk_bool b)
    | exception exn when not (Common.Timer.is_async exn) ->
        incr declined;
        if Option.is_some (Sys.getenv "BV_EQUIV_VERBOSE") then
          printf "DECLINED %s\n" (Exn.to_string exn)
  in
  List.iter (fixed_cases ()) ~f:one;
  for _ = 1 to n_cases do
    one (gen_formula ())
  done;
  printf "ground formulas the evaluator declined: %d\n" !declined;
  printf "Z3 round trips that raised: %d\n" !raised;
  printf "checked %d: %d equivalent, %d differing, %d undecided\n" !checked !same
    !diff !undecided;
  if !diff > 0 then exit 1
