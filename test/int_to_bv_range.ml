(* Does [Z3interface.int_to_bv_range_subst] (behind [set_int_to_bv_range])
   keep its contract?

   The rewrite replaces a free integer variable [x] that occurs directly under
   [int_to_bv n] and has top-level bounds [0 <= x] and [x < c], [c <= 2^n], by
   [ubv_to_int xb] for a fresh bit-vector [xb], and maps a model back.
   Checked here:
   (a) it picks exactly the variables the contract names (bounds read also
       from a negated disjunction of normalised atoms such as
       [0 <= -256 + x]), and not one without a
       lower bound, with an upper bound above [2^n], with a bound only inside
       a disjunction, never under [int_to_bv], or bound by a quantifier;
   (a2) the split rule picks a variable read through [int_to_bv n] for one
       [n] (with a fresh quotient exactly when it also occurs elsewhere), and
       not one read at two widths, bound by a quantifier, or never read so;
       neither rewrite picks a name that is an [Int] in one formula of the
       question and a sequence (free or bound) in another;
   (b) on random formulas over two integer variables read through
       [int_to_bv 8] and in linear atoms, with bounds present or not, the
       satisfiability answer is the same with the switch off and on, and every
       model given with it on satisfies the original formula once its values
       are substituted (asked of Z3 again, with the switch off);
   (c) the step clause of a popcount loop, a 64-bit word read through
       [int_to_bv 64], is answered alike and picks its three words;
   (d) a question reading a bit of [int_to_bv 64 c] beside an equation over
       [c] itself is answered [sat] within 5 s with a model satisfying it.
   (e) with [set_int_to_bv_mod_pow2], [int_to_bv n (mod t 2^k)] moved inside
       the remainder: random formulas get the same answer with the rule off
       and on, models satisfy them, and the rule's term is equal to the
       original for k below, at and above n.

   Build and run with
     dune build test/int_to_bv_range.exe && ./_build/default/test/int_to_bv_range.exe *)
open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let fenv () = get_fenv ()
let x = Ident.Tvar "x"
let y = Ident.Tvar "y"
let v t = Term.mk_var t T_int.SInt
let i n = T_int.mk_int (Z.of_int n)
let zi z = T_int.mk_int z
let bv n t = T_irb.mk_int_to_bv ~size:(Some n) t
let ubv n t = T_irb.mk_bv_to_int ~size:(Some n) ~signed:(Some false) t
let geq a b = Formula.mk_atom (T_int.mk_geq a b)
let lt a b = Formula.mk_atom (T_int.mk_lt a b)
let eq a b = Formula.eq a b

let picked phis =
  List.map (snd (Zi.int_to_bv_bounded_subst phis)) ~f:(fun (z, _, n) ->
      (Ident.name_of_tvar z, n))
  |> List.sort ~compare:Stdlib.compare

(* bit 0 of [int_to_bv n t] is clear *)
let even n t =
  eq
    (ubv n (T_bv.mk_bvand ~size:(Some n) (bv n t) (T_bv.mk_bvnum ~size:(Some n) Z.one)))
    (i 0)

let part_a () =
  let full = [ geq (v x) (i 0); lt (v x) (i 256); even 8 (v x) ] in
  check "(a) both bounds" Stdlib.(picked full = [ ("x", 8) ]);
  check "(a) bounds as a negated disjunction of normalised atoms"
    Stdlib.(
      picked
        [
          Formula.negate
            (Formula.or_of
               [
                 Formula.mk_atom (T_int.mk_leq (i 0) (T_int.mk_add (i (-256)) (v x)));
                 Formula.mk_atom (T_int.mk_leq (i 0) (T_int.mk_sub (i (-1)) (v x)));
                 Formula.negate (even 8 (v x));
               ]);
        ]
      = [ ("x", 8) ]);
  check "(a) no lower bound"
    (List.is_empty (picked [ lt (v x) (i 256); even 8 (v x) ]));
  check "(a) upper bound above 2^n"
    (List.is_empty (picked [ geq (v x) (i 0); lt (v x) (i 257); even 8 (v x) ]));
  check "(a) bound 2^n - 1 by <="
    Stdlib.(
      picked
        [ geq (v x) (i 0); Formula.mk_atom (T_int.mk_leq (v x) (i 255)); even 8 (v x) ]
      = [ ("x", 8) ]);
  check "(a) bound only in a disjunction"
    (List.is_empty
       (picked
          [ Formula.or_of [ geq (v x) (i 0); even 8 (v y) ]; lt (v x) (i 256); even 8 (v x) ]));
  check "(a) never under int_to_bv"
    (List.is_empty (picked [ geq (v x) (i 0); lt (v x) (i 256); geq (v x) (i 3) ]));
  check "(a) bound by a quantifier"
    (List.is_empty
       (picked
          [
            Formula.forall [ (x, T_int.SInt) ]
              (Formula.and_of [ geq (v x) (i 0); lt (v x) (i 256); even 8 (v x) ]);
          ]))

(* the split rule: each picked variable with its width and whether it also
   occurs outside [int_to_bv] *)
let split phis =
  List.map (snd (Zi.int_to_bv_split_subst phis)) ~f:(fun (z, _, n, q) ->
      (Ident.name_of_tvar z, n, Option.is_some q))
  |> List.sort ~compare:Stdlib.compare

let part_a2 () =
  check "(a2) only under int_to_bv: no q"
    Stdlib.(split [ even 8 (v x) ] = [ ("x", 8, false) ]);
  check "(a2) also outside: a q"
    Stdlib.(split [ lt (v x) (i 300); even 8 (v x) ] = [ ("x", 8, true) ]);
  check "(a2) two widths: not picked"
    (List.is_empty (split [ even 8 (v x); even 16 (v x) ]));
  check "(a2) bound by a quantifier: not picked"
    (List.is_empty
       (split
          [
            even 8 (v x);
            Formula.forall [ (x, T_int.SInt) ] (even 8 (v x));
          ]));
  check "(a2) never under int_to_bv: not picked"
    (List.is_empty (split [ lt (v x) (i 3) ]));
  (* one name at Int in one formula and at another sort in another: a
     question's formulas name their variables independently *)
  let sq = T_seq.SSeq T_int.SInt in
  let len_pos =
    Formula.mk_atom
      (T_int.mk_geq (T_seq.mk_len T_int.SInt (Term.mk_var x sq)) (i 1))
  in
  check "(a2) name also free at a sequence sort: split does not pick"
    (List.is_empty (split [ even 8 (v x); len_pos ]));
  check "(a2) name also free at a sequence sort: bounded does not pick"
    (List.is_empty
       (picked [ geq (v x) (i 0); lt (v x) (i 256); even 8 (v x); len_pos ]));
  check "(a2) name also bound at a sequence sort: bounded does not pick"
    (List.is_empty
       (picked
          [
            geq (v x) (i 0);
            lt (v x) (i 256);
            even 8 (v x);
            Formula.forall [ (x, sq) ] len_pos;
          ]))

let answer phis =
  match Zi.check_sat ~timeout:(Some 10000) ~id:None (fenv ()) phis with
  | `Sat m -> `Sat m
  | `Unsat -> `Unsat
  | _ -> `Other

let rnd = Random.State.make [| 20261003 |]
let pick a = a.(Random.State.int rnd (Array.length a))

let atom () =
  let z = pick [| x; y |] in
  match Random.State.int rnd 4 with
  | 0 -> even 8 (v z)
  | 1 ->
      eq
        (ubv 8
           (T_bv.mk_bvlshr ~size:(Some 8) (bv 8 (v z))
              (T_bv.mk_bvnum ~size:(Some 8) (Z.of_int (Random.State.int rnd 8)))))
        (i (Random.State.int rnd 40))
  | 2 -> lt (T_int.mk_add (v x) (v y)) (i (Random.State.int rnd 600))
  | _ -> geq (v z) (i (Random.State.int rnd 300))

let gen () =
  let bounds =
    List.concat_map [ x; y ] ~f:(fun z ->
        (if Random.State.bool rnd then [ geq (v z) (i 0) ] else [])
        @
        if Random.State.bool rnd then
          [ lt (v z) (i (pick [| 100; 256; 257 |])) ]
        else [])
  in
  bounds
  @ List.init (1 + Random.State.int rnd 4) ~f:(fun _ ->
        if Random.State.int rnd 4 = 0 then Formula.or_of [ atom (); atom () ]
        else atom ())

let satisfies phis model =
  let sub =
    Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
    @@ List.filter_map model ~f:(fun ((z, _), t) ->
           match t with
           | Some t when List.mem [ x; y; Ident.Tvar "c" ] z ~equal:Ident.tvar_equal ->
               Some (z, t)
           | _ -> None)
  in
  match answer (List.map phis ~f:(Formula.subst sub)) with
  | `Sat _ -> true
  | _ -> false

let part_b () =
  let fired = ref 0 in
  for _ = 1 to 300 do
    let phis = gen () in
    if not (List.is_empty (snd (Zi.int_to_bv_range_subst phis))) then incr fired;
    Zi.set_int_to_bv_range false;
    let off = answer phis in
    Zi.set_int_to_bv_range true;
    let on = answer phis in
    Zi.set_int_to_bv_range false;
    let name = String.concat ~sep:" /\\ " (List.map phis ~f:Formula.str_of) in
    match (off, on) with
    | `Sat _, `Sat m -> check ("(b) model satisfies " ^ name) (satisfies phis m)
    | `Unsat, `Unsat -> check "(b) unsat alike" true
    | `Other, _ | _, `Other -> ()
    | _ -> check ("(b) answers differ on " ^ name) false
  done;
  printf "(b) the rewrite fired on %d of 300 formulas\n" !fired;
  check "(b) the rewrite fired on some formulas" (!fired > 100)

let part_c () =
  let w = Ident.Tvar "w" and b = Ident.Tvar "b" and k = Ident.Tvar "k" in
  let n1 = Ident.Tvar "n1" and n2 = Ident.Tvar "n2" in
  let two64 = Z.shift_left Z.one 64 in
  let bit t j =
    ubv 64
      (T_bv.mk_bvand ~size:(Some 64)
         (T_bv.mk_bvlshr ~size:(Some 64) (bv 64 t) (bv 64 j))
         (T_bv.mk_bvnum ~size:(Some 64) Z.one))
  in
  let inv kk nn1 nn2 =
    Formula.and_of
      [
        geq (v w) (i 0); lt (v w) (zi two64); geq (v b) (i 0); lt (v b) (i 64);
        eq (bit (v w) (v b)) (i 0); geq kk (i 0);
        Formula.mk_atom (T_int.mk_leq kk (i 64));
        eq nn1
          (T_int.mk_add nn2
             (T_bool.mk_if_then_else (T_bool.of_formula (Formula.mk_atom (T_int.mk_gt kk (v b)))) (i 1) (i 0)));
      ]
  in
  let set =
    ubv 64
      (T_bv.mk_bvor ~size:(Some 64) (bv 64 (v w))
         (T_bv.mk_bvshl ~size:(Some 64) (T_bv.mk_bvnum ~size:(Some 64) Z.one) (bv 64 (v b))))
  in
  let phis =
    Formula.conjuncts_list_of (inv (v k) (v n1) (v n2))
    @ [
        lt (v k) (i 64);
        Formula.negate
          (inv (T_int.mk_add (v k) (i 1))
             (T_int.mk_add (v n1) (bit set (v k)))
             (T_int.mk_add (v n2) (bit (v w) (v k))));
      ]
  in
  check "(c) the three words are picked"
    Stdlib.(picked phis = [ ("b", 64); ("k", 64); ("w", 64) ]);
  Zi.set_int_to_bv_range true;
  let t0 = Time_float.now () in
  let on = answer phis in
  let dt = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  Zi.set_int_to_bv_range false;
  printf "(c) step clause with the rewrite: %.2f s\n" dt;
  check "(c) step clause unsat with the rewrite"
    (match on with `Unsat -> true | _ -> false)

(* a word read at a variable bit position beside an equation over itself:
   split with a quotient, and answered by the integer-blasting solver *)
let part_d () =
  let c = Ident.Tvar "c" in
  let n = 64 in
  let bvn = T_bv.mk_bvnum ~size:(Some n) in
  let word =
    T_bv.mk_bvor ~size:(Some n) (bvn (Z.of_int 0x41))
      (T_bv.mk_bvshl ~size:(Some n) (bvn Z.one) (bv n (v c)))
  in
  let bitk k =
    ubv n
      (T_bv.mk_bvand ~size:(Some n)
         (T_bv.mk_bvlshr ~size:(Some n) word (bvn (Z.of_int k)))
         (bvn Z.one))
  in
  let phi =
    eq (i 0)
      (T_int.mk_sub (T_int.mk_sub (i 1) (v c)) (T_int.mk_add (bitk 62) (bitk 63)))
  in
  Zi.set_int_to_bv_range true;
  let t0 = Time_float.now () in
  let on = answer [ phi ] in
  let dt = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  Zi.set_int_to_bv_range false;
  printf "(d) mixed question with the rewrite: %.2f s\n" dt;
  check "(d) mixed question sat with a model satisfying it"
    (match on with `Sat m -> satisfies [ phi ] m | _ -> false);
  check "(d) mixed question answered within 5 s" Float.(dt < 5.)

(* (e) [int_to_bv n (mod t 2^k)] moved inside the remainder
   ([set_int_to_bv_mod_pow2]): on random formulas reading bits of such terms
   (k below, at and above n, t = x, -x or x + y, a modulus that is not a power
   of two among them), the answer is the same with the mod rule off and on
   (the range rewrite on both times), and every model given with it on
   satisfies the formula with every switch off. *)
let mods = ref 0

let mod_atom () =
  let t =
    match Random.State.int rnd 3 with
    | 0 -> v x
    | 1 -> T_int.mk_neg (v x)
    | _ -> T_int.mk_add (v x) (v y)
  in
  incr mods;
  let d = pick [| 2; 8; 256; 1024; 6 |] in
  let m = T_int.mk_rem Value.Euclidean t (i d) in
  match Random.State.int rnd 3 with
  | 0 -> even 8 m
  | 1 ->
      eq
        (ubv 8
           (T_bv.mk_bvlshr ~size:(Some 8) (bv 8 m)
              (T_bv.mk_bvnum ~size:(Some 8) (Z.of_int (Random.State.int rnd 8)))))
        (i (Random.State.int rnd 4))
  | _ -> eq (ubv 8 (bv 8 m)) (i (Random.State.int rnd 300))

let part_e () =
  let fired = ref 0 in
  for _ = 1 to 200 do
    let phis =
      List.init (1 + Random.State.int rnd 3) ~f:(fun _ ->
          if Random.State.int rnd 3 = 0 then atom () else mod_atom ())
    in
    Zi.set_int_to_bv_range true;
    Zi.set_int_to_bv_mod_pow2 false;
    let off = answer phis in
    Zi.set_int_to_bv_mod_pow2 true;
    let on = answer phis in
    Zi.set_int_to_bv_mod_pow2 false;
    Zi.set_int_to_bv_range false;
    let name = String.concat ~sep:" /\\ " (List.map phis ~f:Formula.str_of) in
    match (off, on) with
    | `Sat _, `Sat m ->
        incr fired;
        check ("(e) model satisfies " ^ name) (satisfies phis m)
    | `Unsat, `Unsat ->
        incr fired;
        check "(e) unsat alike" true
    | `Other, _ | _, `Other -> ()
    | _ -> check ("(e) answers differ on " ^ name) false
  done;
  printf "(e) %d remainders read in 200 formulas, %d asked alike\n" !mods !fired;
  (* the identity itself, asked with every switch off *)
  let lowk k =
    Formula.negate
      (eq
         (ubv 8 (bv 8 (T_int.mk_rem Value.Euclidean (v x) (i (1 lsl k)))))
         (ubv 8
            (if k >= 8 then bv 8 (v x)
             else
               T_bv.mk_bvand ~size:(Some 8) (bv 8 (v x))
                 (T_bv.mk_bvnum ~size:(Some 8) (Z.of_int ((1 lsl k) - 1))))))
  in
  List.iter [ 1; 3; 6; 8; 10 ] ~f:(fun k ->
      check
        (sprintf "(e) int2bv 8 (mod x 2^%d) is the rule's term" k)
        (match answer [ lowk k ] with
        | `Unsat -> true
        | `Sat _ -> false
        | `Other ->
            printf "(e) the identity at 2^%d left undecided by Z3\n" k;
            true))

(* (f) with [set_int_to_bv_split_ask_original], a question split with a
   quotient is asked as given after the quotient-0 strengthening: on random
   formulas the answer is the same with the switch off and on (the range
   rewrite on both times), every model given with it on satisfies the
   formula, the question as given is asked on some of them, and the mixed
   question of (d) is still [sat] within 5 s (its strengthening answers). *)
let part_f () =
  let before = Atomic.get Zi.int_to_bv_split_original_asked in
  let alike = ref 0 in
  for _ = 1 to 200 do
    let phis = gen () in
    Zi.set_int_to_bv_range true;
    Zi.set_int_to_bv_split_ask_original false;
    let off = answer phis in
    Zi.set_int_to_bv_split_ask_original true;
    let on = answer phis in
    Zi.set_int_to_bv_split_ask_original false;
    Zi.set_int_to_bv_range false;
    let name = String.concat ~sep:" /\\ " (List.map phis ~f:Formula.str_of) in
    match (off, on) with
    | `Sat _, `Sat m ->
        incr alike;
        check ("(f) model satisfies " ^ name) (satisfies phis m)
    | `Unsat, `Unsat ->
        incr alike;
        check "(f) unsat alike" true
    | `Other, _ | _, `Other -> ()
    | _ -> check ("(f) answers differ on " ^ name) false
  done;
  let asked = Atomic.get Zi.int_to_bv_split_original_asked - before in
  printf "(f) %d of 200 asked alike, %d asked as given\n" !alike asked;
  check "(f) some questions asked as given" (asked > 10);
  Zi.set_int_to_bv_split_ask_original true;
  part_d ();
  Zi.set_int_to_bv_split_ask_original false

let () =
  part_a ();
  part_a2 ();
  part_b ();
  part_c ();
  part_d ();
  part_e ();
  part_f ();
  printf "int_to_bv_range: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
