(* Does [Z3interface.implied_factor_equalities] (behind
 * [preprocessor.elimination.questions.rewrites.implied_factor_equalities] and
 * [zero_unknown.rewrites.implied_factor_equalities]) keep its contract?
 *
 *   - its result is equivalent to its input in every model (asked of Z3 as the
 *     validity of the biconditional) on hand-made and random formulas;
 *   - it adds a disjunct [t != u] only for factors of products whose equation
 *     the linear facts force (the bit-set window shape: [64 n - 64 < b <= 64 n]
 *     beside [64 w - 64 < b <= 64 w], also when the second window sits under
 *     an existential the one-point rule removes);
 *   - it returns its input physically when no product or no forced equation
 *     exists (a window of width 65 forces nothing);
 *   - on the bit-set shape, the rewritten question is proved valid within
 *     5 s (the input is the obligation the elimination left undecided).
 *
 * Build and run with
 *   dune build test/factor_eqs.exe && ./_build/default/test/factor_eqs.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let v n = Term.mk_var (Ident.Tvar n) T_int.SInt
let i k = T_int.from_int k
let ( + ) = T_int.mk_add
let ( - ) = T_int.mk_sub
let ( * ) = T_int.mk_mul
let le a b = Formula.mk_atom (T_int.mk_leq a b)
let lt a b = Formula.mk_atom (T_int.mk_lt a b)
let neq a b = Formula.mk_atom (T_bool.mk_neq a b)
let fenv = Map.Poly.empty

let rewrite phi =
  Z3Smt.Z3interface.implied_factor_equalities ~timeout:2000 ~id:None fenv phi

let equivalent phi psi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None fenv
      (Formula.mk_iff phi psi)
  with
  | `Valid -> true
  | _ -> false

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None fenv phi
  with
  | `Valid -> true
  | _ -> false

let added phi psi =
  Int.( - ) (Set.length (Formula.disjuncts_of psi)) (Set.length (Formula.disjuncts_of phi))

(* the bit-set obligation's arithmetic: L = n * t, L < w + w * j, j < t
   (so t > j), b in the window of n and of w, all non-negative; valid *)
let window ?(exists_w = false) () =
  let width = 64 in
  let n = v "n" and w = v "w" and t = v "t" and j = v "j" and b = v "b"
  and l = v "L" in
  let win x y = Formula.or_of [ le y (i width * x - i width); lt (i width * x) y ] in
  let w_win =
    if exists_w then
      let k = Ident.Tvar "k" in
      let kv = Term.mk_var k T_int.SInt in
      (* not (exists k. k = b /\ 64 w - 64 < k <= 64 w) *)
      Formula.mk_neg
        (Formula.exists [ (k, T_int.SInt) ]
           (Formula.and_of
              [ Formula.mk_atom (T_bool.mk_eq kv b);
                lt (i width * w - i width) kv; le kv (i width * w) ]))
    else win w b
  in
  Formula.or_of
    [ neq l (n * t); le (w + (w * j)) l; le t j; win n b; w_win;
      lt n (i 0); lt w (i 0); lt j (i 0); lt t (i 0) ]

let () =
  let phi = window () in
  let psi = rewrite phi in
  check "window: one disjunct added" (added phi psi = 1);
  check "window: equivalent" (equivalent phi psi);
  check "window: rewritten question proved" (valid psi);
  let phi = window ~exists_w:true () in
  let psi = rewrite phi in
  check "window under an existential: a disjunct added" (added phi psi >= 1);
  check "window under an existential: equivalent" (equivalent phi psi);
  let n = v "n" and w = v "w" and b = v "b" in
  let loose =
    Formula.or_of
      [ neq (n * v "t") (w * v "j"); le b (i 64 * n - i 64); lt (i 64 * n) b;
        le b (i 64 * w - i 65); lt (i 64 * w) b ]
  in
  check "a window of width 65: unchanged (physically)"
    (phys_equal (rewrite loose) loose);
  let lin = Formula.or_of [ le (v "a") (v "c"); lt (v "c") (v "a") ] in
  check "no product: unchanged (physically)" (phys_equal (rewrite lin) lin);
  (* random formulas: a few products and linear facts over five variables *)
  Random.init 7;
  let vars = [| "a"; "b"; "c"; "d"; "e" |] in
  let rv () = v vars.(Random.int 5) in
  let rlin () =
    let x = rv () and y = rv () and c = i (Int.( - ) (Random.int 5) 2) in
    match Random.int 4 with
    | 0 -> le x (y + c)
    | 1 -> lt (x + c) y
    | 2 -> Formula.mk_atom (T_bool.mk_eq x (y + c))
    | _ -> neq x y
  in
  let rprod () = le (rv () * rv ()) (rv () * rv () + i (Random.int 3)) in
  let changed = ref 0 in
  for k = 1 to 60 do
    let ds =
      List.init (Int.( + ) 2 (Random.int 4)) ~f:(fun _ -> rlin ())
      @ List.init (Int.( + ) 1 (Random.int 2)) ~f:(fun _ -> rprod ())
    in
    let phi = Formula.or_of ds in
    let psi = rewrite phi in
    if not (phys_equal phi psi) then incr changed;
    check (sprintf "random %d: equivalent" k) (equivalent phi psi)
  done;
  check "random: some formula rewritten" (!changed > 0);
  printf "factor_eqs: %d ok, %d violations (%d random formulas rewritten)\n" !ok
    !bad !changed;
  if !bad > 0 then exit 1
