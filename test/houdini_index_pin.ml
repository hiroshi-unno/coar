(* [Houdini.IndexPin.pinned] rewrites a satisfiability question whose top-level
   conjunct is the law pinning an index relation [r] to a function [f]
   ([forall x. r(x, f(x)) /\ forall i. r(x, i) => i = f(x)]) by reading every
   [r(a, b)] as [b = f(a)], and only then.  Held here, on hand-made formulas
   (the simplifier only; the quantifier-free implication callback is never
   asked to say [true]):
   (1) on the pin shape it fires, reports [(r, f)], and [r] is gone from the
       result, which mentions [f];
   (2) it does not fire when the law states only membership, when the pin is
       under a disjunction rather than a top-level conjunct, when [r] is bound
       by a quantifier somewhere in the question, when [r] occurs other than
       fully applied;
   each case printing FAIL with its name when it does not hold.  Expected:
   "houdini_index_pin: N checks, 0 failures", exit 0.  Run from anywhere. *)

open Core
open Ast
open Ast.LogicOld

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

let tv s = Ident.Tvar s
let int_s = T_int.SInt
let rel_s = T_array.SArray (int_s, T_array.SArray (int_s, T_bool.SBool))
let fun_s = T_array.SArray (int_s, int_s)
let r = tv "r"
let f = tv "f"
let x = tv "x"
let i = tv "i"
let y = tv "y"
let j = tv "j"
let var v s = Term.mk_var v s
let sel1 a b = T_array.mk_select int_s int_s a b

let rapp a b =
  T_array.mk_select int_s T_bool.SBool
    (T_array.mk_select int_s (T_array.SArray (int_s, T_bool.SBool)) (var r rel_s) a)
    b

let holds t = Formula.eq t (T_bool.mk_true ())
let fx = sel1 (var f fun_s) (var x int_s)
let membership = holds (rapp (var x int_s) fx)

let only =
  Formula.mk_forall
    [ (i, int_s) ]
    (Formula.mk_or
       (Formula.mk_neg (holds (rapp (var x int_s) (var i int_s))))
       (Formula.eq (var i int_s) fx))

let pin_with cs = Formula.mk_forall [ (x, int_s) ] (Formula.and_of cs)
let pin = pin_with [ Formula.geq fx (T_int.zero ()); membership; only ]

(* r(y, j) /\ j <> f(y): unsatisfiable under the pin *)
let body =
  Formula.mk_and
    (holds (rapp (var y int_s) (var j int_s)))
    (Formula.mk_neg (Formula.eq (var j int_s) (sel1 (var f fun_s) (var y int_s))))

let no_implies _ _ = false
let pinned n = Houdini.IndexPin.pinned ~implies:no_implies n

let fires name n =
  match pinned n with
  | Some (n', pins) ->
      check (name ^ ": pair reported")
        (List.exists pins ~f:(fun (r', f') ->
             Ident.tvar_equal r r' && Ident.tvar_equal f f'));
      let tvs = Formula.tvs_of n' in
      check (name ^ ": r gone") (not (Set.mem tvs r));
      check (name ^ ": f present") (Set.mem tvs f)
  | None -> check (name ^ ": fires") false

let declines name n = check (name ^ ": declines") (Option.is_none (pinned n))

let () =
  fires "pin and body" (Formula.mk_and pin body);
  fires "body and pin" (Formula.mk_and body pin);
  declines "membership only" (Formula.mk_and (pin_with [ membership ]) body);
  declines "only-index only" (Formula.mk_and (pin_with [ only ]) body);
  declines "pin under a disjunction"
    (Formula.mk_and (Formula.mk_or pin (Formula.mk_false ())) body);
  declines "r bound elsewhere"
    (Formula.and_of
       [ pin; body; Formula.mk_exists [ (r, rel_s) ] (holds (rapp (var y int_s) (var j int_s))) ]);
  declines "r not fully applied"
    (Formula.and_of
       [ pin; body; Formula.eq (var r rel_s) (var (tv "r2") rel_s) ]);
  printf "houdini_index_pin: %d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
