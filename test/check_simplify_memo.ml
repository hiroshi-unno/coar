(* Exactness check of [Evaluator.with_check_simplify_memo]: inside the scope,
   [Evaluator.simplify_in_check_scope] must return a value structurally equal
   to [Evaluator.simplify] of the same formula, and must move the fresh-name
   stamp exactly when [simplify] does; and [Evaluator.check] must answer
   inside the scope what it answers outside.

   Random formulas over integer variables, conditionals, Boolean connectives
   and quantifiers are drawn from a fixed seed, and each is presented to the
   scope several times, both as the same value and as a structurally equal
   copy rebuilt from scratch, so hits on physically and only structurally
   equal keys are both exercised.

   Build and run with
     dune build test/check_simplify_memo.exe && ./_build/default/test/check_simplify_memo.exe
   Expected output ends with "0 differing" and exits 0. *)
open Core
open Ast
open Ast.LogicOld

let vars = [| "x"; "y"; "z" |]
let var st = Term.mk_var (Ident.Tvar vars.(Random.State.int st 3)) T_int.SInt
let int st = T_int.mk_int (Z.of_int (Random.State.int st 7 - 3))

let rec term st d =
  match if d = 0 then Random.State.int st 2 else Random.State.int st 6 with
  | 0 -> var st
  | 1 -> int st
  | 2 -> T_int.mk_add (term st (d - 1)) (term st (d - 1))
  | 3 -> T_int.mk_mul (int st) (term st (d - 1))
  | 4 -> T_int.mk_sub (term st (d - 1)) (term st (d - 1))
  | _ ->
      T_bool.mk_if_then_else
        (T_bool.of_formula (formula st (d - 1)))
        (term st (d - 1)) (term st (d - 1))

and formula st d =
  match if d = 0 then Random.State.int st 3 else Random.State.int st 9 with
  | 0 -> Formula.geq (term st 0) (term st 0)
  | 1 -> Formula.eq (term st 0) (term st 0)
  | 2 -> if Random.State.bool st then Formula.mk_true () else Formula.mk_false ()
  | 3 -> Formula.and_of [ formula st (d - 1); formula st (d - 1) ]
  | 4 -> Formula.or_of [ formula st (d - 1); formula st (d - 1) ]
  | 5 -> Formula.mk_neg (formula st (d - 1))
  | 6 -> Formula.mk_imply (formula st (d - 1)) (formula st (d - 1))
  | 7 ->
      Formula.forall
        [ (Ident.Tvar vars.(Random.State.int st 3), T_int.SInt) ]
        (formula st (d - 1))
  | _ -> Formula.leq (term st (d - 1)) (term st (d - 1))

(* a structurally equal copy sharing no node with the original: the same
   seed draws the same formula again *)
let draw seed = formula (Random.State.make [| seed |]) 4

let () =
  let n = 3000 in
  let differing = ref 0 and checked = ref 0 and hits_tried = ref 0 in
  (* what [simplify] and [check] give outside any scope *)
  let expected =
    Array.init n ~f:(fun k ->
        let phi = draw (k mod 600) in
        let s0 = Ident.fresh_stamp () in
        let r = Evaluator.simplify phi in
        let drew = Ident.fresh_stamp () <> s0 in
        let c =
          Evaluator.check ~cond:(Formula.geq (var (Random.State.make [| k |])) (int (Random.State.make [| k |])))
            (fun _ -> false) phi
        in
        (phi, r, drew, c))
  in
  Evaluator.with_check_simplify_memo (fun () ->
      Array.iteri expected ~f:(fun k (phi, r, drew, c) ->
          (* every other presentation is a fresh copy, not the same value *)
          let phi' = if k % 2 = 0 then phi else draw (k mod 600) in
          if k >= 600 then incr hits_tried;
          let s0 = Ident.fresh_stamp () in
          let r' = Evaluator.simplify_in_check_scope phi' in
          let drew' = Ident.fresh_stamp () <> s0 in
          let c' =
            Evaluator.check ~cond:(Formula.geq (var (Random.State.make [| k |])) (int (Random.State.make [| k |])))
              (fun _ -> false) phi'
          in
          incr checked;
          if Stdlib.compare r r' <> 0 || Bool.( <> ) drew drew'
             || not (Option.equal Bool.equal c c')
          then (
            incr differing;
            if !differing <= 5 then
              printf "DIFFERENT at %d: %s\n  outside: %s\n  inside:  %s\n" k
                (Formula.str_of phi) (Formula.str_of r) (Formula.str_of r'))));
  printf "checked %d formulas (%d presented again): %d differing\n" !checked
    !hits_tried !differing;
  if !differing > 0 then exit 1
