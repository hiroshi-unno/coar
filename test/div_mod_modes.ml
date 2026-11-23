(* Does [Formula.rm_div_mod] encode each integer division by its own rounding
   mode?

   [rm_div_mod] replaces every [div]/[rem] by a fresh quotient or remainder
   variable, existentially bound beside axioms that pin it down.  A term's
   [Value.modulo] says which division it is -- Euclidean (SMT-LIB), truncating
   (C, OCaml, LLVM), flooring or ceiling -- and the quotients differ whenever an
   operand is negative, so an encoding that ignores the mode answers wrongly on
   exactly those operands.  The oracle is the evaluator's constant fold,
   [Value.div_of] and [Value.rem_of], which nothing here passes through.

   What is held, for every mode, every dividend in [-7, 7] and every nonzero
   divisor in [-4, 4]:
     - [div_mod_axioms mode e n d m] holds on the grid [d, m] in [-10, 10]^2
       exactly at [(Value.div_of mode e n, Value.rem_of mode e n)];
     - end to end: [rm_div_mod (c = e div_mode n)] is an existential whose body,
       evaluated over the same grid of its bound variables, has a witness
       exactly when [c] is the evaluator's quotient, for every [c] in
       [-10, 10]; likewise for [rem];
     - a formula reading [e div_t n] and [e div_e n] side by side (same operands,
       two modes) gets two quotient variables, each with its own value.

   Build and run with
     dune build test/div_mod_modes.exe && ./_build/default/test/div_mod_modes.exe
   Expected output ends with "0 violations". *)
open Core
open Ast
open Ast.LogicOld

let i n = T_int.mk_int (Z.of_int n)
let modes = Value.[ Euclidean; Truncated; Flooring; Ceiling ]

let str_of_mode = function
  | Value.Euclidean -> "euclidean"
  | Truncated -> "truncated"
  | Flooring -> "flooring"
  | Ceiling -> "ceiling"

let grid = List.range (-10) 11
let violations = ref 0
let checks = ref 0

let fail fmt =
  incr violations;
  printf (fmt ^^ "\n")

(* Whether the existential [phi] (closed) has a witness with every bound
   variable in [grid].  [rm_div_mod] on a closed formula without binders
   returns one [exists] over all its fresh variables. *)
let exists_on_grid ?(grid = grid) phi =
  match phi with
  | Formula.Bind (Formula.Exists, bounds, body, _) ->
      let vars = List.map bounds ~f:fst in
      let rec go env = function
        | [] -> Evaluator.eval ~env body
        | v :: vs ->
            List.exists grid ~f:(fun k ->
                go (Map.Poly.set env ~key:v ~data:(Value.Int (Z.of_int k))) vs)
      in
      go Map.Poly.empty vars
  | _ -> failwith ("not an existential: " ^ Formula.str_of phi)

let () =
  List.iter modes ~f:(fun mode ->
      for e = -7 to 7 do
        for n = -4 to 4 do
          if n <> 0 then (
            let q = Z.to_int (Value.div_of mode (Z.of_int e) (Z.of_int n)) in
            let r = Z.to_int (Value.rem_of mode (Z.of_int e) (Z.of_int n)) in
            (* the axioms alone *)
            List.iter grid ~f:(fun d ->
                List.iter grid ~f:(fun m ->
                    incr checks;
                    let holds =
                      Evaluator.eval
                        (Formula.div_mod_axioms mode (i e) (i n) (i d) (i m))
                    in
                    if Bool.(holds <> (Int.(d = q) && Int.(m = r))) then
                      fail "axioms %s %d %d at (%d, %d): %b, expected (%d, %d)"
                        (str_of_mode mode) e n d m holds q r));
            (* end to end through rm_div_mod *)
            List.iter grid ~f:(fun c ->
                List.iter
                  [
                    ("div", T_int.mk_div mode (i e) (i n), q);
                    ("rem", T_int.mk_rem mode (i e) (i n), r);
                  ]
                  ~f:(fun (op, t, expected) ->
                    incr checks;
                    let phi = Formula.rm_div_mod (Formula.eq (i c) t) in
                    let holds = exists_on_grid phi in
                    if Bool.(holds <> Int.(c = expected)) then
                      fail "rm_div_mod %s %s %d %d = %d: %b, expected value %d"
                        (str_of_mode mode) op e n c holds expected)))
        done
      done);
  (* two modes over the same operands get two quotients; four bound variables,
     so a smaller grid, which still holds every quotient and remainder of
     [|e| <= 3] by [0 < |n| <= 3] *)
  let small = List.range (-4) 5 in
  List.iter modes ~f:(fun m1 ->
      List.iter modes ~f:(fun m2 ->
          for e = -3 to 3 do
            for n = -3 to 3 do
              if n <> 0 then (
                incr checks;
                let q mode =
                  Z.to_int (Value.div_of mode (Z.of_int e) (Z.of_int n))
                in
                let phi =
                  Formula.and_of
                    [
                      Formula.eq (i (q m1)) (T_int.mk_div m1 (i e) (i n));
                      Formula.eq (i (q m2)) (T_int.mk_div m2 (i e) (i n));
                    ]
                in
                if not (exists_on_grid ~grid:small (Formula.rm_div_mod phi))
                then
                  fail "rm_div_mod %s and %s quotients of %d by %d not both met"
                    (str_of_mode m1) (str_of_mode m2) e n)
            done
          done));
  printf "checked %d cases over 4 modes: %d violations\n" !checks !violations;
  if !violations > 0 then exit 1
