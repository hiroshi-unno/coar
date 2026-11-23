open Core
open Ast
open Ast.LogicOld

let () =
  let vars = List.init 7 ~f:(fun i ->
      Term.mk_var (Ident.Tvar ("pigeon_" ^ Int.to_string i)) T_int.SInt) in
  let bounds = List.concat_map vars ~f:(fun x ->
      [Formula.leq (T_int.mk_int Z.zero) x;
       Formula.leq x (T_int.mk_int (Z.of_int 5))]) in
  let distinct = List.concat_mapi vars ~f:(fun i x ->
      List.filter_mapi vars ~f:(fun j y ->
          if i < j then Some (Formula.mk_neg (Formula.eq x y)) else None)) in
  let query = bounds @ distinct in
  let check id timeout phis =
    Z3Smt.Z3interface.check_sat ~id ~timeout Map.Poly.empty phis in
  let verdict = function
    | `Unsat -> "unsat" | `Sat _ -> "sat"
    | `Timeout -> "timeout" | `Unknown _ -> "unknown" in
  let fresh = check (Some 81230) (Some 5000) query in
  ignore (check (Some 81231) (Some 1) [Formula.mk_true ()]);
  let reused = check (Some 81231) None query in
  printf "fresh:%s reused:%s\n" (verdict fresh) (verdict reused);
  assert (String.equal (verdict fresh) "unsat");
  assert (String.equal (verdict reused) "unsat")

let () =
  let id = Some 81232 in
  ignore (Z3Smt.Z3interface.simplify ~id ~timeout:(Some 1) Map.Poly.empty
            (Formula.mk_true ()));
  let instance = Z3Smt.Z3interface.get_instance id [("model", "true")]
      Z3Smt.Z3interface.instance_pool in
  (* Observe the returned solver directly: check_sat now clears the timeout on
     entry, which would hide a timeout leaked by simplify. *)
  let vars = List.init 7 ~f:(fun i ->
      Z3.Arithmetic.Integer.mk_const_s instance.ctx ("hole_" ^ Int.to_string i)) in
  let numeral n = Z3.Arithmetic.Integer.mk_numeral_i instance.ctx n in
  let bounds = List.concat_map vars ~f:(fun x ->
      [Z3.Arithmetic.mk_le instance.ctx (numeral 0) x;
       Z3.Arithmetic.mk_le instance.ctx x (numeral 5)]) in
  Z3.Solver.add instance.solver
    (Z3.Boolean.mk_distinct instance.ctx vars :: bounds);
  let result = Z3.Solver.check instance.solver [] in
  (match result with
  | Z3.Solver.UNKNOWN -> printf "reason:%s\n" (Z3.Solver.get_reason_unknown instance.solver)
  | _ -> ());
  Z3.Solver.reset instance.solver;
  printf "after simplify:%s\n" (Z3.Solver.string_of_status result);
  assert (match result with Z3.Solver.UNSATISFIABLE -> true | _ -> false)
