open Core
open Ast
open Ast.LogicOld

let () =
  List.iter ["ordinary"; "#S_0"] ~f:(fun name ->
      let x = Term.mk_var (Ident.Tvar name) T_bool.SBool in
      let phi = Formula.mk_neg (Formula.of_bool_term x) in
      let models = Z3Smt.Z3interface.max_smt_of ~id:None Map.Poly.empty 1 [phi] in
      printf "%s:%d\n" name (Set.length models);
      assert (Set.length models = 1);
      Set.iter models ~f:(fun model ->
          let sub = Map.Poly.of_alist_exn
              (List.map model ~f:(fun ((v, _), value) -> (v, Option.value_exn value))) in
          match Evaluator.eval_term (Term.subst sub x) with
          | Value.Bool false -> ()
          | _ -> failwith "model does not satisfy the soft constraint"))
