open Core
open Ast.LogicOld

let run_normal () =
  try
    let args = Sys.get_argv () in
    let mode = if Array.length args > 1 then Some args.(1) else None in
    let x = Term.mk_var (Ast.Ident.Tvar "objective_only") T_real.SReal in
    let objective, constrs =
      match mode with
      | Some "constraint" ->
          (T_real.rzero (), [ Formula.eq x (T_real.rzero ()) ])
      | Some _ -> (x, [])
      | None -> (T_real.rzero (), [])
    in
    match OptiMathSAT.Solver.minimize constrs objective with
    | None -> print_endline "unsat"
    | Some (_, _, model) ->
        if Option.equal String.equal mode (Some "value") then
          let sub =
            Map.Poly.of_alist_exn
              (List.map model ~f:(fun ((x, _), value) ->
                   (x, Option.value_exn value)))
          in
          match Ast.Evaluator.eval_term (Term.subst sub objective) with
          | Ast.Value.Real value -> printf "value:%s\n" (Q.to_string value)
          | _ -> failwith "expected Real value"
        else printf "model:%d\n" (List.length model)
  with Failure message -> print_endline ("error: " ^ message)

let () =
  let args = Sys.get_argv () in
  if
    Array.length args > 2
    && List.mem [ "read-first"; "read-rest" ] args.(1) ~equal:String.equal
  then (
    Stdlib.Printexc.record_backtrace true;
    let first = ref true in
    External_process_test.Process_lifetime.check_read_fault args.(2) (fun () ->
        try OptiMathSAT.Solver.minimize [] (T_real.rzero ())
        with External_process_test.Process_lifetime.Read_fault as error ->
          let trace = Stdlib.Printexc.get_raw_backtrace () in
          if !first then (
            first := false;
            Stdlib.prerr_string (Stdlib.Printexc.raw_backtrace_to_string trace));
          Stdlib.Printexc.raise_with_backtrace error trace))
  else run_normal ()
