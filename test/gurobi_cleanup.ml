(* Execute the actual adapter against callbacks recording ownership events. *)
module Binding = Gurobi_cleanup_binding
module Adapter = Gurobi_cleanup_adapter

let failures = ref 0

let check name actual expected =
  let good = actual = expected in
  Printf.printf "%s %s\n" (if good then "ok" else "FAIL") name;
  if not good then incr failures

let run scenario =
  Binding.reset scenario;
  let x = Lp.var "x" in
  let problem = Lp.make (Lp.minimize Lp.zero) [ Lp.(x =~ one) ] in
  let result =
    try
      match Adapter.solve ~term_output:false problem with
      | Ok _ -> "ok"
      | Error _ -> "error"
    with
    | Common.Timer.Timeout -> "timeout"
    | Stdlib.Fun.Finally_raised _ -> "cleanup exception"
    | Failure _ -> "cleanup exception"
    | _ -> "unexpected exception"
  in
  (result, !Binding.events)

let () =
  let complete = [ "create_env"; "create_model"; "free_model"; "free_env" ] in
  List.iter
    (fun (name, scenario, expected_result, expected_events) ->
      let result, events = run scenario in
      check (name ^ " result") result expected_result;
      check (name ^ " ownership") events expected_events)
    [
      ("success", Binding.Normal, "ok", complete);
      ("body failure", Binding.Body_error, "error", complete);
      ( "model release failure",
        Binding.Model_release_error,
        "cleanup exception",
        complete );
      ( "env release failure",
        Binding.Env_release_error,
        "cleanup exception",
        complete );
      ( "model creation failure",
        Binding.Create_error,
        "error",
        [ "create_env"; "free_env" ] );
      ("body timeout", Binding.Body_timeout, "timeout", complete);
    ];
  Printf.printf "DONE %d failures of 12 checks\n" !failures;
  if !failures <> 0 then exit 1
