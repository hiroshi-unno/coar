open Core

let inner_config path =
  match Yojson.Safe.from_file path with
  | `List [ `String _; obj ] -> (
      match MuStrat.Config.of_yojson obj with
      | Ok cfg -> (
          match MuStrat.Config.instantiate_ext_files cfg with
          | Ok cfg -> cfg
          | Error e -> failwith (path ^ ": " ^ Error.to_string_hum e))
      | Error msg -> failwith (path ^ ": " ^ msg))
  | _ -> failwith (path ^ ": not a [name, config] pair")

let base = inner_config "config/solver/mustrat.json"

module Verbose = MuStrat.Solver.Make (struct
  let config = { base with verbose = true }
end)

module Quiet = MuStrat.Solver.Make (struct
  let config = { base with verbose = false }
end)

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    Printf.eprintf "FAIL: %s\n%!" name)

let () =
  check "module construction leaves the caller quiet"
    (not (Ast.Logic.print_unbound_envs_here ()));
  Verbose.with_diagnostics (fun () ->
      check "verbose scope enables diagnostics"
        (Ast.Logic.print_unbound_envs_here ());
      Quiet.with_diagnostics (fun () ->
          check "nested quiet scope disables diagnostics"
            (not (Ast.Logic.print_unbound_envs_here ())));
      check "nested quiet scope restores verbose diagnostics"
        (Ast.Logic.print_unbound_envs_here ()));
  check "normal return restores the caller"
    (not (Ast.Logic.print_unbound_envs_here ()));
  (try Verbose.with_diagnostics (fun () -> raise Exit) with Exit -> ());
  check "exceptional return restores the caller"
    (not (Ast.Logic.print_unbound_envs_here ()));
  let ready = Atomic.make 0 in
  let run scope expected =
    scope (fun () ->
        ignore (Atomic.fetch_and_add ready 1);
        while Atomic.get ready < 2 do
          Domain.cpu_relax ()
        done;
        Bool.equal (Ast.Logic.print_unbound_envs_here ()) expected)
  in
  let verbose = Domain.spawn (fun () -> run Verbose.with_diagnostics true) in
  let quiet = Domain.spawn (fun () -> run Quiet.with_diagnostics false) in
  check "concurrent modules retain their own policy"
    (Domain.join verbose && Domain.join quiet);
  Printf.printf "mustrat diagnostic scope: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
