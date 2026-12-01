open Core

(* An empty argument names no PolyQEnt configuration file. *)
let config_path = function "" -> None | path -> Some path

(* The Z3 the wrapper is to put first on PolyQEnt's PATH: POLYQENT_TEST_Z3
   when set, else none (the stand-ins run no solver). *)
let z3_path () = Sys.getenv "POLYQENT_TEST_Z3"

let () =
  let args = Sys.get_argv () in
  let module Solver = (val PolyQEnt.Solver.make
    { path = args.(1); config_path = config_path args.(2); timeout_ms = Some 1000; z3_path = z3_path (); verbose = false; query_copy_dir = None; prune_infeasible_guards = false; backend = PolyQEnt.Config.External; native_degree = 1; native_infeasibility = true; native_check_timeout_ms = 20000; native_sample_refuter = false; native_sample_rounds = 30; native_sample_conjuncts = 200; native_sample_gate = false; native_candidate_file = None; native_smt = PolyQEnt.Config.Z3; native_int_tighten = false; native_linear_emptiness = false; native_fixed_multipliers = PolyQEnt.Config.Off; native_sos = false; native_putinar = 0; native_putinar_univariate_skip = true; native_affine_refutation = true; native_sdp = false; native_sdp_path = "./csdp"; native_candidate_diagnostic = false; native_presolve = true; native_int_search = true; native_int_beside = true; native_farkas_first = true; int_reading = PolyQEnt.Config.Declared }) in
  let solve () =
    match Or_error.ok_exn (Solver.solve (PCSP.Problem.of_formulas Set.Poly.empty)) with
    | PCSP.Problem.Unknown -> ()
    | _ -> failwith "unexpected stand-in result"
  in
  if Array.length args > 3 && String.equal args.(3) "concurrent" then (
    for _ = 1 to 64 do
      let module Shared = (val PolyQEnt.Solver.make
        { path = args.(1); config_path = config_path args.(2); timeout_ms = Some 1000; z3_path = z3_path (); verbose = false; query_copy_dir = None; prune_infeasible_guards = false; backend = PolyQEnt.Config.External; native_degree = 1; native_infeasibility = true; native_check_timeout_ms = 20000; native_sample_refuter = false; native_sample_rounds = 30; native_sample_conjuncts = 200; native_sample_gate = false; native_candidate_file = None; native_smt = PolyQEnt.Config.Z3; native_int_tighten = false; native_linear_emptiness = false; native_fixed_multipliers = PolyQEnt.Config.Off; native_sos = false; native_putinar = 0; native_putinar_univariate_skip = true; native_affine_refutation = true; native_sdp = false; native_sdp_path = "./csdp"; native_candidate_diagnostic = false; native_presolve = true; native_int_search = true; native_int_beside = true; native_farkas_first = true; int_reading = PolyQEnt.Config.Declared }) in
      let ready = Atomic.make 0 and start = Atomic.make false in
      let run () =
        Atomic.incr ready;
        while not (Atomic.get start) do Stdlib.Domain.cpu_relax () done;
        try
          match Or_error.ok_exn (Shared.solve (PCSP.Problem.of_formulas Set.Poly.empty)) with
          | PCSP.Problem.Unknown -> Ok ()
          | _ -> Error "unexpected concurrent stand-in result"
        with exn -> Error (Exn.to_string exn)
      in
      let a = Stdlib.Domain.spawn run and b = Stdlib.Domain.spawn run in
      while Atomic.get ready < 2 do Stdlib.Domain.cpu_relax () done;
      Atomic.set start true;
      let first = Stdlib.Domain.join a and second = Stdlib.Domain.join b in
      List.iter [first; second] ~f:(function Ok () -> () | Error message -> failwith message)
    done;
    print_endline "concurrent-calls:128")
  else if Array.length args > 4 && String.equal args.(3) "read-fault" then
    External_process_test.Process_lifetime.check_read_fault args.(4) solve
  else if Array.length args > 3 then (
    let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
    let before = descriptors () in
    for _ = 1 to 12 do solve () done;
    printf "descriptor-growth:%d\n" (descriptors () - before))
  else (solve (); print_endline "unknown")
