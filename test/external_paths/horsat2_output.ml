open Core

module Solver = HorSat2.Solver.Make (struct
  let config = HorSat2.Config.{ verbose = false; noce = false; merge = false; gfp = false; lazy_ = false }
end)

let () =
  let args = Sys.get_argv () in
  let problem = HOMC.Problem.from_hors_file ~print:(fun _ -> ()) args.(1) in
  let solve () =
    match Solver.solve problem with
    | Ok solution -> HOMC.Problem.str_of_solution solution
    | Error _ -> "error"
  in
  if Array.length args > 3 && String.equal args.(2) "read-fault" then
    External_process_test.Process_lifetime.check_read_fault args.(3) solve
  else if Array.length args > 2 then (
    let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
    let before = descriptors () in
    for _ = 1 to 12 do ignore (solve ()) done;
    printf "descriptor-growth:%d\n" (descriptors () - before))
  else print_endline (solve ())
