(* An instrument, not a check: read one SMT-LIB input as the solver's entry
   point reads it ([PCSP.Parser.from_smt2_file ~inline:true ~skolem_pred:true])
   with the phase account on, and print the CPU time the reading took beside
   the account's wall times, so that a reading on a loaded machine can be
   compared by CPU.  The phase report is printed at exit.

     dune build test/read_phases.exe && ./_build/default/test/read_phases.exe FILE *)
open Core

let () =
  let file = (Sys.get_argv ()).(1) in
  Common.PhaseTime.enable ();
  let c0 = Core_unix.times () in
  let pcsp =
    Common.PhaseTime.with_phase "read-input" (fun () ->
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
          ~skolem_pred:true file)
  in
  let c1 = Core_unix.times () in
  printf "READ %s cpu=%.2f constraints=%d unknowns=%d\n%!" file
    (c1.tms_utime -. c0.tms_utime +. c1.tms_stime -. c0.tms_stime)
    (PCSP.Problem.num_constrs pcsp)
    (PCSP.Problem.num_pvars pcsp)
