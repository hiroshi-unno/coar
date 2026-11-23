(* The state test of a build without Frama-C: the plugin libraries were not
   available, so the test is skipped rather than failed. *)

let () = print_endline "state: skipped (built without Frama-C)"
