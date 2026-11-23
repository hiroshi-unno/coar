(* A bundle for two_step_runs_no_initial_invalid.ml: X satisfies STEP, Y satisfies
   STEP_PRESERVED (step is the identity, which preserves every predicate), and
   Y's start state 0 is not good, so main 0 0 fails at its second assertion. *)
module X_witness = struct
  type t = int
  let init _ = 0
  let step s = s
  let good _ = true
end

module Y_witness = struct
  type t = int
  let init _ = 0
  let step s = s
  let good s = s = 1
end

let () =
  let module R = Run2 (X_witness) (Y_witness) in
  R.main 0 0
