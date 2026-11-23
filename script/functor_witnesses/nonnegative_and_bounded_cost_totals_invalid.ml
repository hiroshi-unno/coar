(* A bundle for nonnegative_and_bounded_cost_totals_invalid.ml: X's weight is 0
   (non-negative), Y's cost is 1 everywhere (at most one), so main 0 0 fails at
   its second assertion. *)
module X_witness = struct
  type a = int
  let w _ = 0
end

module Y_witness = struct
  type b = int
  let c _ = 1
end

let () =
  let module T = Totals (X_witness) (Y_witness) in
  T.main 0 0
