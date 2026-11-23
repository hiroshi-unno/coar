(* A bundle for increasing_climb_bounded_below_sum_invalid.ml: X's step adds one
   (strictly increasing), Y's weight is -1 everywhere (bounded below by -1), so
   main 1 0 fails at its second assertion (the sum over 1..1 is -1). *)
module X_witness = struct
  let f x = x + 1
end

module Y_witness = struct
  let g _ = -1
end

let () =
  let module P = Pair (X_witness) (Y_witness) in
  P.main 1 0
