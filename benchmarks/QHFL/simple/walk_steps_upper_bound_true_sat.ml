(* The expected number of steps of a walk that, from x > 0, steps to x - 1
   or stays at x with probability 1/2 each is E(x) = 2x, so from x = 2 it is
   exactly 4, and the upper bound 4 asserted here is true: no finite
   unfolding exceeds it, so no refutation may be reported. *)
[@@@mode "hfl_prop_as_expectation"]

let rec walk x k =
  if x <= 0 then k () else 1.0 +. 0.5 *. walk (x - 1) k +. 0.5 *. walk x k

[@@@assert "typeof(walk) <: { x:int | x = 2 } -> (unit -> { r : prop | r = 0.0 }) -> { ret : prop | 0.0 <= ret && ret <= 4.0 }"]
