(* The expected number of steps of a walk that, from x > 0, steps to x - 1
   or stays at x with probability 1/2 each is E(x) = 2x, so from x = 2 it is
   4, and the upper bound 3 asserted here is false: no solver may answer sat.
   The bound is exceeded by a finite unfolding: cutting the recursion after 4
   unfoldings already gives the lower bound 13/4 > 3. *)
[@@@mode "hfl_prop_as_expectation"]

let rec walk x k =
  if x <= 0 then k () else 1.0 +. 0.5 *. walk (x - 1) k +. 0.5 *. walk x k

[@@@assert "typeof(walk) <: { x:int | x = 2 } -> (unit -> { r : prop | r = 0.0 }) -> { ret : prop | 0.0 <= ret && ret <= 3.0 }"]
