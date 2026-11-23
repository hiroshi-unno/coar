(* The expected number of failed flips before a fair coin's first success
   is exactly 1, so its square is 1 and the bound ret * ret <= 1/4 asserted
   here is false: no solver may answer sat.  A finite unfolding exceeds it
   (depth 2 gives 3/4, whose square 9/16 is above 1/4), but the refinement
   is not affine in ret, and the step from "every finite value at least
   3/4 violates it" to "the true value, which may be infinite, violates it"
   is argued only for affine refinements; the unfolding refutation declines
   it, so this file is expected to stay undecided rather than invalid. *)
[@@@mode "hfl_prop_as_expectation"]

let p = 0.5
let rec f x k = p *. k () +. (1.0 -. p) *. (1.0 +. f () k)

[@@@assert "typeof(f) <: unit -> (unit -> { r : prop | r = 0.0 }) -> { ret : prop | 0.0 <= ret && ret * ret <= 0.25 }"]
