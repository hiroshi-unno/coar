(* The twin of admissible_recursive_result_valid.ml with the bound 1/2, which
   is false (the expected number is exactly 1).
   expected: unsat *)
[@@@mode "hfl_prop_as_expectation"]

let p = 0.5
let rec f x k = p *. k () +. (1.0 -. p) *. (1.0 +. f () k)

[@@@assert "typeof(f) <: unit -> (unit -> { r : prop | r = 0.0 }) -> { ret : prop | 0.0 <= ret && ret <= 0.5 }"]
