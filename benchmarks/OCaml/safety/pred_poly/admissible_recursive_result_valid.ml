(* A recursive definition whose result refinement is an admissible
   predicate (expectation mode: the expected number of failed flips of a
   fair coin before its first success, at most 1; it is exactly 1).  [f]
   passes its functional argument [k] unchanged to the recursive call, so
   it would be checked once over the predicate [k] guarantees of its result,
   but a predicate of a non-ordinary kind keeps it copied per use under
   every encoding.
   expected: sat *)
[@@@mode "hfl_prop_as_expectation"]

let p = 0.5
let rec f x k = p *. k () +. (1.0 -. p) *. (1.0 +. f () k)

[@@@assert "typeof(f) <: unit -> (unit -> { r : prop | r = 0.0 }) -> { ret : prop | 0.0 <= ret && ret <= 1.0 }"]
