(* The twin of interface_three_universals_valid.ml with the bound off by one:
   the sum 2u + 1 does not exceed 2u + 1.
   expected: unsat *)
let app2 (f : int -> int -> int) (x : int) (y : int) = f x y

let main (u : int) = assert (app2 (fun a b -> a + b) u (u + 1) > (2 * u) + 1)

[@@@assert "typeof(main) <: int -> unit"]
