(* A division by zero that no handler catches: [main]'s handler names only
   [Empty], so a zero divisor ends the run with an uncaught Division_by_zero,
   a failure. *)
exception Empty

let ratio x y = x / y

let main x y = try ratio x y with Empty -> 0

[@@@assert "typeof(main) <: int -> int -> int"]
