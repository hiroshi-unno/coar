(* Integer division by zero raises Division_by_zero, as in OCaml, when a
   handler can catch it: [ratio]'s division raises for a zero divisor, and
   [main]'s handler, reached only then, checks that the divisor was zero. *)
let ratio x y = x / y

let main x y = try ratio x y with Division_by_zero -> assert (y = 0); 0

[@@@assert "typeof(main) <: int -> int -> int"]
