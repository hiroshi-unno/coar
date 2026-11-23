(* As division_by_zero_caught_by_handler_valid.ml, with a handler that claims
   it is never reached: a zero divisor raises Division_by_zero, the handler
   runs, and its assertion fails. *)
let ratio x y = x / y

let main x y = try ratio x y with Division_by_zero -> assert false; 0

[@@@assert "typeof(main) <: int -> int -> int"]
