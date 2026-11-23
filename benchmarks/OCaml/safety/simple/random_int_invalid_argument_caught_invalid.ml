(* As random_int_invalid_argument_caught_valid.ml, with a handler that claims
   a negative bound: Random.int 0 raises Invalid_argument too, and the
   assertion fails there. *)
let main n = try Random.int n with Invalid_argument _ -> assert (n < 0); 0

[@@@assert "typeof(main) <: int -> int"]
