(* Random.int raises Invalid_argument on a bound that is not positive (or is
   2^30 or more), as in OCaml, when a handler can catch it: [main]'s handler
   runs only for such a bound. *)
let main n = try Random.int n with Invalid_argument _ -> assert (n <= 0 || n >= 1073741824); 0

[@@@assert "typeof(main) <: int -> int"]
