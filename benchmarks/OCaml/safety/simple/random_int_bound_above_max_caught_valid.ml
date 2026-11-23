(* OCaml's Random.int raises Invalid_argument on a bound of 2^30 or more, and
   a handler can catch it: the handler runs only for a bound outside
   [1, 2^30 - 1]. *)
let main n = try Random.int n with Invalid_argument _ -> assert (n <= 0 || n >= 1073741824); 0

[@@@assert "typeof(main) <: int -> int"]
