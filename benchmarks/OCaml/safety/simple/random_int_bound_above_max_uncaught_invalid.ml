(* OCaml's Random.int raises Invalid_argument on a bound of 2^30 or more
   (its check is [bound <= 0x3FFFFFFF]); with no handler the exception
   escapes and the run fails, here for every [n >= 2^30]. *)
let main n = if n > 0 then Random.int n else 0

[@@@assert "typeof(main) <: int -> int"]
