(* A match with value cases and an exception case.  The exception case
   handles only what [f x] raises; the value cases run outside it.  [f]
   raises [Stop] for positive arguments and returns the argument otherwise,
   so a value reaching the value cases is not positive; the value case claims it
   is negative, which fails at 0. *)
exception Stop

let f x = if x > 0 then raise Stop else x

let main x =
  match f x with
  | v -> assert (v < 0); v + 1
  | exception Stop -> assert (x > 0); 0

[@@@assert "typeof(main) <: int -> int"]
