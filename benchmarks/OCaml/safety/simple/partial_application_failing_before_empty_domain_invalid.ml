(* [f 0] fails its assertion before it returns a function, and the asserted
   type says that [f x] returns one for every [x].  The second domain is empty
   at [x = 0], so a reading of the assertion that runs [f]'s first
   application only once the second argument arrives never sees the failure.
   [f]'s second application may raise [E], an exception, so the assertion is
   read with an escaping exception failing. *)
exception E

let f x =
  assert (x > 0);
  fun y -> if y = 0 then raise E else y

[@@@assert "typeof(f) <: (x:int) -> (y:{y:int | x > 0 && y > 0}) -> int"]
