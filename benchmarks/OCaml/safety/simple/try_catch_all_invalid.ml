(* A catch-all exception handler, read as one clause per exception the
   program names.  [f] raises [Big] above 100 and [Neg] below 0, so whatever
   reaches the handler may come from a negative argument, where the assertion
   (a handled exception means an argument above 100) fails. *)
exception Big
exception Neg of int

let f x = if x > 100 then raise Big else if x < 0 then raise (Neg x) else x

let main x = try f x with _ -> assert (x > 100); 0

[@@@assert "typeof(main) <: int -> int"]
