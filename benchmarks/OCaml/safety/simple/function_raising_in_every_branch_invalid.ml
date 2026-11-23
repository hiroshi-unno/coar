(* A function every branch of which raises has OCaml type [int -> 'a]: its
   result is never produced.  [main]'s handler sees [Pos] only for positive
   arguments and [NonPos] only for the others; the second clause claims a
   negative argument, false at 0. *)
exception Pos
exception NonPos

let fail x = if x > 0 then raise Pos else raise NonPos

let main x = try fail x with Pos -> assert (x > 0); 1 | NonPos -> assert (x < 0); 0

[@@@assert "typeof(main) <: int -> int"]
