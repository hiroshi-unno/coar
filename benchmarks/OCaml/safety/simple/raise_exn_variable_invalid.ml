(* [raise e] with [e] a variable of type [exn], not a constructor
   application: the exception raised is chosen at run time.  [classify]
   picks [Pos] for positive arguments and [NonPos] otherwise, and [main]'s
   handler checks that the one it receives agrees with the argument; it
   claims a [Pos] payload is above 1, false at 1. *)
exception Pos of int
exception NonPos of int

let classify x = if x > 0 then Pos x else NonPos x

let check x = if x = 0 then 0 else (let e = classify x in raise e)

let main x =
  try check x with
  | Pos n -> assert (n > 1); 1
  | NonPos n -> assert (n < 0); 2

[@@@assert "typeof(main) <: int -> int"]
