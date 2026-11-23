(* A datatype with a negative self-reference in a function field, returned by a function
   that takes a thunk of it: the field parameters of the result occur at both polarities,
   and checking the function once must give the use its own instance.
   expected: sat *)
type d = N of int | F of (d -> int)

let apply (k : unit -> d) = k ()

let main n = match apply (fun () -> N n) with N m -> assert (m = n); m | F _ -> 0

[@@@assert "typeof(main) <: int -> int"]
