(* A datatype with a negative self-reference in a function field, passed to a function
   argument: the field parameters occur at both polarities inside the argument's type.
   expected: sat *)
type d = N of int | F of (d -> int)

let apply (k : d -> int) (x : d) = k x

let main n =
  apply (fun y -> match y with N m -> assert (m = n); m | F _ -> 0) (N n)

[@@@assert "typeof(main) <: int -> int"]
