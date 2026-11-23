(* A function-typed field returning the datatype itself (a positive
   self-reference), as an iterator's continuation.
   expected: sat *)
type it = Done | More of int * (unit -> it)

let rec sum k = match k with Done -> 0 | More (x, f) -> x + sum (f ())

let main n =
  let s = More (n, fun () -> Done) in
  match s with Done -> n | More (x, _) -> x

[@@@assert "typeof(main) <: (n: int) -> {z: int | z = n}"]
