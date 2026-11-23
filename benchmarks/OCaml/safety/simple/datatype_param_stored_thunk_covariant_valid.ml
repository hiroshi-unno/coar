(* A type parameter in a stored thunk's result is covariant: the thunk returns n.
   expected: sat *)
type 'a box = B of (unit -> 'a)
let main n = match B (fun () -> n) with B t -> t ()
[@@@assert "typeof(main) <: (n: int) -> {z: int | z = n}"]
