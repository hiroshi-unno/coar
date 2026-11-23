(* A type parameter both returned by a stored getter and required by a stored checker is
   invariant: the getter returns n and the checker requires n.
   expected: sat *)
type 'a cell = C of (unit -> 'a) * ('a -> int)
let main n = match C ((fun () -> n), (fun x -> assert (x = n); x)) with C (get, check) -> check (get ())
[@@@assert "typeof(main) <: int -> int"]
