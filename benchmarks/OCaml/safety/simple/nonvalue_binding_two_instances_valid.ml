(* A function bound to an application and used at two instances.  [h] is
   bound to [make ()], which is not a value, so OCaml gives [h] one
   monomorphic type; its refinement may still be predicate-polymorphic,
   because [make ()] is evaluated once, at the binding, and what it does
   does not depend on the instance.  The two uses instantiate what [h]
   promises with "adds one" and "adds two", and each use needs its own
   instance to prove its bound: with one shared instance the result of [h]
   is only known to be one of the two.
   expected: sat *)
let make () = fun (f : int -> int) (x : int) -> f x

let main u =
  let h = make () in
  let a = h (fun z -> z + 1) u in
  let b = h (fun z -> z + 2) u in
  assert (a > u && b > u + 1)

[@@@assert "typeof(main) <: int -> unit"]
