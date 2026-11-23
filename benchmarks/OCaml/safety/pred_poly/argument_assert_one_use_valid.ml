(* A definition checked once whose assertion relies on its first-order
   argument alone: [check] asserts [x > 0] and then applies [f].  The one use
   passes 1, and "adds one" answers 2 > 1.  The assertion's constraint
   mentions no predicate the definition produces, so it is part of the bound
   every use establishes of its own instance.
   expected: sat *)
let check (f : int -> int) (x : int) =
  assert (x > 0);
  f x

let main () = assert (check (fun y -> y + 1) 1 > 1)

[@@@assert "typeof(main) <: unit -> unit"]
