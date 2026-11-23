(* The unsafe twin of a definition used twice at two first-order arguments:
   [app] asserts [f x > x], the first use passes 0 with a function that
   answers 1 there, the second passes 5 with the identity, which answers 5,
   so the assertion fails at the second use.  Unsafe under every encoding of
   predicate polymorphism.
   expected: unsat *)
let app (f : int -> int) (x : int) = assert (f x > x)

let main () =
  app (fun y -> if y = 0 then 1 else y - 1) 0;
  app (fun y -> y) 5

[@@@assert "typeof(main) <: unit -> unit"]
