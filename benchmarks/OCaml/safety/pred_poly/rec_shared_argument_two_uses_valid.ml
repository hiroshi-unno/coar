(* A recursive definition used twice, whose recursive call requires the
   refinement of its first-order argument: [app] walks [x] down to 10 and
   then asserts [f x > x].  The first use passes 0 with a function that
   answers 1 there, the second passes 5 with "adds one", so the program is
   safe.  A refinement of [x] shared by both uses must hold of 0 and 5, and
   the first function answers 4 at 5, so with the refinement shared the
   generated instance is unsatisfiable.  The refinement occurs in a head
   only through the recursive call's requirement, a constraint over the
   definition's universals alone, so the full-universal encoding can keep
   it a universal that each use instantiates on its own, and the instance
   is satisfiable.
   expected: sat *)
let rec app (f : int -> int) (x : int) =
  if x > 10 then app f (x - 1) else assert (f x > x)

let main () =
  app (fun y -> if y = 0 then 1 else y - 1) 0;
  app (fun y -> y + 1) 5

[@@@assert "typeof(main) <: unit -> unit"]
