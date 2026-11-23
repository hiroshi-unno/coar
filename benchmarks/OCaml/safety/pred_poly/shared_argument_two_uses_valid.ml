(* One definition used twice, whose first-order argument's refinement is
   shared by all uses under the universal-interface encoding: [app] asserts
   [f x > x], the first use passes 0 with a function that answers 1 there,
   the second passes 5 with "adds one".  The program is safe, but a shared
   refinement of [x] must hold of 0 and 5 at both uses, and the first
   function answers 4 at 5, so the generated instance is unsatisfiable: a
   safe program does not label such an instance sat.  Under the
   full-universal encoding the refinement of [x] is a universal that each
   use instantiates on its own, and the instance is satisfiable.
   expected: sat *)
let app (f : int -> int) (x : int) = assert (f x > x)

let main () =
  app (fun y -> if y = 0 then 1 else y - 1) 0;
  app (fun y -> y + 1) 5

[@@@assert "typeof(main) <: unit -> unit"]
