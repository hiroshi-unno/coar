(* A type parameter used only in a stored function's argument is
   contravariant: [B (fun x -> ...)] stores a function that fails at
   x = 7340033, and [apply] calls it at any n, so main 7340033 fails.
   Comparing the parameter covariantly lets [apply]'s parameter be weaker
   than the stored function's precondition.  The constant keeps a bounded
   search for a failing run from finding the input.
   expected: unsat *)
type 'a box = B of ('a -> int)

let apply b n = match b with B g -> g n
let main n = apply (B (fun x -> assert (x <> 7340033); x)) n

[@@@assert "typeof(main) <: int -> int"]
