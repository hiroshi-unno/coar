(* The unsafe twin of rec_shared_argument_two_uses_valid.ml: the second
   use passes 5 with the identity, which answers 5 there, so [f x > x]
   fails.
   expected: unsat *)
let rec app (f : int -> int) (x : int) =
  if x > 10 then app f (x - 1) else assert (f x > x)

let main () =
  app (fun y -> if y = 0 then 1 else y - 1) 0;
  app (fun y -> y) 5

[@@@assert "typeof(main) <: unit -> unit"]
