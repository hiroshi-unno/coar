(* An order-3 definition whose functional parameter is applied to two
   different closures: [f] must be polymorphic in what its argument
   returns, which a rank-1 type cannot say.  Safe.
   expected: sat *)
let twice_call (f : (unit -> int) -> int) =
  assert (f (fun () -> 0) = 0);
  assert (f (fun () -> 1) = 1)

let main () = twice_call (fun g -> g ())

[@@@assert "typeof(main) <: unit -> unit"]
