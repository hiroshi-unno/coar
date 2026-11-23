(* The twin of sort_polymorphic_two_sorts_valid.ml with the integer bound
   off by one: "adds one" on [u] does not exceed [u + 1].
   expected: unsat *)
let app f x = f x

let main (u : int) =
  assert (app (fun y -> y + 1) u > u + 1);
  assert (app (fun c -> not c) true = false)

[@@@assert "typeof(main) <: int -> unit"]
