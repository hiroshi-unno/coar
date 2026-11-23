(* A sort-polymorphic definition checked once per ground sort instance:
   [app : ('a -> 'b) -> 'a -> 'b] is used at [int] ("adds one" on [u],
   which exceeds [u]) and at [bool] ("negates" on [true], which gives
   [false]), so its constraints are emitted once at each of the two sort
   instances, each over its own universals.
   expected: sat *)
let app f x = f x

let main (u : int) =
  assert (app (fun y -> y + 1) u > u);
  assert (app (fun c -> not c) true = false)

[@@@assert "typeof(main) <: int -> unit"]
