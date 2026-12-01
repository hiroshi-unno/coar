(* A pure external called once through a helper defined after it and once directly: the helper's
   result is the function's value at the same argument, so the assertion holds for every pure f.
   The helper's refinement must depend on the function itself, not only on its argument. *)
external f : int -> int = "unknown" [@@pure]

let g y = f y + 1

let main x = assert (g x = f x + 1)

[@@@assert "typeof(main) <: int -> unit"]
