(* The top level fails after the assertion about f is stated: the assertion holds of f, and a failure later in the
   program is not a violation of it. *)
let f x = x + 1
[@@@assert "typeof(f) <: (x:int) -> {r:int | r > x}"]
let y = assert false
