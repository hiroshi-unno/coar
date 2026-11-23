(* The top level fails before the assertion about f is stated: the program never reaches f. *)
let y = assert false
let f x = x + 1
[@@@assert "typeof(f) <: (x:int) -> {r:int | r > x}"]
