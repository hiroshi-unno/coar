(* The safe twin of function_argument_applied_twice_invalid.ml: f must return
   more than its argument, so twice f n > n + 1 holds. *)
let twice f x = f (f x)
let main f n = assert (twice f n > n + 1)

[@@@assert "typeof(main) <: ((x:int) -> {z:int | z > x}) -> int -> unit"]
