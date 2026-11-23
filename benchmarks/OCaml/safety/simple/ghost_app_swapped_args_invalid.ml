(* The unsafe twin of ghost_app_swapped_args_valid.ml: main passes i - 1, which
   check i rejects when app stops at once. *)
external nondet_bool : unit -> bool = "unknown"

let rec app f x = if nondet_bool () then app f (x + 1) else f x
let check x y = if x <= y then () else assert false
let main i = app (check i) (i - 1)

[@@@assert "typeof(main) <: int -> unit"]
