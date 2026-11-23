(* The unsafe twin of ghost_succ_closures_valid.ml: g applies its closure to
   i - 1, which check i rejects when app3 stops at once. *)
external nondet_bool : unit -> bool = "unknown"

let rec app3 f g = if nondet_bool () then app3 (succ f) g else g f
and succ f x = f (x + 1)

let app x f = f x
let check x y = if x <= y then () else assert false
let main i = app3 (check i) (app (i - 1))

[@@@assert "typeof(main) <: int -> unit"]
