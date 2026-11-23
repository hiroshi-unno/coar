(* A catch-all handler catches Assert_failure too, as in OCaml: [check]
   fails its assert on a negative argument and [main] then answers 0. *)
let check x = assert (x >= 0); x

let main x = try check x with _ -> 0

[@@@assert "typeof(main) <: int -> {r: int | r >= 0}"]
