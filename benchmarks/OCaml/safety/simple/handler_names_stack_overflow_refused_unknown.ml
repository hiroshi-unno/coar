(* A handler for Stack_overflow: RCaml's reading of OCaml's exceptions takes
   resources to be unbounded, so such a handler would never run, and the
   program is refused naming the exception rather than read with a dead
   handler. *)
let rec depth n = if n <= 0 then 0 else 1 + depth (n - 1)

let main n = try depth n with Stack_overflow -> 0

[@@@assert "typeof(main) <: int -> int"]
