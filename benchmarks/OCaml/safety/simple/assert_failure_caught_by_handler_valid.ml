(* OCaml raises Assert_failure when an assert fails, and a handler can catch
   it: [check] fails its assert on a negative argument, and [main]'s handler
   then answers 0, so [main] never returns a negative number. *)
let check x = assert (x >= 0); x

let main x = try check x with Assert_failure _ -> 0

[@@@assert "typeof(main) <: int -> {r: int | r >= 0}"]
