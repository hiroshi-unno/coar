(* A program with a handler for Assert_failure whose other assert is not
   under it: [check x] in [main]'s sum fails on a negative argument, and the
   exception escapes [main], an uncaught exception. *)
let check x = assert (x >= 0); x

let safe x = try check x with Assert_failure _ -> 0

let main x = safe x + check x

[@@@assert "typeof(main) <: int -> int"]
