(* An OCaml exception that escapes a top-level item: [check (-1)] raises
   [Negative], which OCaml reports as an uncaught exception and RCaml reads
   as a failure, whatever the assertion says of the value. *)
exception Negative

let check n = if n < 0 then raise Negative else n

let r = check (-1)

[@@@assert "typeof(r) <: int"]
