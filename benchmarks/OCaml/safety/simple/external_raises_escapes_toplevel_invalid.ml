(* The external [lookup] declares that a call may raise [Not_found], and the
   top-level item [r] calls it with no handler around the call: under
   cgen_config.external_exceptions = Declared_exceptions the exception may
   escape the item, which OCaml reports as an uncaught exception and RCaml
   reads as a failure, whatever the assertion says of the value (invalid).
   Under the default reading, No_exceptions, no call of an external raises
   and [r] is an integer (valid).  An exception escaping [main] instead is
   never valid but is refused rather than answered invalid, as for a raise
   the program writes itself. *)
external lookup : int -> int = "unknown" [@@raises Not_found]

let r = lookup 0

[@@@assert "typeof(r) <: int"]
