(* An external declared pure with [@@pure] is one function for the whole run: two calls with equal
   arguments return equal results, so the assertion holds for every pure f.  Without the attribute
   (external_call_twice_equal_invalid.ml) each call may return any integer independently, and it fails. *)
external f : int -> int = "unknown" [@@pure]

let main x = assert (f x = f x)

[@@@assert "typeof(main) <: int -> unit"]
