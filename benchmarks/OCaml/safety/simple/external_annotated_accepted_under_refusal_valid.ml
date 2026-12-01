(* An external whose type an [@@@rtype] annotation states has a known meaning, so the strict reading
   cgen_config.external_calls = External_refused does not refuse it: valid.  Without the annotation
   the program is refused (external_unannotated_refused_unknown.ml). *)
external next : int -> int = "next"

[@@@rtype "next :: (x:int) -> {r:int | r > x}"]

let main x = assert (next x > x)

[@@@assert "typeof(main) <: int -> unit"]
