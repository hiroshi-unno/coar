(* An external of unknown meaning under cgen_config.external_calls = External_refused, the strict
   reading: the program is refused by name instead of answered under an assumption about the
   external.  external_annotated_accepted_under_refusal_valid.ml states the type of the same external
   by an [@@@rtype] annotation and is read. *)
external next : int -> int = "next"

let main x = assert (next x > x)

[@@@assert "typeof(main) <: int -> unit"]
