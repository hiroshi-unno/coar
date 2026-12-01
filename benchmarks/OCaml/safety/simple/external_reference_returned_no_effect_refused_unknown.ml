(* An external of unknown meaning returns a reference.  Read as storing nothing
   (cgen_config.external_calls = External_no_effect), the reference it returns could be one passed
   to it under a second name, which the reading cannot type, so the program is refused by name. *)
external share : int ref -> int ref = "share"

let main () =
  let r = ref 1 in
  let s = share r in
  s := 0;
  assert (!r > 0)

[@@@assert "typeof(main) <: unit -> unit"]
