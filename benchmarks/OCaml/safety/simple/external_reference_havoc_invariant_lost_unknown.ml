(* An external of unknown meaning receives a reference.  Under the default reading
   (cgen_config.external_calls = External_havoc_arguments) the call may store any integer in it, so
   the assertion after the call cannot be proved: unknown, never valid.  The program is not unsafe
   for every implementation, so no failing run is claimed either.  Read as storing nothing
   (External_no_effect), the same program is valid
   (external_reference_no_effect_invariants_kept_valid.ml). *)
external observe : int ref -> unit = "observe"

let main () =
  let r = ref 1 in
  let s = ref (-1) in
  observe r;
  observe s;
  assert (!r > 0 && !s < 0)

[@@@assert "typeof(main) <: unit -> unit"]
