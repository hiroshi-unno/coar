(* Two references with different content invariants are passed to an external of unknown meaning.
   Read as storing nothing in them (cgen_config.external_calls = External_no_effect, with
   references carrying content invariants), each call keeps the invariant of the reference it is
   given, so both assertions hold: valid.  Under the default reading (External_havoc_arguments) the
   external may store any integer in each, and the assertion is not provable
   (external_reference_havoc_invariant_lost_unknown.ml is the same program). *)
external observe : int ref -> unit = "observe"

let main () =
  let r = ref 1 in
  let s = ref (-1) in
  observe r;
  observe s;
  assert (!r > 0 && !s < 0)

[@@@assert "typeof(main) <: unit -> unit"]
