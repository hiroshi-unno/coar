(* The nondeterministic-choice idiom: an external nondet_int : unit -> int is read as an oracle, each
   call any integer, so two draws may differ and the assertion fails.  Read as a pure function (the
   configuration value external_determinism = Pure, or [@@pure]) it would be a constant and the
   program would be reported valid, which is wrong for this idiom; that is why the default is the
   oracle reading. *)
external nondet_int : unit -> int = "unknown"

let main () =
  let x = nondet_int () in
  let y = nondet_int () in
  assert (x = y)

[@@@assert "typeof(main) <: unit -> unit"]
