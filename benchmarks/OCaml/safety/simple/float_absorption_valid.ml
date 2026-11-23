(* Safe in IEEE double arithmetic, false over the reals: 1e16 + 1 rounds to
   1e16, since the spacing of doubles at 1e16 is 2.  A refutation of the
   constraints, which read floats as reals, is no failing run here, so the
   answer must not be invalid. *)
let main () =
  let x = 1e16 in
  assert (x +. 1.0 = x)

[@@@assert "typeof(main) <: unit -> unit"]
