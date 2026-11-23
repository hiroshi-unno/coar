(* main draws a number and spins on it while it is zero; the draw 0 makes
   the call [spin 0] call [spin 0] again, with nothing changed in between, so
   that run never ends and the infinite-trace effect false does not hold.
   A looping run is its witness: the draw is in the stem, the loop makes no
   draw. *)
external event_a : unit -> unit = "unknown"

[@@@rtype "event_a :: unit -> (unit & x. x=ev(a), y. false)"]

let rec spin (x : int) : int =
  event_a ();
  if x = 0 then spin x else x

let main () = spin (Random.int 3)

[@@@assert "typeof(main) <: unit -> (int & x. true, y. false)"]
