(* [drain r] calls [drain r] again on the same reference, but only after
   writing [false] into it, so the second call returns at once: no run is
   infinite.  The two calls are equal as calls (one reference) and differ
   only in the store, so a looping-run search must not report them. *)
external event_a : unit -> unit = "unknown"

[@@@rtype "event_a :: unit -> (unit & x. x=ev(a), y. false)"]

let rec drain (r : bool ref) : int =
  event_a ();
  if !r then (
    r := false;
    drain r)
  else 0

let main () = drain (ref true)

[@@@assert "typeof(main) <: unit -> (int & x. true, y. false)"]
