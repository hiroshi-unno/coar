(* main counts upwards for ever: every run of main is infinite, so the
   infinite-trace effect false does not hold.  No call repeats in an equal
   environment (the argument grows), so a looping run does not exist and the
   looping-run witness cannot show the violation; the expected answer is
   unknown until a witness for non-looping divergence exists. *)
external event_a : unit -> unit = "unknown"

[@@@rtype "event_a :: unit -> (unit & x. x=ev(a), y. false)"]

let rec up (n : int) : int =
  event_a ();
  up (n + 1)

let main n = up n

[@@@assert "typeof(main) <: int -> (int & x. true, y. false)"]
