(* main calls [step 1] once per round of a terminating recursion: equal
   calls, but each returns before the next is made, so no call recurs
   within its own evaluation and no run is infinite.  A looping-run search
   must not report these repeated calls as a loop. *)
external event_a : unit -> unit = "unknown"

[@@@rtype "event_a :: unit -> (unit & x. x=ev(a), y. false)"]

let step (d : int) : int =
  event_a ();
  d

let rec down (n : int) : int = if n <= 0 then 0 else down (n - step 1)

let main n = down n

[@@@assert "typeof(main) <: int -> (int & x. true, y. false)"]
