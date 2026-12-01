(* main counts down from its argument and calls the external [tick], which
   has no annotation, once per step.  The countdown terminates, so every run
   is finite provided each call of [tick] returns: valid when an external is
   read as returning (cgen_config.external_return = Returns), and not
   provable under the default reading, where a call of an external may run
   forever and is then an infinite run made by the library alone. *)
external tick : unit -> unit = "unknown"

let rec down (n : int) : int =
  if n <= 0 then 0
  else (
    tick ();
    down (n - 1))

let main n = down n

[@@@assert "typeof(main) <: int -> (int & x. true, y. false)"]
