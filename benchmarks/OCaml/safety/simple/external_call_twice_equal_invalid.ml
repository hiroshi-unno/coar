(* An external with no attribute is read as an oracle: each call returns some integer, independently
   of the other calls, so two calls with equal arguments may differ and the assertion fails (a run
   where the first call returns 0 and the second 1).  The pure twin is
   external_pure_call_twice_equal_valid.ml. *)
external f : int -> int = "unknown"

let main x = assert (f x = f x)

[@@@assert "typeof(main) <: int -> unit"]
