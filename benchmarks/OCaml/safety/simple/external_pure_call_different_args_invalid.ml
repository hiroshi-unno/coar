(* A pure external agrees with itself only on equal arguments: f x and f (x + 1) may differ (f the
   identity), so the assertion fails although f is declared pure with [@@pure]. *)
external f : int -> int = "unknown" [@@pure]

let main x = assert (f x = f (x + 1))

[@@@assert "typeof(main) <: int -> unit"]
