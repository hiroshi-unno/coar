(* The asserted type says [main] returns [unit], while [main] returns an
   [int]: the assertion is not a type of the program, and it is refused with
   a message naming both, rather than stopping on an internal failure. *)
let main n = n + 1

[@@@assert "typeof(main) <: int -> unit"]
