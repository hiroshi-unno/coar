(* As function_field_both_polarities_returned_valid, with the client asserting a value the
   thunk does not produce.
   expected: unsat *)
type d = N of int | F of (d -> int)

let apply (k : unit -> d) = k ()

let main n = match apply (fun () -> N n) with N m -> assert (m = n + 1); m | F _ -> 0

[@@@assert "typeof(main) <: int -> int"]
