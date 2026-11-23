(* As function_field_both_polarities_checker_valid, without the guard: the assertion fails
   for a negative n.
   expected: unsat *)
type d = N of int | F of (d -> int)

let check (k : unit -> d) =
  let v = k () in
  (match v with N m -> assert (m >= 0) | F _ -> ());
  v

let main n =
  match check (fun () -> N n) with N m -> assert (m = n); m | F _ -> 0

[@@@assert "typeof(main) <: int -> int"]
