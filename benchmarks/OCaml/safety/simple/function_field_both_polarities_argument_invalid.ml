(* As function_field_both_polarities_argument_valid, with the value built from a different
   integer than the function argument asserts.
   expected: unsat *)
type d = N of int | F of (d -> int)

let apply (k : d -> int) (x : d) = k x

let main n =
  apply (fun y -> match y with N m -> assert (m = n); m | F _ -> 0) (N (n + 1))

[@@@assert "typeof(main) <: int -> int"]
