(* A function-typed field whose argument is the datatype itself (a negative
   self-reference): the stored function requires a positive N, and is applied to N 0.
   expected: unsat *)
type d = N of int | F of (d -> int)

let main () =
  let g = F (fun x -> match x with N k -> assert (k > 0); k | F _ -> 0) in
  match g with F f -> f (N 0) | N _ -> 0

[@@@assert "typeof(main) <: unit -> int"]
