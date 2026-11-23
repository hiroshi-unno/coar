(* The twin of rec_iterate_valid.ml: with [n <= 0] the result is [x] itself,
   so [r > x] fails (for instance at [main 0 0]).
   expected: unsat *)
let rec iterate (f : int -> int) (n : int) (x : int) =
  if n <= 0 then x else iterate f (n - 1) (f x)

let main n x =
  let r = iterate (fun z -> z + 1) n x in
  assert (r > x)

[@@@assert "typeof(main) <: int -> int -> unit"]
