(* The unsafe twin of rec_argument_from_recursive_result_valid.ml: the
   second use passes the identity, which answers 0 at 0, so [f x > x]
   fails at the base case.
   expected: unsat *)
let rec down (f : int -> int) (x : int) =
  if x <= 0 then (assert (f x > x); f x - 1) else down f (down f (x - 1))

let main () =
  let r1 = down (fun y -> y + 1) 0 in
  let r2 = down (fun y -> y) 3 in
  assert (r1 <= 0 && r2 <= 0)

[@@@assert "typeof(main) <: unit -> unit"]
