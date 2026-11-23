(* A recursive definition whose recursive call passes, as its first-order
   argument, the result of an earlier recursive call: the requirement on
   the argument then depends on what the definition produces, not only on
   its universals.  Checking it once with that refinement universal would
   ask the obligation for every interpretation of the universals, which is
   stronger than copying, so the full-universal encoding keeps the
   refinement shared (one predicate for both uses).  [down] answers
   [f x - 1] at some [x <= 0], at most 0 for "adds one", which both uses
   pass, so both assertions hold.
   expected: sat *)
let rec down (f : int -> int) (x : int) =
  if x <= 0 then (assert (f x > x); f x - 1) else down f (down f (x - 1))

let main () =
  let r1 = down (fun y -> y + 1) 0 in
  let r2 = down (fun y -> y + 1) 3 in
  assert (r1 <= 0 && r2 <= 0)

[@@@assert "typeof(main) <: unit -> unit"]
