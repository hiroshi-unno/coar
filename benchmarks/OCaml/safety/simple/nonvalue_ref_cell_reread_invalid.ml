(* A closure over a reference cell, bound by a non-value binding: the first
   call stores 1 in the cell, so the second call returns 1.
   expected: unsat *)
let f =
  let r = ref 0 in
  fun ((w : bool), (v : int)) -> if w then (r := v; 0) else !r

let main () =
  let _ = f (true, 1) in
  assert (f (false, 0) = 0)

[@@@assert "typeof(main) <: unit -> unit"]
