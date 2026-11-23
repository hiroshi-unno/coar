(* nonvalue_ref_cell_reread_invalid.ml with the stored value an input that a
   search over small inputs does not reach: for n > 1000 the first call
   stores n, so the second call returns n > 1000.
   expected: unsat *)
let f =
  let r = ref 0 in
  fun ((w : bool), (v : int)) -> if w then (r := v; 0) else !r

let main (n : int) =
  let _ = f (true, n) in
  if n > 1000 then assert (f (false, 0) <= 1000)

[@@@assert "typeof(main) <: int -> unit"]
