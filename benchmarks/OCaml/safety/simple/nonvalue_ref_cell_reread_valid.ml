(* The twin of nonvalue_ref_cell_reread_invalid.ml: the cell only ever holds
   0 or 1, so the second call returns a non-negative integer.
   expected: sat *)
let f =
  let r = ref 0 in
  fun ((w : bool), (v : int)) -> if w then (r := v; 0) else !r

let main () =
  let _ = f (true, 1) in
  assert (f (false, 0) >= 0)

[@@@assert "typeof(main) <: unit -> unit"]
