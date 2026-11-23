(* nonvalue_ref_cell_reread_invalid.ml with a cell whose content type is
   polymorphic-looking ('_weak list, fixed to int list by the uses): the first
   call stores [1], so the second call returns 1.
   expected: unsat *)
let f =
  let r = ref [] in
  fun ((w : bool), (v : int)) ->
    if w then (r := [ v ]; 0)
    else match !r with [] -> 0 | x :: _ -> x

let main () =
  let _ = f (true, 1) in
  assert (f (false, 0) = 0)

[@@@assert "typeof(main) <: unit -> unit"]
