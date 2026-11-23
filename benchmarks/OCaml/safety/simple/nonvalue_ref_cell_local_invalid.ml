(* nonvalue_ref_cell_reread_invalid.ml with the non-value binding local to
   [main] and a curried closure.
   expected: unsat *)
let main () =
  let f =
    let r = ref 0 in
    fun (w : bool) (v : int) -> if w then (r := v; 0) else !r
  in
  let _ = f true 1 in
  assert (f false 0 = 0)

[@@@assert "typeof(main) <: unit -> unit"]
