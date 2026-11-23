(* A cell written once after its allocation and read back: safe, but a cell
   typed by one invariant fixed at its allocation must admit both the initial
   0 and the written 1, so the read cannot be shown to give 1 (no strong
   update).  A refinement type checker of that kind answers unknown here,
   never a counterexample.
   expected: sat *)
let main () =
  let r = ref 0 in
  r := 1;
  assert (!r = 1)

[@@@assert "typeof(main) <: unit -> unit"]
