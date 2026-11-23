(* The cell is allocated inside a function [make] and read and written only
   through two closures; the binding [f = make ()] is not a value.  The first
   call of [f] stores 1, so the second returns 1.
   expected: unsat *)
let make () =
  let r = ref 0 in
  let set (v : int) = r := v in
  let get () = !r in
  fun (w : bool) (v : int) -> if w then (set v; 0) else get ()

let f = make ()

let main () =
  let _ = f true 1 in
  assert (f false 0 = 0)

[@@@assert "typeof(main) <: unit -> unit"]
