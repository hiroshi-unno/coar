(* The unsafe twin: the one use passes 0, so [check]'s own assertion
   [x > 0] fails.
   expected: unsat *)
let check (f : int -> int) (x : int) =
  assert (x > 0);
  f x

let main () = assert (check (fun y -> y + 1) 0 > 0)

[@@@assert "typeof(main) <: unit -> unit"]
