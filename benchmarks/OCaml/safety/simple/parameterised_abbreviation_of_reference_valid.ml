(* A parameterised type abbreviation of a reference type
   ([type 'a stack = 'a list ref]) is an entry of the datatype environment with
   no datatype of its own: every use of it is expanded to the sort it
   abbreviates, and the entry is left out of the constraint problem.  The
   program is verified (it was refused, and before that failed with an
   uncaught "unknown dt: stack"). *)
type 'a stack = 'a list ref

let push (s : int stack) x = s := x :: !s
let top (s : int stack) = match !s with [] -> 0 | y :: _ -> y

let main x =
  let s : int stack = ref [] in
  push s x;
  top s

[@@@assert "typeof(main) <: (x:int) -> int"]
