(* The sibling of parameterised_abbreviation_of_reference_valid.ml with a
   false assertion: the top of the stack after pushing [x] is [x], not
   [x + 1].  A program declaring a type abbreviation is solved, and a
   counterexample is found. *)
type 'a stack = 'a list ref

let push (s : int stack) x = s := x :: !s
let top (s : int stack) = match !s with [] -> 0 | y :: _ -> y

let main x =
  let s : int stack = ref [] in
  push s x;
  top s

[@@@assert "typeof(main) <: (x:int) -> {z:int | z = x + 1}"]
