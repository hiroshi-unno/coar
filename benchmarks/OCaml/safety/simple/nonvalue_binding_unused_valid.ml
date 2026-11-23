(* A binding whose bound expression can fail, and whose name is never used.
   [make n] asserts [n >= 0] before returning a function, so evaluating the
   binding is where the assertion is checked; generalising the name's type
   must not move that check to the uses, of which there are none.  Here the
   argument is 1 and the assertion holds.
   expected: sat *)
let make n =
  assert (n >= 0);
  fun (x : int) -> x + n

let main u =
  let _h = make 1 in
  assert (u = u)

[@@@assert "typeof(main) <: int -> unit"]
