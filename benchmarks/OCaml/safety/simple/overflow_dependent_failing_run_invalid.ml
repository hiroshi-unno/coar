(* Unsafe on RCaml's mathematical integers: the only admitted input is n = 2,
   f must return its argument, so y = 2 * big, which is not below big.  A
   native run fails the assertion too, but for another reason: 2 * big wraps
   to -2, which is not positive.  So the native run that fails is not a run on
   mathematical integers, and it is no evidence of the violation: the search
   for a failing run must not report it (its arithmetic leaves OCaml's native
   range), and a native replay of it must not count as confirming it.  The
   function argument puts the program outside the first-order fragment, so a
   refutation is no evidence either; the expected answer is unknown. *)
let big = 4611686018427387903

let main f n =
  let y = f (n * big) in
  assert (y < big && y > 0)

[@@@assert "typeof(main) <: ((x:int) -> {z:int | z = x}) -> {n:int | n = 2} -> unit"]
