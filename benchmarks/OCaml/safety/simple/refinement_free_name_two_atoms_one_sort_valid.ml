(* Safe: main n returns ((), []), whose second component is empty.
   The result refinement names u and v, bound by nothing, so they are
   universally quantified, and v occurs in two atoms: in the pair, where its
   sort is int list, and beside [], whose element sort is open.  The two
   occurrences are one variable of sort int list.  Typed atom by atom they
   were two variables, and the formula with the result substituted,
   ((), []) = (u, v) => v = [], then read as v' = [] for a v' unrelated to
   v, which is not valid: a search for a failing run took this safe
   program's run as one and answered invalid. *)
let main (n : int) = ((), [])

[@@@assert "typeof(main) <: int -> {z: unit * int list | (z = Tuple(u, v) => v = [])}"]
