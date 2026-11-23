(* Unsafe: main n returns ((), [n]), whose second component is not empty,
   while the result refinement says every pair equal to the result has an
   empty second component.  The twin of
   refinement_free_name_two_atoms_one_sort_valid.ml: v occurs in the pair and
   beside [], and with its two occurrences one variable the formula with the
   result substituted, ((), [n]) = (u, v) => v = [], is not valid for any n,
   so every run is a failing run and the answer is invalid. *)
let main n = ((), [ n ])

[@@@assert "typeof(main) <: int -> {z: unit * int list | (z = Tuple(u, v) => v = [])}"]
