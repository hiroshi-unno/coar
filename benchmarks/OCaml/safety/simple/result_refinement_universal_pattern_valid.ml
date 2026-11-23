(* Safe: main n returns ((), [n]), whose second component is never empty.
   The result refinement names u and v, bound by nothing, so they are
   universally quantified: the refinement says that every pair equal to the
   result has a non-empty second component.  Deciding it on a concrete
   result needs more than evaluation (here Z3 on the formula with the result
   substituted), and that decision was once answered wrongly for this shape
   (v typed int list in the pair and 'a list beside []), so a safe program
   was answered invalid.  A failing run of a result outside its type is now
   printed with the refinement rendered in OCaml, here
   match r with (u, v) -> v <> [], which a native replay evaluates on the
   result; it is true of ((), [0]), so such a run would be contradicted. *)
let main n = ((), [ n ])

[@@@assert "typeof(main) <: int -> {z: unit * int list | (z = Tuple(u, v) => v <> [])}"]
