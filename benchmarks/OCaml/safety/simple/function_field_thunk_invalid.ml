(* A function-typed field of a datatype without type parameters (cov occurrence).  Its
   refinement travels only with function_field_refinement = Field_parameters; otherwise the
   field has its simple type and a sat twin is answered unknown.
   expected: unsat *)
type box = B of (unit -> int)
let main n = match B (fun () -> n) with B t -> t ()
[@@@assert "typeof(main) <: (n: int) -> {z: int | z = n + 1}"]
