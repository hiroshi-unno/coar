(* A function-typed field of a datatype without type parameters (contra occurrence).  Its
   refinement travels only with function_field_refinement = Field_parameters; otherwise the
   field has its simple type and a sat twin is answered unknown.
   expected: unsat *)
type box = B of (int -> int)
let main n = match B (fun x -> assert (x = n); x) with B f -> f (n + 1)
[@@@assert "typeof(main) <: int -> int"]
