(* A function-typed field of a datatype without type parameters (inv occurrence).  Its
   refinement travels only with function_field_refinement = Field_parameters; otherwise the
   field has its simple type and a sat twin is answered unknown.
   expected: unsat *)
type cell = C of (unit -> int) * (int -> int)
let main n = match C ((fun () -> n + 1), (fun x -> assert (x = n); x)) with C (get, check) -> check (get ())
[@@@assert "typeof(main) <: int -> int"]
