(* As datatype_param_stored_thunk_covariant_valid.ml with a wrong result.
   expected: unsat *)
type 'a box = B of (unit -> 'a)
let main n = match B (fun () -> n) with B t -> t ()
[@@@assert "typeof(main) <: (n: int) -> {z: int | z = n + 1}"]
