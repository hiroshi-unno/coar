(* As datatype_param_getter_checker_invariant_valid.ml, but the getter returns n + 1.
   expected: unsat *)
type 'a cell = C of (unit -> 'a) * ('a -> int)
let main n = match C ((fun () -> n + 1), (fun x -> assert (x = n); x)) with C (get, check) -> check (get ())
[@@@assert "typeof(main) <: int -> int"]
