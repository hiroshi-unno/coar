(* The safe twin of datatype_param_stored_function_contravariant_invalid.ml:
   [apply] calls the stored function only away from the input where it
   fails, so a contravariant comparison of the parameter must still prove it.
   expected: sat *)
type 'a box = B of ('a -> int)

let apply b n = match b with B g -> if n <> 7340033 then g n else 0
let main n = apply (B (fun x -> assert (x <> 7340033); x)) n

[@@@assert "typeof(main) <: int -> int"]
