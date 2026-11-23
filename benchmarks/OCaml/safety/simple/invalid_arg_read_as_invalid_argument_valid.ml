(* [invalid_arg s] read as [raise (Invalid_argument s)]: [check] raises for
   negative arguments only, and the escape is excluded by the argument's
   refinement, so [check] returns a non-negative result on non-negative
   arguments.  (Until the exception rewrite this program was the pin of an
   unmodelled library value.) *)
let check n = if n < 0 then invalid_arg "negative" else n

let main n = try check n with Invalid_argument _ -> assert (n < 0); 0

[@@@assert "typeof(main) <: int -> { r : int | r >= 0 }"]
