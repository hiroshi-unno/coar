(* A match that falls through raises Match_failure in OCaml, and a handler
   can catch it: [get None] falls through, and [main]'s handler then answers
   0, so [main] never returns a negative number. *)
let get o = match o with Some v -> v

let main x = try get (if x >= 0 then Some x else None) with Match_failure _ -> 0

[@@@assert "typeof(main) <: int -> {r: int | r >= 0}"]
