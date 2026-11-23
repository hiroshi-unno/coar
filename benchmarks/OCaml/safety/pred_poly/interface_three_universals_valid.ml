(* A definition checked once whose result depends on three universals under
   the full-universal encoding: the predicate [f] guarantees of its result
   and the refinements of the two first-order arguments [x] and [y].  The
   interface of [app2]'s result then has three premise conjuncts, which the
   full-universal encoding writes as a chain of three clauses through two
   auxiliary predicates rather than one clause whose skolemised premise
   expands into 2^3 clauses.  The one use passes "adds" to [u] and [u + 1],
   whose sum 2u + 1 exceeds 2u.
   expected: sat *)
let app2 (f : int -> int -> int) (x : int) (y : int) = f x y

let main (u : int) = assert (app2 (fun a b -> a + b) u (u + 1) > 2 * u)

[@@@assert "typeof(main) <: int -> unit"]
