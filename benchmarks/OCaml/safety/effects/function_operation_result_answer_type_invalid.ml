(* An operation whose result is a function, under a handler that modifies
   the answer type (the handled computation becomes a function of a state
   [s]): the middle answer type of the [let] is read with the function bound.
   The handler resumes with [fun z -> z + s] and the state is [n], so the
   result is [n] and the assertion claiming [n + 1] is refuted. *)

type _ Effect.t += Get : (int -> int) Effect.t

let main (n : int) =
  (match (let f = Effect.perform Get in f 0) with
   | r -> fun (_s : int) -> r
   | effect Get, k ->
       fun (s : int) -> Effect.Deep.continue k (fun (z : int) -> z + s) s)
    n

[@@@assert "typeof(main) <: (n: int) -> {z: int | z = n + 1}"]
