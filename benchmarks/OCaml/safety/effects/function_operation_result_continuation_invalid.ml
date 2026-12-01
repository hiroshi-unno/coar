(* An operation whose result is a function, bound by a [let] and applied in
   the continuation that the handler resumes.  The continuation's answer type
   is read at the operation's result type, the second place where a ghost
   code of a function-typed result could be narrowed.  The result is [n + 1],
   so the assertion claiming [n] is refuted. *)

type _ Effect.t += Get : (int -> int) Effect.t

let main (n : int) =
  match (let f = Effect.perform Get in f n + 1) with
  | r -> r
  | effect Get, k -> Effect.Deep.continue k (fun (z : int) -> z)

[@@@assert "typeof(main) <: (n: int) -> {z: int | z = n}"]
