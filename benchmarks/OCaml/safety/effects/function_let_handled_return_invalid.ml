(* A function value bound by a [let] inside a handled computation whose
   handler has a return clause only (the operation is never performed).  A
   type system that packs a function-typed result with an existential ghost
   code and lets subtyping change the ghost witness can type the handled
   computation with a bound read at the old witness; this program checks
   that the result is the body's own value.  The result is [n + 1], so the
   assertion claiming [n] is refuted. *)

type _ Effect.t += Get : (int -> int) Effect.t

let main (n : int) =
  match (let x = (fun (z : int) -> z) in x n + 1) with
  | r -> r
  | effect Get, k -> Effect.Deep.continue k (fun (z : int) -> z)

[@@@assert "typeof(main) <: (n: int) -> {z: int | z = n}"]
