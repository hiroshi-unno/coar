(* A handled computation whose value is a function, applied by the return
   clause: the return clause binds a function-typed value, the third place
   where a ghost code of a function-typed result could be narrowed.  The
   result is [n + 1], so the assertion claiming [n] is refuted. *)

type _ Effect.t += Get : (int -> int) Effect.t

let main (n : int) =
  match (let g = Effect.perform Get in fun (z : int) -> g z + 1) with
  | f -> f n
  | effect Get, k -> Effect.Deep.continue k (fun (z : int) -> z)

[@@@assert "typeof(main) <: (n: int) -> {z: int | z = n}"]
