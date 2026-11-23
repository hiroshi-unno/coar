(* A recursive higher-order function: [iterate f n x] applies [f] to [x]
   [n] times.  What [f] guarantees of its result is the predicate [iterate]
   is polymorphic in; the recursive call passes [f] on unchanged, which is
   what a monomorphic recursive type requires.  The use instantiates it with
   "adds one", so the result is at least [x].
   expected: sat *)
let rec iterate (f : int -> int) (n : int) (x : int) =
  if n <= 0 then x else iterate f (n - 1) (f x)

let main n x =
  let r = iterate (fun z -> z + 1) n x in
  assert (r >= x)

[@@@assert "typeof(main) <: int -> int -> unit"]
