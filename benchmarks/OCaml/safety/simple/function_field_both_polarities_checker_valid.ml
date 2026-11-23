(* A function that asserts a property of the value it receives (a field parameter at both
   polarities) and returns it: the assertion must hold at the use's instance, here guarded
   by n >= 0.
   expected: sat *)
type d = N of int | F of (d -> int)

let check (k : unit -> d) =
  let v = k () in
  (match v with N m -> assert (m >= 0) | F _ -> ());
  v

let main n =
  if n >= 0 then (match check (fun () -> N n) with N m -> assert (m = n); m | F _ -> 0)
  else 0

[@@@assert "typeof(main) <: int -> int"]
