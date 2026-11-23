(* The program of [phantom_type_parameter_match_valid.ml] with a failing
   assertion: for [m > 0], [build m] holds one [Next], so [c = 1].
   expected: invalid *)
type 'a r = Done | Next of int * (unit -> 'a r)

let build m = if m > 0 then Next (m, fun () -> Done) else Done

let main m =
  let rec loop r = match r with Done -> 0 | Next (n, k) -> 1 + loop (k ()) in
  let c = loop (build m) in
  assert (c = 0)

[@@@assert "typeof(main) <: int -> unit"]
