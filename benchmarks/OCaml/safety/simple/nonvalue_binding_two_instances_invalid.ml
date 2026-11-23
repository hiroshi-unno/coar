(* The twin of nonvalue_binding_two_instances_valid.ml: the second use adds
   two, which is not above [u + 2].
   expected: unsat *)
let make () = fun (f : int -> int) (x : int) -> f x

let main u =
  let h = make () in
  let a = h (fun z -> z + 1) u in
  let b = h (fun z -> z + 2) u in
  assert (a > u && b > u + 2)

[@@@assert "typeof(main) <: int -> unit"]
