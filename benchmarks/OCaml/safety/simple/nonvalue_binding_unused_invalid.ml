(* The twin of nonvalue_binding_unused_valid.ml: the argument is -1, so the
   assertion in [make] fails when the binding is evaluated, although the
   bound name is never used.
   expected: unsat *)
let make n =
  assert (n >= 0);
  fun (x : int) -> x + n

let main u =
  let _h = make (-1) in
  assert (u = u)

[@@@assert "typeof(main) <: int -> unit"]
