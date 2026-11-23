(* The twin of partial_application_failing_before_empty_domain_invalid.ml whose
   first application never fails: [f x] returns a function for every [x], and
   on the positive arguments the second domain admits it never raises [E]. *)
exception E

let f x =
  assert (x = x);
  fun y -> if y = 0 then raise E else y

[@@@assert "typeof(f) <: (x:int) -> (y:{y:int | x > 0 && y > 0}) -> int"]
