external nondet_bool : unit -> bool = "unknown"
[@@@rtype"nondet_bool::unit -> bool"]

let rec mult n m =
  if n <= 0 || m <= 0
  then 0
  else n + mult n (m-1)
let rec main n =
  if nondet_bool ()
  then main n
  else
  assert (n <= mult n n)

[@@@assert "typeof(main) <: int -> unit"]
