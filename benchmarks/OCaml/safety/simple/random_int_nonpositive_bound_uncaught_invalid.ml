(* Random.int on a bound that is not positive raises Invalid_argument in
   OCaml; with no handler the exception escapes and the run fails.  (Until
   2026-11-20 RCaml read such a call as never returning, under which this
   program was vacuously safe.) *)
let pick n = Random.int n

let main n = pick n + 1

[@@@assert "typeof(main) <: int -> int"]
