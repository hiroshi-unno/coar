(* A constructor that stores a reference: RCaml has no SMT sort for a
   reference, so the program is refused by name (never an internal failure). *)
type rlist = RNil | RCons of int * rlist ref

let rec rlen l = match !l with RNil -> 0 | RCons (_, tl) -> 1 + rlen tl

let main () =
  let l = ref (RCons (1, ref RNil)) in
  assert (rlen l >= 0)

[@@@assert "typeof(main) <: unit -> unit"]
