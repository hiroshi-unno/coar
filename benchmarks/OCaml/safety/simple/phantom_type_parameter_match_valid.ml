(* A datatype whose type parameter no field holds (['a] is phantom), matched in
   a local function on a value whose ['a] nothing fixes.  The parameter stays a
   type variable until the solver's sorts are made concrete, and every symbol
   of the datatype has to follow it: the tester of [Done], the constructor
   [Next] whose field refers back to [r] under an arrow, the unknowns of
   [loop] and the problem's datatype declarations.  [loop] counts the [Next]s,
   so [c >= 0] holds.
   expected: valid *)
type 'a r = Done | Next of int * (unit -> 'a r)

let build m = if m > 0 then Next (m, fun () -> Done) else Done

let main m =
  let rec loop r = match r with Done -> 0 | Next (n, k) -> 1 + loop (k ()) in
  let c = loop (build m) in
  assert (c >= 0)

[@@@assert "typeof(main) <: int -> unit"]
