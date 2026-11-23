(* A try inside a recursive function (as in fact_notpos of PEPM 2013): each
   recursive call raises [NotPositive] once its argument reaches 0, and the
   innermost enclosing handler turns it into 1, so only a call of [fact] on
   a non-positive argument lets [NotPositive] escape to [main], whose handler
   claims a negative argument: false at 0. *)
exception NotPositive

let rec fact n =
  if n <= 0 then raise NotPositive
  else try n * fact (n - 1) with NotPositive -> 1

let main n = try fact n with NotPositive -> assert (n < 0); 0

[@@@assert "typeof(main) <: int -> int"]
