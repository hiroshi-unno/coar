(* OCaml's own exceptions, read by RCaml as operations whose handler clause
   takes no continuation.  [g]'s handler names only [Low]; [High], which [f]
   raises for every positive argument, is not caught there and unwinds to
   [main]'s handler, whose assertion holds because [High] is raised only for
   positive arguments.  A [Low] never reaches [main]. *)
exception Low
exception High

let f x = if x > 0 then raise High else x

let g x = try f x with Low -> 1

let main x = try g x with High -> assert (x > 0); 0 | Low -> assert false; 0

[@@@assert "typeof(main) <: int -> int"]
