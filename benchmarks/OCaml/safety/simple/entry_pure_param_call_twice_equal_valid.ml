(* The entry point's function parameter is annotated pure: two calls with equal arguments return equal
   results, so the assertion holds for every pure f.  An unannotated function parameter is read as an
   oracle that may answer each call independently, under which the assertion is not provable. *)
let main f x = assert (f x = f x)

[@@@assert "typeof(main) <: (f : pure int -> int) -> int -> unit"]
