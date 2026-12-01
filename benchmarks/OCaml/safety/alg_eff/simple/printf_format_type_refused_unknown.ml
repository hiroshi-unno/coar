(* A program that prints with Printf: the type of the format argument is a
   library type applied to arguments, which RCaml does not read, so the
   program is refused by name, one error line and status 1 (never an uncaught
   exception). *)
let main x =
  Printf.printf "%d\n" x;
  x

[@@@assert "typeof(main) <: (x:int) -> {z:int | z = x}"]
