(* [raise Exit] is never reached ([n > 0 && n < 0] is false), so no exception
   escapes [main], whose asserted type performs no operation. *)
let main n = if n > 0 && n < 0 then raise Exit else ()

[@@@assert "typeof(main) <: int -> unit"]
