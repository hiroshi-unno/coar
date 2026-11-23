(* Unno, Terauchi and Kobayashi, POPL 2013, Figure 2: app takes the closure
   before the integer it is applied to, so no refinement of app's function
   parameter can mention main's i, and the program has no refinement typing
   in a system whose predicates see only the variables in their scope.  With
   a ghost integer parameter before f (instantiated by i in main and by the
   ghost itself at the recursive call) it is typable: f : {u | u >= a} ->
   unit. *)
external nondet_bool : unit -> bool = "unknown"

let rec app f x = if nondet_bool () then app f (x + 1) else f x
let check x y = if x <= y then () else assert false
let main i = app (check i) i

[@@@assert "typeof(main) <: int -> unit"]
