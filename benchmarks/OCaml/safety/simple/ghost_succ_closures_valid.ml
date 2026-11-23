(* Unno, Terauchi and Kobayashi, POPL 2013, Figure 3: app3 builds the
   closures succ^j (check i) and finally applies g to one of them; g is
   app i, which applies its closure to i.  No reordering of the arguments
   makes it typable without extra parameters, since app3's parameters are
   both functions; with a ghost integer before each function-typed
   parameter (instantiated by i) it is. *)
external nondet_bool : unit -> bool = "unknown"

let rec app3 f g = if nondet_bool () then app3 (succ f) g else g f
and succ f x = f (x + 1)

let app x f = f x
let check x y = if x <= y then () else assert false
let main i = app3 (check i) (app i)

[@@@assert "typeof(main) <: int -> unit"]
