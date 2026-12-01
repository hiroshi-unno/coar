(* On the empty list [find] calls its exception continuation, never [ok].
   The type assertion at the end states it: [ok]'s argument is refined by
   [false], so [main] has that type only if it never calls [ok]. *)
type list = Nil | Cons of int * list
type exc = Not_found

let rec find p l ok exc =
  match l with
  | Nil -> exc Not_found
  | Cons(x,l) -> if p x then ok x else find p l ok exc

let main p l ok exc =
  if l = Nil then
    find p l ok exc
  else ()

[@@@assert
"typeof(main) <: (p: int -> bool) -> (l: list) ->
                (ok: (r: {r: int | false}) -> unit) -> (exc: exc -> unit) -> unit"]
