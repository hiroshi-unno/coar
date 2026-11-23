(* The false twin of builtin_list_length_valid.ml: a list built by [n]
   recursive conses has length [n], so asserting [n + 1] fails for every
   [n >= 0]. *)
let rec make n = if n <= 0 then [] else n :: make (n - 1)

let rec length (l : int list) = match l with [] -> 0 | _ :: t -> 1 + length t

let main n = if n >= 0 then assert (length (make n) = n + 1)

[@@@assert "typeof(main) <: int -> unit"]
