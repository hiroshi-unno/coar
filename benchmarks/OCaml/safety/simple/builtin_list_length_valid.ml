(* The true twin of builtin_list_length_invalid.ml: the length of a built-in
   [list] made by recursive conses is never negative. *)
let rec make n = if n <= 0 then [] else n :: make (n - 1)

let rec length (l : int list) = match l with [] -> 0 | _ :: t -> 1 + length t

let main n = assert (length (make n) >= 0)

[@@@assert "typeof(main) <: int -> unit"]
