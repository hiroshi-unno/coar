(* As datatype_param_recursive_under_arrow_invalid.ml, but [use] calls the stored
   function at 1, which [pos] accepts.
   expected: sat *)
type 'a t = Leaf of ('a -> int) | Node of ('a t -> int)

let use (n : int t) = match n with Leaf f -> f 1 | Node _ -> 0

let pos (x : int) = assert (x > 0); x

let main () =
  let g = Node (fun s -> use s) in
  match g with Node h -> h (Leaf pos) | Leaf _ -> 0

[@@@assert "typeof(main) <: unit -> int"]
