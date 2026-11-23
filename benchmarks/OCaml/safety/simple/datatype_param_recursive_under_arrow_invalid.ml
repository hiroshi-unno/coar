(* A parameterised datatype referenced recursively under an arrow ([Node]'s
   field takes an ['a t]): the field's sort names the datatype being declared,
   and a match against [Node] has to instantiate it at the scrutinee's
   parameter.  [use] calls the stored function [pos] at -1, so main fails.
   expected: unsat *)
type 'a t = Leaf of ('a -> int) | Node of ('a t -> int)

let use (n : int t) = match n with Leaf f -> f (-1) | Node _ -> 0

let pos (x : int) = assert (x > 0); x

let main () =
  let g = Node (fun s -> use s) in
  match g with Node h -> h (Leaf pos) | Leaf _ -> 0

[@@@assert "typeof(main) <: unit -> int"]
