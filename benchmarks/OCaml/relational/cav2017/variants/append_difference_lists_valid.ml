type int_list = Nil | Cons of int * int_list

let rec append xs ys =
  match xs with
  | Nil -> ys
  | Cons(x, l) -> Cons(x, append l ys)

(* Appending difference lists: the difference lists x1 - y1 (of the elements
   xs, x1 = append xs y1) and y1 - y2 (of the elements ys, y1 = append ys y2)
   concatenate to x1 - y2, whose elements are append xs ys. *)
[@@@property
"forall xs ys x1 y1 y2 r r'.
   append xs y1 = x1 => append ys y2 = y1 => append r y2 = x1 =>
   append xs ys = r' => r = r'"]
