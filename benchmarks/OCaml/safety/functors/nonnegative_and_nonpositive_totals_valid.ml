(* A functor over two modules with abstract types of their own: X offers a
   weight on its type a that is never negative, Y a cost on its type b that is
   never positive.  The total weight of a list of a's is not negative and the
   total cost of a list of b's is not positive.  The invariants of [total_x]
   need only X.w and those of [total_y] only Y.c, and each contract mentions
   only its own module's member.
   expected: sat *)
module type WEIGHT = sig
  type a
  val w : a -> int
end
[@@contract "(forall ((x a)) (>= (w x) 0))"]

module type COST = sig
  type b
  val c : b -> int
end
[@@contract "(forall ((y b)) (<= (c y) 0))"]

module Totals (X : WEIGHT) (Y : COST) = struct
  let rec total_x l = match l with
    | [] -> 0
    | z :: zs -> X.w z + total_x zs
  let rec total_y l = match l with
    | [] -> 0
    | z :: zs -> Y.c z + total_y zs

  let main x y =
    assert (total_x [x; x] >= 0);
    assert (total_y [y] <= 0)

  [@@@assert "typeof(main) <: a -> b -> unit"]
end
