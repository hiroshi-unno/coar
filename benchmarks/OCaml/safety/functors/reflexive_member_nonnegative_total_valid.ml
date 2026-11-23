(* A functor over two modules with abstract types of their own: X offers a
   reflexive equality on its type a, Y a non-negative weight on its type b.
   Every element is a member of the singleton list holding it (by X's
   reflexivity), and the total weight of a list of b's is not negative (by
   Y's bound).  The invariants of [mem] need only X.eq and those of [total]
   only Y.w, and each contract mentions only its own module's member.
   expected: sat *)
module type EQ = sig
  type a
  val eq : a -> a -> bool
end
[@@contract "(forall ((x a)) (eq x x))"]

module type WEIGHT = sig
  type b
  val w : b -> int
end
[@@contract "(forall ((y b)) (>= (w y) 0))"]

module MemTotal (X : EQ) (Y : WEIGHT) = struct
  let rec mem x l = match l with
    | [] -> false
    | z :: zs -> if X.eq x z then true else mem x zs
  let rec total l = match l with
    | [] -> 0
    | z :: zs -> Y.w z + total zs

  let main x y =
    assert (mem x [x]);
    assert (total [y; y] >= 0)

  [@@@assert "typeof(main) <: a -> b -> unit"]
end
