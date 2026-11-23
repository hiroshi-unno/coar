(* A functor over two independent integer modules: X offers a strictly
   increasing step f, Y a weight g that is never negative.  Iterating f never
   goes below the start, and summing g over 1..n never goes below zero.  The
   invariant of [climb] needs only X.f and that of [sum] only Y.g, and each
   contract mentions only its own module's member, so the two can be given
   dependency sets {X.f} and {Y.g} without changing the answer.
   expected: sat *)
module type INC = sig
  val f : int -> int
end
[@@contract "(forall ((x Int)) (> (f x) x))"]

module type NONNEG = sig
  val g : int -> int
end
[@@contract "(forall ((x Int)) (>= (g x) 0))"]

module Pair (X : INC) (Y : NONNEG) = struct
  let rec climb n x = if n <= 0 then x else climb (n - 1) (X.f x)
  let rec sum n acc = if n <= 0 then acc else sum (n - 1) (acc + Y.g n)

  let main n x =
    assert (climb n x >= x);
    assert (sum n 0 >= 0)

  [@@@assert "typeof(main) <: int -> int -> unit"]
end
