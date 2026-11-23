(* An unsat twin of increasing_climb_nonnegative_sum_valid.ml: Y's weight is
   only bounded below by -1, so a module whose weight is -1 everywhere makes
   the sum over 1..n negative for n >= 1 (for instance g x = -1 at n = 1).
   Each contract mentions only its own module's member.
   expected: unsat *)
module type INC = sig
  val f : int -> int
end
[@@contract "(forall ((x Int)) (> (f x) x))"]

module type BOUNDED_BELOW = sig
  val g : int -> int
end
[@@contract "(forall ((x Int)) (>= (g x) (- 1)))"]

module Pair (X : INC) (Y : BOUNDED_BELOW) = struct
  let rec climb n x = if n <= 0 then x else climb (n - 1) (X.f x)
  let rec sum n acc = if n <= 0 then acc else sum (n - 1) (acc + Y.g n)

  let main n x =
    assert (climb n x >= x);
    assert (sum n 0 >= 0)

  [@@@assert "typeof(main) <: int -> int -> unit"]
end
