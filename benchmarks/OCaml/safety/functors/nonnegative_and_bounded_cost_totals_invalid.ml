(* An unsat twin of nonnegative_and_nonpositive_totals_valid.ml: Y's cost is only
   bounded above by 1, so a module whose cost is 1 everywhere makes the total
   cost of a one-element list positive (for instance b = int, c _ = 1, with
   X's weight 0).  Each contract mentions only its own module's member.
   expected: unsat *)
module type WEIGHT = sig
  type a
  val w : a -> int
end
[@@contract "(forall ((x a)) (>= (w x) 0))"]

module type COST_AT_MOST_ONE = sig
  type b
  val c : b -> int
end
[@@contract "(forall ((y b)) (<= (c y) 1))"]

module Totals (X : WEIGHT) (Y : COST_AT_MOST_ONE) = struct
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
