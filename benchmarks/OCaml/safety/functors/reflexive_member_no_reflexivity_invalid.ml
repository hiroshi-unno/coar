(* An unsat twin of reflexive_member_nonnegative_total_valid.ml: X's equality
   is no longer stated reflexive, so a module whose equality answers false
   everywhere makes the membership assertion fail (for instance a = int,
   eq _ _ = false, with Y's weight 0).  Each contract mentions only its own
   module's member (X's contract is now empty).
   expected: unsat *)
module type EQ_ANY = sig
  type a
  val eq : a -> a -> bool
end

module type WEIGHT = sig
  type b
  val w : b -> int
end
[@@contract "(forall ((y b)) (>= (w y) 0))"]

module MemTotal (X : EQ_ANY) (Y : WEIGHT) = struct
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
