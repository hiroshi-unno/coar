(* A functor of two parameters verified once: for every pair of modules X and
   Y of the signature STEP (an abstract state type, a family of start states,
   a step function and a predicate good that holds of every start state and
   is preserved by step), running each module's step any number of times
   from one of its start states ends in a good state.  The loop invariant of
   [run_x] needs only X's members and that of [run_y] only Y's: each
   parameter's contract mentions that parameter's members alone, so the two
   invariants can be given dependency sets over X and over Y respectively
   without changing the answer.
   expected: sat *)
module type STEP = sig
  type t
  val init : int -> t
  val step : t -> t
  val good : t -> bool
end
[@@contract
  "(and (forall ((k Int)) (good (init k))) (forall ((s t)) (=> (good s) (good (step s)))))"]

module Run2 (X : STEP) (Y : STEP) = struct
  let rec run_x n s = if n <= 0 then s else run_x (n - 1) (X.step s)
  let rec run_y n s = if n <= 0 then s else run_y (n - 1) (Y.step s)

  let main n m =
    assert (X.good (run_x n (X.init n)));
    assert (Y.good (run_y m (Y.init m)))

  [@@@assert "typeof(main) <: int -> int -> unit"]
end
