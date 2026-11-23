(* An unsat twin of two_step_runs_invariant_valid.ml: the second parameter's
   signature STEP_PRESERVED states that step preserves good but no longer
   that good holds of the start states, so a module Y whose start state is
   not good makes the second assertion fail with no step taken (for
   instance t = int, init k = 0, step s = s, good s = (s = 1), at m = 0).
   Each parameter's contract mentions only that parameter's members.
   expected: unsat *)
module type STEP = sig
  type t
  val init : int -> t
  val step : t -> t
  val good : t -> bool
end
[@@contract
  "(and (forall ((k Int)) (good (init k))) (forall ((s t)) (=> (good s) (good (step s)))))"]

module type STEP_PRESERVED = sig
  type t
  val init : int -> t
  val step : t -> t
  val good : t -> bool
end
[@@contract "(forall ((s t)) (=> (good s) (good (step s))))"]

module Run2 (X : STEP) (Y : STEP_PRESERVED) = struct
  let rec run_x n s = if n <= 0 then s else run_x (n - 1) (X.step s)
  let rec run_y n s = if n <= 0 then s else run_y (n - 1) (Y.step s)

  let main n m =
    assert (X.good (run_x n (X.init n)));
    assert (Y.good (run_y m (Y.init m)))

  [@@@assert "typeof(main) <: int -> int -> unit"]
end
