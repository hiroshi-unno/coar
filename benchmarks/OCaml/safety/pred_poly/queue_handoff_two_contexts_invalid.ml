(* The twin of queue_handoff_two_contexts_valid.ml: the same handoff, with
   nothing relating the two contexts.  The dequeueing context expects a
   positive value, and the enqueueing context guarantees only that the
   value is [u], so the expectation fails at [u = 0] ([main 0] returns 0).
   expected: unsat *)
let add_to_queue (produce : unit -> int) = produce ()
let get_next (k : int -> int) (stored : int) = k stored

let main (u : int) =
  let q = add_to_queue (fun () -> u) in
  get_next (fun x -> x) q

[@@@assert "typeof(main) <: int -> {r: int | r > 0}"]
