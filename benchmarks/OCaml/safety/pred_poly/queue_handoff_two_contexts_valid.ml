(* A value handed off between two contexts, as through a one-element queue:
   [add_to_queue] stores what its producer returns, [get_next] resumes a
   continuation with what was stored.  Each is checked once for every
   behaviour of its own functional argument, so the producer side is
   polymorphic in what the producer guarantees and the consumer side in
   what the continuation guarantees, and neither definition observes the
   other's predicate: the two dependency sets are incomparable ({producer}
   and {continuation}), a dependency structure rather than a linear prefix.
   The handoff itself is made by the client, which passes the stored value
   on, and the dequeueing context's expectation is the specification of
   [main]'s result.
   Safe because the client establishes the agreement between the two
   contexts: the value it enqueues is [u], the continuation is the
   identity, so the dequeued value is the enqueued one and equals [u].
   expected: sat *)
let add_to_queue (produce : unit -> int) = produce ()
let get_next (k : int -> int) (stored : int) = k stored

let main (u : int) =
  let q = add_to_queue (fun () -> u) in
  get_next (fun x -> x) q

[@@@assert "typeof(main) <: (u: int) -> {r: int | r = u}"]
