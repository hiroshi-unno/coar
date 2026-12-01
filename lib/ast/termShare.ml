(* Walking a term once per value rather than once per occurrence.

   A term built by substitution -- arguments passed into a body, a [let]
   definition put in at each use -- is a small graph of shared values and a
   tree exponentially larger than it: a pass that recurses on the tree does
   work in the tree's size.  [cached c t walk] is [walk ()] for a compound
   term [t], with the result remembered in [c] and returned again when the
   very same value -- physically, an occurrence of a shared subterm -- is met
   again.

   Contract: [walk ()] is a function of [t] alone -- of no state that changes
   while [c] lives -- with no effect but its result (it neither draws a fresh
   name nor writes anything a later call reads); then the result returned is
   the one [walk ()] would return, and a walk that raises is not remembered.
   Keys are compared by physical identity and hashed by address, so a lookup
   costs a constant whatever the term's size.  A value the collector moved
   (a promotion, a compaction) is only missed and walked again, never
   confused with another.  A structurally equal copy is walked again too.
   Why identity and not structure: a structural key ([Stdlib.compare], a hash
   of the first nodes met breadth first) put the subterms of one deep chain
   -- distinct terms that agree near their roots -- into one bucket, and each
   probe compared down the chain: on a termination input whose ranking test
   converts 108 questions, conversion and datatype collection with such keys
   took 196 s against 2.7 s without the caches, over 80 % of the run's
   samples in the structural comparison, while the sharing these caches are
   for (substitution) is physical.
   The cache is consulted only after [after] compound terms of one walk, so
   a walk of ordinary size pays one counter per compound term.

   A cache belongs to one walk (one domain); it is made by [create] at the
   walk's start and dropped at its end. *)

open LogicOld

module Tbl = Stdlib.Hashtbl.Make (struct
  type t = Term.t

  let equal = Stdlib.( == )
  let hash = Common.Ext.Hashtbl.phys_hash
end)

let after = 2048

type 'a t = { tbl : 'a Tbl.t; mutable count : int }

let create () = { tbl = Tbl.create 0; count = 0 }

let cached (c : 'a t) (t : Term.t) (walk : unit -> 'a) : 'a =
  c.count <- c.count + 1;
  if c.count <= after then walk ()
  else
    match Tbl.find_opt c.tbl t with
    | Some r -> r
    | None ->
        let r = walk () in
        Tbl.replace c.tbl t r;
        r
