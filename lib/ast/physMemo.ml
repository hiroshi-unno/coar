(* A memo keyed by node address, for the passes that rebuild a formula node
   by node and would otherwise turn a shared value into a tree.

   A table maps a node (compared by physical identity, hashed by address) to
   the result computed for it under a context of at most two values, which
   are compared by physical identity too; a lookup under a different context
   misses.  Because the key and the context are compared by identity, a hit
   returns the result of the same computation on the same arguments: for a
   function of its node and its context (and of global state the caller
   promises does not change while the table lives), the result it would
   compute again.  A node that moved in the heap (a promotion, a
   compaction) only misses, since the address picks the bucket and identity
   decides.

   [memo tbl node c1 c2 compute] stores the result only when [compute ()]
   drew no fresh name ([Ident.fresh_stamp] unchanged), so that standing in
   for it later changes neither the value nor the names that later draws
   give: a computation that drew names is redone each time, as without the
   memo.  So a pass wrapped this way returns, value for value and draw for
   draw, what it returns without the memo; only the sharing differs.

   A table is not safe to share between domains; callers keep one per
   domain. *)

module Tbl = Stdlib.Hashtbl.Make (struct
  type t = Stdlib.Obj.t

  let equal = ( == )
  let hash = Common.Ext.Hashtbl.phys_hash
end)

(* each entry: (context 1, context 2, result).  The table is untyped: each
   one must be used by one function only, so that a hit returns a value of
   the type that function computes. *)
type t = (Stdlib.Obj.t * Stdlib.Obj.t * Stdlib.Obj.t) Tbl.t

(* [create ()]: an empty table.  It starts at 16 buckets and doubles as it
   fills, so a table that ends with n entries has cost O(n) either way, while
   one opened per call and left nearly empty costs a few words instead of a
   1024-word bucket array.  Why: such an array is too large for the minor heap,
   so each is allocated in the major heap, and the collector's marking and
   sweeping work is paced by major allocation.  Arrays of 1024 buckets opened
   once per formula or per resolvent (this table and the per-call tables of the
   term conversions, the simplifier, the normaliser and the predicate
   eliminator, all started small together) cost about a tenth of the time of
   RCaml's constraint generation on small programs.  The initial size changes
   no lookup, and no caller iterates a table, so nothing else changes. *)
let create () : t = Tbl.create 16

let memo (tbl : t) (node : 'k) (c1 : 'a) (c2 : 'b)
    (compute : unit -> 'v) : 'v =
  let key = Stdlib.Obj.repr node in
  let o1 = Stdlib.Obj.repr c1 and o2 = Stdlib.Obj.repr c2 in
  match Tbl.find_opt tbl key with
  | Some (e1, e2, v) when e1 == o1 && e2 == o2 -> Stdlib.Obj.obj v
  | _ ->
      let stamp = Ident.fresh_stamp () in
      let v = compute () in
      if Ident.fresh_stamp () = stamp then
        Tbl.replace tbl key (o1, o2, Stdlib.Obj.repr v);
      v

(* [create_small ()]: the same as [create ()]; kept for the callers that open
   one table per substitution. *)
let create_small () : t = create ()

(* [clear tbl]: forget every entry (the table shrinks to its initial size).
   Exact at any point no computation of the table's function is in flight: a
   lookup that would have hit now computes the result again, the same value
   with the same draws (see [memo]); only the sharing between the results of
   before and after differs, and nothing the table held is kept alive by it. *)
let clear (tbl : t) : unit = Tbl.reset tbl

(* [find tbl node c1 c2] and [store tbl node c1 c2 v]: [memo] in two halves,
   for a caller in continuation-passing style, whose computation of [node]'s
   result ends in a continuation rather than a return.  [store] must be called
   only with the result of that computation, and only when it drew no fresh
   name (the caller compares [Ident.fresh_stamp] before and after); a hit of
   [find] then stands for that computation exactly as a hit of [memo] does. *)
let find (tbl : t) (node : 'k) (c1 : 'a) (c2 : 'b) : 'v option =
  let o1 = Stdlib.Obj.repr c1 and o2 = Stdlib.Obj.repr c2 in
  match Tbl.find_opt tbl (Stdlib.Obj.repr node) with
  | Some (e1, e2, v) when e1 == o1 && e2 == o2 -> Some (Stdlib.Obj.obj v)
  | _ -> None

let store (tbl : t) (node : 'k) (c1 : 'a) (c2 : 'b) (v : 'v) : unit =
  Tbl.replace tbl (Stdlib.Obj.repr node)
    (Stdlib.Obj.repr c1, Stdlib.Obj.repr c2, Stdlib.Obj.repr v)

(* [length tbl]: the number of entries (for a trace; no computation reads it). *)
let length (tbl : t) : int = Tbl.length tbl
