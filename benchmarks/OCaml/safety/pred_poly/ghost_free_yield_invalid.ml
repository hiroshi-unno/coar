(* benchmarks/OCaml/safety/popl24/arm/yield-UNSAT.ml with its ghost information
   removed: the two [@@@rtype] declarations that gave the constructors Result and
   Susp refinement types over predicate variables (p0 .. p3), written by hand so
   that the stored continuation's contract could be named.
   Input for checking a handler once over universal predicates: what those
   predicates carried is then the client's instance of the universals.
   The operation clause binds its argument as `Yield x`, not `Yield (x: int)`:
   RCaml's reading of a handler fails ("handling @ eff12") on a type constraint
   at an operation's argument; the constraint states the type OCaml infers.
   expected: unsat *)
type[@boxed] 'a eff =
| Yield : int -> int eff

type ('a, 'b) continuation = K
type 'a effect_handler = { effc: 'b. 'b eff -> (('b,'a) continuation -> 'a) option }
type ('a,'b) handler = {
  retc: 'a -> 'b;
  exnc: exn -> 'b;
  effc: 'c.'c eff -> (('c,'b) continuation -> 'b) option
}
external perform : 'a eff -> 'a = "unknown"
external try_with : ('a -> 'b) -> 'a -> 'b effect_handler -> 'b = "unknown"
external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c = "unknown"
external continue : ('a, 'b) continuation -> 'a -> 'b = "unknown"

(* from https://github.com/matijapretnar/eff/blob/master/examples/yield.eff *)

type 'a tree =
  | Leaf of 'a
  | Node of 'a tree * 'a tree

type iterator =
| Result of int tree
| Susp of int * (int -> iterator)

let[@annot_MB "
    (unit -> ({Yield: s1} |> int tree / s => s)) -> iterator
"] run body =
  match_with body () {
    retc = (fun x -> Result x);
    exnc = raise;
    effc = fun (type a) (e: a eff) -> match e with
      | Yield x -> Some (fun (k: (a, _) continuation) ->
          Susp (x, continue k)
        )
  }

let rec depthWalk = function
| Node (l, r) ->
    let l' = depthWalk l in
    let r' = depthWalk r in
    Node (l', r')
| Leaf a ->
    let b = perform (Yield a) in
    Leaf b

let rec incr = function
  | Susp(x, k) -> incr (k (x + 1))
  | Result r -> r

let incr_tree t =
  let iter_tree =
    run (fun () ->
      depthWalk t
    )
  in
  incr iter_tree

[@@@assert "typeof(incr_tree) <: {z: int | z = 0} tree -> {z: int | z = 2} tree"]
