(* benchmarks/OCaml/safety/popl24/arm/deferred-2-SAT.ml with its ghost parameters
   removed (as ghost_free_deferred_2_valid.ml) and a specification the program
   violates: one more than the value the client's thunk returns, the wrong
   specification of deferred-1-UNSAT.ml at this client.
   expected: unsat *)
type[@boxed] 'a eff =
| Force : int eff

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

(* from Andrej Bauer and Matija Pretnar. Programming with algebraic effects and handlers. 2015. *)

type deferred = Value of int | Thunk of (unit -> int)

let[@annot_MB "
  (unit -> int) -> (unit -> ({Force: s} |> int / s2 => s2)) -> int
"] lazy_ t (body: unit -> int) =
  match_with body () {
    retc = (fun y -> (fun s -> y));
    exnc = raise;
    effc = fun (type a) (e: a eff) -> match e with
      | Force -> Some (fun (k: (a, _) continuation) ->
          function
          | Value v -> continue k v (Value v)
          | Thunk t -> let v = t () in continue k v (Value v)
        )
  } (Thunk t)

let test n =
  lazy_ (fun () -> n) (fun () ->
    let res = perform Force in res
  )
[@@@assert "typeof(test) <: (n: int) -> {z:int | z = n + 1}"]