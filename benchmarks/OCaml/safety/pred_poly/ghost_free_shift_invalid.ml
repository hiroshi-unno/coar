(* benchmarks/OCaml/safety/popl24/arm/shift-UNSAT.ml with its ghost parameters
   removed: the context arguments passed to the handler or carried by an
   operation, which exist only so that a first-order refinement can mention the
   client's values, and which the program never reads.
   Input for checking a handler once over universal predicates: what the
   ghost parameter carried is then the client's instance of those predicates.
   expected: unsat *)
type[@boxed] 'a eff =
| Shift : ((int -> int) -> int) -> int eff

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

(* from https://github.com/matijapretnar/eff/blob/master/examples/delimited.eff *)

let[@annot_MB "
  (unit -> ({Shift: s} |> int / int => int)) -> int
"] rec reset_ body =
  try_with body () {
    effc = fun (type a) (e: a eff) -> match e with
      | Shift f -> Some (fun (k: (a, _) continuation) ->
          reset_ (fun () -> f (continue k))
        )
  }

let main n = reset_ (fun () ->
  let s = perform (Shift (fun k -> k (k (k n)))) in s * 2 + 1
)
[@@@assert "typeof(main) <: (n:int) -> {z:int|z = 4 * n + 3}"]
