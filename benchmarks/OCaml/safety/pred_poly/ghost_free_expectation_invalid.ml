(* benchmarks/OCaml/safety/popl24/arm/expectation-UNSAT.ml with its ghost parameters
   removed: the context arguments passed to the handler or carried by an
   operation, which exist only so that a first-order refinement can mention the
   client's values, and which the program never reads.
   Input for checking a handler once over universal predicates: what the
   ghost parameter carried is then the client's instance of those predicates.
   expected: unsat *)
type[@boxed] 'a eff =
| Pick : int -> bool eff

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


(* from https://github.com/matijapretnar/eff/blob/master/examples/random.eff *)

let[@annot_MB "
  (unit -> ({Pick: s1} |> int / s => s)) -> int
"] expectation body =
  try_with body () {
    effc = fun (type a) (e: a eff) -> match e with
      | Pick p -> Some (fun (k: (a, _) continuation) ->
          p * (continue k true) + (100 - p) * (continue k false)
        )
  }

let main p x y =
  expectation (fun () ->
    if perform (Pick p) then x else y
  )

[@@@assert "typeof(main) <: (p: int) -> (x: int) -> (y: int) -> {z: int | z = (100 - p) * x + p * y}"]
(*unsat*)
