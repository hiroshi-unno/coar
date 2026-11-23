(* benchmarks/OCaml/safety/popl24/arm/choose-sum-UNSAT.ml with its ghost parameters
   removed: the context arguments passed to the handler or carried by an
   operation, which exist only so that a first-order refinement can mention the
   client's values, and which the program never reads.
   Input for checking a handler once over universal predicates: what the
   ghost parameter carried is then the client's instance of those predicates.
   expected: unsat *)
type[@boxed] 'a eff =
| Decide : bool eff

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

let[@annot_MB "
  (unit -> ({Decide: s1} |> int / s => s)) -> int
"] choose_all (body: unit -> int) =
  match_with body () {
    retc = (fun x -> x);
    exnc = raise;
    effc = fun (type a) (e: a eff) -> match e with
      | Decide -> Some (fun (k: (a, _) continuation) ->
          continue k true + continue k false
        )
  }


let main x y =
  choose_all (fun () ->
    let a = if perform Decide then x else y in
    let b = if perform Decide then x else y in
    a - b
  )

[@@@assert "typeof(main) <: (x:int) -> (y:int) -> {z: int | z = x + y}"]
(*unsat*)