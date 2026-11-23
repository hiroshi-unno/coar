(* benchmarks/OCaml/safety/popl24/arm/choose-max-UNSAT.ml with its ghost parameters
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
"] choose_max (body: unit -> int) =
  try_with body () {
    effc = fun (type b) (e: b eff) -> match e with
      | Decide -> Some (fun (k: (b, _) continuation) ->
          let r1 = continue k true in
          let r2 = continue k false in
          if r1 >= r2 then r1 else r2
        )
  }

let main u v x y =
  choose_max (fun () ->
    let a = if perform Decide then u else v in
    let b = if perform Decide then x else y in
    a - b
  )

[@@@assert "typeof(main) <: (u:int) -> (v:{z:int|z >= u}) -> (x:int) -> (y:{z:int|z >= x}) -> {z: int | z = u - y}"]