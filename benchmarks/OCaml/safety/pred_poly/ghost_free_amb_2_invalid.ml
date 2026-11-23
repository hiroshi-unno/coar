(* benchmarks/OCaml/safety/popl24/arm/amb-2-UNSAT.ml with its ghost parameters
   removed: the context arguments passed to the handler or carried by an
   operation, which exist only so that a first-order refinement can mention the
   client's values, and which the program never reads.
   Input for checking a handler once over universal predicates: what the
   ghost parameter carried is then the client's instance of those predicates.
   expected: unsat *)
type[@boxed] 'a eff =
| Select : bool eff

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


type 'a result = Failure | Success of 'a

(* from https://github.com/matijapretnar/eff/blob/master/examples/amb.eff *)

let[@annot_MB "
  (unit -> ({Select: s1} |> int result / s => s)) -> int result
"] amb (body: unit -> int result) =
  try_with body () {
  effc = fun (type a) (e: a eff) -> match e with
    | Select -> Some (fun (k: (a, _) continuation) ->
        match continue k true with
        | Success y -> Success y
        | Failure -> continue k false
      )
}

(******************)

let amb_find e lst =
  amb (fun () ->
    let rec select_from l = match l with
    | [] -> None
    | x::xs -> if perform Select then Some x else select_from xs
    in
    match select_from lst with
    | Some x -> if x = e then Success x else Failure
    | None -> Failure
  )

let test e1 e2 l = amb_find e1 (e2 :: l) = Success e1
[@@@assert "typeof(test) <: int -> int -> int list -> {z: bool | z = true}"]
