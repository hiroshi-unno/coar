(* benchmarks/OCaml/safety/popl24/arm/safe-div-2-UNSAT.ml with its ghost parameters
   removed: the context arguments passed to the handler or carried by an
   operation, which exist only so that a first-order refinement can mention the
   client's values, and which the program never reads.
   Input for checking a handler once over universal predicates: what the
   ghost parameter carried is then the client's instance of those predicates.
   expected: unsat *)
type[@boxed] 'a eff =
| Dummy
type exn =
| MyExn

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
external raise : exn -> 'a = "unknown"

(* from Andrej Bauer and Matija Pretnar. Programming with algebraic effects and handlers. 2015. *)

let[@annot_MB "
  (unit -> ({MyExn: s} |> int / s2 => s2)) -> int option
"] optionize (body: unit -> int) =
  match_with body () {
    retc = (fun x -> Some x);
    exnc = (fun MyExn -> None);
    effc = fun (type a) (e: a eff) ->
      match e with
      | Dummy -> Some (fun (k : (a, _) continuation) ->
          None
        )
  }

let safe_div n m =
  optionize (fun () ->
      if m = 0 then raise MyExn else n / m
  )

let test n m = safe_div n m = Some (n / m)
[@@@assert "typeof(test) <: (n:int) -> (m:{z:int | z <> 0}) -> {z: bool | z = false}"]
(*unsat*)