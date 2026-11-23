(* benchmarks/OCaml/safety/popl24/arm/io-read-3-SAT.ml with its ghost parameters
   removed: the context arguments passed to the handler or carried by an
   operation, which exist only so that a first-order refinement can mention the
   client's values, and which the program never reads.
   Input for checking a handler once over universal predicates: what the
   ghost parameter carried is then the client's instance of those predicates.
   expected: sat *)
type[@boxed] 'a eff =
| Read : int eff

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

type result = Ok | Err

let[@annot_MB "
  int list -> (unit -> ({Read: s} |> result / s3 => s3)) -> result
"] read_from_list lst (body: unit -> result) =
  match_with body () {
    retc = (fun x -> fun _ -> x);
    exnc = raise;
    effc = fun (type a) (e: a eff) -> match e with
      | Read -> Some (fun (k: (a, _) continuation) ->
          function
          | (s :: lst' : int list) -> continue k s lst'
          | [] -> Err
        )
  } lst

let read_n n l =
  read_from_list l (fun () ->
    let rec go m =
      if m <= 0 then Ok
      else let _ = perform Read in go (m - 1)
    in
    go n
  )

[@@@assert "typeof(read_n) <: {z: int | z >= 1} -> {z: int list | z = []} -> {z:result | z = Err}"]
