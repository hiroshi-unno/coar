(* reset_ and Shift as in popl24/arm/shift-UNSAT.ml (after the eff example
   delimited.eff): the captured continuation k is the rest of the body,
   v -> v * 2 + 1, under the delimiter, so main n = k (k (k n)) = 8 * n + 7.
   The assertion z <> 303 is violated by the single input n = 37, beyond the
   sizes the failing-run search enumerates exhaustively.  The program has an
   effect handler, so the verdict invalid rests on a failing run (main 37),
   which the search reaches by trying the integer constants of the constraint
   solver's refutation first. *)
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


let[@annot_MB "
  int -> (unit -> ({Shift: s} |> int / int => int)) -> int
"] rec reset_ (_ctx: int) body =
  try_with body () {
    effc = fun (type a) (e: a eff) -> match e with
      | Shift f -> Some (fun (k: (a, _) continuation) ->
          reset_ _ctx (fun () -> f (continue k))
        )
  }
let main n = reset_ n (fun () ->
  let s = perform (Shift (fun k -> k (k (k n)))) in s * 2 + 1
)
[@@@assert "typeof(main) <: (n:int) -> {z:int | z <> 303}"]
