(* After popl24/arm/safe-div-1-UNSAT.ml: the handled exception is raised for
   the single divisor m = 37, beyond the sizes the failing-run search
   enumerates exhaustively, and the assertion claims the result is never None.
   The constraint solver refutes the constraints during preprocessing (the
   predicates are eliminated and a clause without a predicate is found false);
   the verdict invalid rests on a failing run (guarded_div 0 37), which the
   search reaches by trying first the integer constants of the formula that
   preprocessing refuted, carried with the solver's answer. *)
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

let[@annot_MB "
  ctx -> (unit -> ({MyExn: s} |> int / s2 => s2)) -> int option
"] optionize _ctx (body: unit -> int) =
  match_with body () {
    retc = (fun x -> Some x);
    exnc = (fun MyExn -> None);
    effc = fun (type a) (e: a eff) ->
      match e with
      | Dummy -> Some (fun (k : (a, _) continuation) ->
          None
        )
  }

let guarded_div n m =
  optionize (n, m)(*dummy*) (fun () ->
      if m = 37 then raise MyExn else n
  )

[@@@assert "typeof(guarded_div) <: int -> int -> {z: int option | z <> None}"]
