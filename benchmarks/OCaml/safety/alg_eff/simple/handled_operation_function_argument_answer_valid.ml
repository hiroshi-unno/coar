(* The safe twin of handled_operation_function_argument_answer_invalid.ml: g
   must return more than its argument, so the handler answers Get with a
   positive g 0 and main g is positive.  Candidates that break the contract of
   g at its call must not yield a failing run. *)
type 'a eff = Get : int eff
type ('a, 'b) continuation = K
type ('a,'b) handler = {
  retc: 'a -> 'b;
  exnc: exn -> 'b;
  effc: 'c.'c eff -> (('c,'b) continuation -> 'b) option
}
external perform : 'a eff -> 'a = "unknown"
external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c = "unknown"
external continue : ('a, 'b) continuation -> 'a -> 'b = "unknown"

let[@annot_MB "
  int -> (unit -> ({Get: s1} |> int / s => s)) -> int
"] answer_with (v : int) (body : unit -> int) =
  match_with body () {
    retc = (fun x -> x);
    exnc = raise;
    effc = fun (type a) (e : a eff) ->
      match e with
      | Get -> Some (fun (k : (a, _) continuation) -> continue k v)
  }

let main g = answer_with (g 0) (fun () -> perform Get)

[@@@assert "typeof(main) <: ((x:int) -> {z:int | z > x}) -> {z:int | z > 0}"]
