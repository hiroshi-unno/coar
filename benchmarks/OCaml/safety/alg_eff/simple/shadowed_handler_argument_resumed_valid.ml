(* A handler clause whose argument [x] shadows the parameter [x] of the
   enclosing function.  Under x = 0 the body performs Get 0, the clause
   resumes with its argument 0, so main returns 0 for every x and the
   assertion holds.  The safe twin of
   shadowed_handler_argument_resumed_invalid.ml. *)
type 'a eff = Get : int -> int eff
type ('a, 'b) continuation = K
type ('a,'b) handler = {
  retc: 'a -> 'b;
  exnc: exn -> 'b;
  effc: 'c.'c eff -> (('c,'b) continuation -> 'b) option
}
external perform : 'a eff -> 'a = "unknown"
external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c = "unknown"
external continue : ('a, 'b) continuation -> 'a -> 'b = "unknown"

let main x =
  if x = 0 then
    match_with (fun () -> perform (Get 0)) () {
      retc = (fun v -> v);
      exnc = raise;
      effc = fun (type a) (e : a eff) ->
        match e with
        | Get x -> Some (fun (k : (a, _) continuation) -> continue k x)
    }
  else 0

[@@@assert "typeof(main) <: int -> {z:int | z = 0}"]
