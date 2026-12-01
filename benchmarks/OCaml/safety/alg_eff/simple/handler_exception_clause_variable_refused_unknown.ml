(* A handler whose exception clause binds the exception to a variable
   ([exnc = (fun e -> raise e)]): RCaml gives each exception constructor a
   clause of its own, so the program is refused by name, one error line and
   status 1 (never an uncaught exception). *)
type[@boxed] 'a eff = Pick : int -> int eff
type ('a, 'b) continuation = K

type ('a, 'b) handler = {
  retc : 'a -> 'b;
  exnc : exn -> 'b;
  effc : 'c. 'c eff -> (('c, 'b) continuation -> 'b) option;
}

external perform : 'a eff -> 'a = "unknown"
external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c = "unknown"
external continue : ('a, 'b) continuation -> 'a -> 'b = "unknown"

let main x =
  match_with
    (fun () -> perform (Pick 0) + x)
    ()
    {
      retc = (fun v -> v);
      exnc = (fun e -> raise e);
      effc =
        (fun (type a) (e : a eff) ->
          match e with
          | Pick n -> Some (fun (k : (a, _) continuation) -> continue k n));
    }

[@@@assert "typeof(main) <: (x:int) -> {z:int | z = x}"]
