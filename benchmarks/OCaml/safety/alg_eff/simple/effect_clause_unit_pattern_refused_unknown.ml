(* An effect clause that matches its operation's parameter against a constant
   ([Pick ()]): the translation binds each parameter to a variable and makes no
   test, so the program is refused by name, one error line and status 1 (never
   an uncaught exception). *)
type[@boxed] 'a eff = Pick : unit -> int eff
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
    (fun () -> perform (Pick ()) + x)
    ()
    {
      retc = (fun v -> v);
      exnc = raise;
      effc =
        (fun (type a) (e : a eff) ->
          match e with
          | Pick () -> Some (fun (k : (a, _) continuation) -> continue k 0));
    }

[@@@assert "typeof(main) <: (x:int) -> {z:int | z = x}"]
