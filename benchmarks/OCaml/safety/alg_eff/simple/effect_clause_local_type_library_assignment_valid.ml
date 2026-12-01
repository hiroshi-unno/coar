(* An assignment [r := v] of an integer reference inside an effect clause
   written [fun (type a) (e : a eff) -> ...], in the branch where [a = unit].
   The library value's declared type [( := ) : 'a ref -> 'a -> unit] is a
   scheme: its ['a] must not be read as the clause's local type [a] (which made
   the assignment [unit ref -> unit -> unit] and failed with an uncaught
   "[Typeinf.subtype] int and unit").  The program is verified against an
   integer result type; the exact result ([main x = x]) is not established,
   since the reference's content is not tracked through the handler. *)
type[@boxed] 'a eff = Tick : int -> unit eff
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
  let r = ref 0 in
  match_with
    (fun () -> perform (Tick x); !r)
    ()
    {
      retc = (fun v -> v);
      exnc = raise;
      effc =
        (fun (type a) (e : a eff) ->
          match e with
          | Tick v ->
              Some
                (fun (k : (a, _) continuation) ->
                  r := v;
                  continue k ()));
    }

[@@@assert "typeof(main) <: (x:int) -> int"]
