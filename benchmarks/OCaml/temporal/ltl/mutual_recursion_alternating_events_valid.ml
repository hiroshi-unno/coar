(* ping and pong call each other forever, each emitting its event first, so
   the events alternate: every Ping is followed by a Pong next. *)
type 'a eff = Ping : unit eff | Pong : unit eff
[@@boxed]

type ('a, 'b) continuation = K

type 'a effect_handler = {
  effc : 'b. 'b eff -> (('b, 'a) continuation -> 'a) option;
}

type ('a, 'b) handler = {
  retc : 'a -> 'b;
  exnc : exn -> 'b;
  effc : 'c. 'c eff -> (('c, 'b) continuation -> 'b) option;
}

external perform : 'a eff -> 'a = "unknown"
external try_with : ('a -> 'b) -> 'a -> 'b effect_handler -> 'b = "unknown"
external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c = "unknown"
external continue : ('a, 'b) continuation -> 'a -> 'b = "unknown"

let rec ping (n : int) : unit =
  perform Ping;
  pong (n + 1)

and pong (n : int) : unit =
  perform Pong;
  ping (n - 1)

let main (n : int) = ping n

[@@@check_ltl "G (Ping -> X Pong) && G F Ping"]
