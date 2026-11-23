(* as mutual_recursion_alternating_events_valid, but pong emits nothing when its
   argument is negative: from a negative start two Pings are adjacent, so
   "every Ping is followed by a Pong next" fails. *)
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
  pong n

and pong (n : int) : unit =
  if n < 0 then ping n
  else (
    perform Pong;
    ping n)

let main (n : int) = ping n

[@@@check_ltl "G (Ping -> X Pong)"]
