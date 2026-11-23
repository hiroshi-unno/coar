(* count emits Tick n times and returns, so every run terminates and its event
   word is padded with the no-event letter: it has finitely many Tick, and
   the property "infinitely many Tick" fails. *)
type 'a eff = Tick : unit eff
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

let rec count (n : int) : int =
  if n <= 0 then 0
  else (
    perform Tick;
    count (n - 1))

let main (n : int) = count n

[@@@check_ltl "G F Tick"]
