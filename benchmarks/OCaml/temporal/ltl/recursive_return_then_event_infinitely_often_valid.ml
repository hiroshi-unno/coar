(* Kobayashi, Nishikawa, Igarashi and Unno (SAS 2019), Examples 7 and 8: g emits
   B and counts its argument down to a negative value, then returns 5; f calls g
   and emits A forever.  Every run emits B^n (A B^6)^omega, which has infinitely
   many A, so the property holds: the automaton of its negation (A eventually
   stops) accepts no run. *)
type 'a eff = A : unit eff | B : unit eff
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

let rec g (x : int) : int =
  perform B;
  if x >= 0 then g (x - 1) else 5

let rec f (x : int) : unit =
  let r = g x in
  perform A;
  f r

let main (x : int) = f x

[@@@check_ltl "G F A"]
