(* from a positive argument main emits A forever; from any other it diverges
   without an event, a run whose word is the no-event letter forever, which
   has no A: "infinitely many A" fails. *)
type 'a eff = A : unit eff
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

let rec beat (x : int) : unit =
  perform A;
  beat x

let rec spin (x : int) : unit = spin x
let main (x : int) = if x > 0 then beat x else spin x

[@@@check_ltl "G F A"]
