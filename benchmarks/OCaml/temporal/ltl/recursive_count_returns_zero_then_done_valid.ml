(* count returns 0 from every argument (a value returned through recursion),
   and main emits Done exactly when the returned value is 0, so every run
   eventually emits Done and never emits Wrong. *)
type 'a eff = Tick : unit eff | Done : unit eff | Wrong : unit eff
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

let main (n : int) =
  let r = count n in
  if r = 0 then perform Done else perform Wrong

[@@@check_ltl "F Done && G !Wrong"]
