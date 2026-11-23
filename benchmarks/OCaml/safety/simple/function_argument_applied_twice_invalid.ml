(* The function argument f has to return more than its argument, so twice f n
   is at least n + 2, but not more: with f the successor, twice f n = n + 2.
   The program passes a function, so it is outside the first-order fragment and
   the verdict invalid rests on a failing run found by executing it on a
   candidate function argument that meets f's contract at every call.  The
   smaller candidates (a constant, the identity) break the contract at a call
   and their runs are dropped; main (fun x -> x + 1) 0 calls f on 0 and 1 and
   fails the assertion. *)
let twice f x = f (f x)
let main f n = assert (twice f n > n + 2)

[@@@assert "typeof(main) <: ((x:int) -> {z:int | z > x}) -> int -> unit"]
