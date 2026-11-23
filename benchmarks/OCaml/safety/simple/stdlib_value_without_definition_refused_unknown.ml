(* The program calls a library value, Stdlib.succ, that it does not define
   and to which no refinement type is given: the input is outside what the
   constraint generator reads, and the answer is a refusal naming the value,
   not an internal failure. *)
let next n = if n < 0 then 0 else succ n

[@@@assert "typeof(next) <: int -> { r : int | r >= 0 }"]
