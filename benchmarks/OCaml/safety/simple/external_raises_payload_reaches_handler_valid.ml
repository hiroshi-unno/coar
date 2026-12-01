(* The external [parse] declares that a call may raise [Failure] (with any
   string) or the program's [Bad] (with any integer).  Every raise is
   caught in [main], whose result is then 0 or the payload's absolute
   value, and a call that returns gives a value [main] clamps; the asserted
   type holds under both readings of cgen_config.external_exceptions
   (valid), and under Declared_exceptions the handler clauses are reached
   with a payload of the declared type. *)
exception Bad of int

external parse : int -> int = "unknown" [@@raises Failure, Bad]

let main x =
  try
    let y = parse x in
    if y < 0 then 0 else y
  with
  | Failure _ -> 0
  | Bad n -> if n < 0 then -n else n

[@@@assert "typeof(main) <: int -> {r: int | r >= 0}"]
