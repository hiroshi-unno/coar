(* [failwith s] read as [raise (Failure s)], with its string payload:
   [parse] fails on negative arguments only, so [main]'s handler for
   [Failure] runs only for them. *)
let parse x = if x < 0 then failwith "negative" else x

let main x = try parse x with Failure _ -> assert (x < 0); 0

[@@@assert "typeof(main) <: int -> int"]
