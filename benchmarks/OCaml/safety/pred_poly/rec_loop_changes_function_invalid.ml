(* The twin of rec_loop_changes_function_valid.ml: the result is [max m 0],
   not [m] (for instance at [main (-1)]).
   expected: unsat *)
let rec loop (g : unit -> int) (n : int) =
  if n <= 0 then g () else loop (fun () -> g () + 1) (n - 1)

let main m = assert (loop (fun () -> 0) m = m)

[@@@assert "typeof(main) <: int -> unit"]
