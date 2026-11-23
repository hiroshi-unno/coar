(* A recursive call that changes the functional argument: [loop g n] is
   [g () + max n 0].  With monomorphic recursion the refinement of [g]'s
   result must be closed under "adds one" and contain 0, so the result at
   [n = 1] cannot be pinned to 1; polymorphic recursion types it.
   expected: sat *)
let rec loop (g : unit -> int) (n : int) =
  if n <= 0 then g () else loop (fun () -> g () + 1) (n - 1)

let main m = assert (loop (fun () -> 0) m = (if m > 0 then m else 0))

[@@@assert "typeof(main) <: int -> unit"]
