(* A recursive function of the group calls the application, which is then used at two sorts: OCaml generalises its result, the frontend keeps it monomorphic and refuses the program. *)
[@@@mode "hfl_prop_as_expectation"]
let identity f = f
let rec zero n k = zero n k
let rec go n = b n (fun _ -> 0.0) and b = identity zero
let flag n : bool = b n (fun _ -> 0.0)
let run n = b n (fun _ -> 0.0)
[@@@assert "typeof(run) <: int -> { ret : prop | ret <= 1.0 }"]
