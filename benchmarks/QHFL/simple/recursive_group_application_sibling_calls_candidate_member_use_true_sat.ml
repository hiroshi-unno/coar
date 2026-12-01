(* A recursive function of the group calls the application; the function, not the application, is used after the group. *)
[@@@mode "hfl_prop_as_expectation"]
let identity f = f
let rec zero n k = zero n k
let rec go n = b n (fun _ -> 0.0) and b = identity zero
let run n = go n
[@@@assert "typeof(run) <: int -> { ret : prop | ret <= 1.0 }"]
