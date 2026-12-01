(* A recursive function of the group calls the application, whose own bound is violated at its use after the group. *)
[@@@mode "hfl_prop_as_expectation"]
let restrict f = fun n k -> assert (n >= 0); f n k
let rec zero n k = zero n k
let rec go n = b n (fun _ -> 0.0) and b = restrict zero
let run n = b (-1) (fun _ -> 0.0)
[@@@assert "typeof(run) <: int -> { ret : prop | ret <= 1.0 }"]
