(* The eager sibling assertion holds; the top level returns and the bound holds. *)
[@@@mode "hfl_prop_as_expectation"]
let identity f = f
let rec zero n k = zero n k
let b = identity zero and other = (fun () -> assert true; zero) () and marker = (fun x -> x + 1) 0
let run n = b n (fun _ -> 0.0)
[@@@assert "typeof(run) <: int -> { ret : prop | ret <= 1.0 }"]
