(* [Random.int n] is a value in [0, n) for a bound OCaml accepts
   ([0 < n <= 2^30 - 1]; any other bound raises Invalid_argument). *)
let main n = if n > 0 && n <= 1073741823 then
    let r = Random.int n in
    assert (0 <= r && r < n)

[@@@assert "typeof(main) <: int -> unit"]
