(* The handler answers Get with n, so main n returns n + 1, which the assertion states: safe. *)
type 'a eff = Get : int eff
type ('a, 'b) continuation = K
type ('a,'b) handler = {
  retc: 'a -> 'b;
  exnc: exn -> 'b;
  effc: 'c.'c eff -> (('c,'b) continuation -> 'b) option
}
external perform : 'a eff -> 'a = "unknown"
external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c = "unknown"
external continue : ('a, 'b) continuation -> 'a -> 'b = "unknown"

let[@annot_MB "
  int -> (unit -> ({Get: s1} |> int / s => s)) -> int
"] answer_with (v : int) (body : unit -> int) =
  match_with body () {
    retc = (fun x -> x);
    exnc = raise;
    effc = fun (type a) (e : a eff) ->
      match e with
      | Get -> Some (fun (k : (a, _) continuation) -> continue k v)
  }

let main n = answer_with n (fun () -> perform Get + 1)

[@@@assert "typeof(main) <: (n:int) -> {z:int | z = n + 1}"]
