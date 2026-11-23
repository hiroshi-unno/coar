(* stored_continuation_other_activation_invalid.ml with an assertion that
   holds: [h] answers 101, never 102.
   expected: sat *)
type[@boxed] 'a eff =
| Get : bool -> int eff

type ('a, 'b) continuation = K
type 'a effect_handler = { effc: 'b. 'b eff -> (('b,'a) continuation -> 'a) option }
type ('a,'b) handler = {
  retc: 'a -> 'b;
  exnc: exn -> 'b;
  effc: 'c.'c eff -> (('c,'b) continuation -> 'b) option
}
external perform : 'a eff -> 'a = "unknown"
external try_with : ('a -> 'b) -> 'a -> 'b effect_handler -> 'b = "unknown"
external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c = "unknown"
external continue : ('a, 'b) continuation -> 'a -> 'b = "unknown"

let store (x: int -> int) c = c := [x]
let first c = match !c with [] -> None | x :: _ -> Some x

let[@annot_MB "
  (unit -> ({Get: s1} |> int / s => s)) ->
  int
"] h (body : unit -> int) =
  let saved = ref [] in
  match_with body () {
    retc = (fun x -> x);
    exnc = raise;
    effc = fun (type a) (e: a eff) -> match e with
      | Get x -> Some (fun (k: (a, _) continuation) ->
          if x then (store (continue k) saved; continue k 0)
          else (match first saved with None -> 0 | Some k0 -> k0 1))
  }

let main () =
  h (fun () ->
    let a = perform (Get true) in
    if a = 0 then perform (Get false) + 10 else a + 100)

[@@@assert "typeof(main) <: unit -> {z: int | z <> 102}"]
