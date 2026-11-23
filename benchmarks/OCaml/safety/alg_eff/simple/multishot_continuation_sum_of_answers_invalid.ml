(* The handler resumes the continuation twice, once with true and once with false, and adds the two answers, so main () returns 1 + 2 = 3 and the assertion z = 2 is violated; finding the run needs a multi-shot continuation. *)
type 'a eff = Choose : bool eff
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
  (unit -> ({Choose: s1} |> int / s => s)) -> int
"] sum_both (body : unit -> int) =
  match_with body () {
    retc = (fun x -> x);
    exnc = raise;
    effc = fun (type a) (e : a eff) ->
      match e with
      | Choose -> Some (fun (k : (a, _) continuation) ->
          continue k true + continue k false)
  }

let main () = sum_both (fun () -> if perform Choose then 1 else 2)

[@@@assert "typeof(main) <: unit -> {z:int | z = 2}"]
