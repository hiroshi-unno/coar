(* An angelic search over a list: the handler resumes the continuation with
   true and, if that answers false, with false.  The local recursive [sel]
   names its parameter [l], shadowing the parameter [l] of [search] that the
   closure passed to the handler captures.  The only element, e + 1, differs
   from e, so main e returns false for every e and the assertion is violated.
   A generator that compared the branch's renamed types in the unrenamed outer
   context assumed the outer list's refinement of the inner list, lost the run
   through the empty-list case, and answered valid. *)
type 'a eff = Select : bool eff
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
  (unit -> ({Select: s1} |> bool / s => s)) -> bool
"] amb (body : unit -> bool) =
  match_with body () {
    retc = (fun x -> x);
    exnc = raise;
    effc = fun (type a) (e : a eff) ->
      match e with
      | Select -> Some (fun (k : (a, _) continuation) ->
          if continue k true then true else continue k false)
  }

let search e l =
  amb (fun () ->
    let rec sel l = match l with
      | [] -> false
      | x :: xs -> if perform Select then x = e else sel xs
    in
    sel l)

let main e = search e [e + 1]

[@@@assert "typeof(main) <: int -> {z: bool | z = true}"]
