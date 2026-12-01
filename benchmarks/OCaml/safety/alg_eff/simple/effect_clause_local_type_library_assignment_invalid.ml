(* The sibling of effect_clause_local_type_library_assignment_valid.ml with a
   false assertion ([z = x + 1]; the handler makes [main x] return [x]): a
   counterexample is found once the assignment in the effect clause is typed
   with the library scheme rather than the clause's local type. *)
type[@boxed] 'a eff = Tick : int -> unit eff
type ('a, 'b) continuation = K

type ('a, 'b) handler = {
  retc : 'a -> 'b;
  exnc : exn -> 'b;
  effc : 'c. 'c eff -> (('c, 'b) continuation -> 'b) option;
}

external perform : 'a eff -> 'a = "unknown"
external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c = "unknown"
external continue : ('a, 'b) continuation -> 'a -> 'b = "unknown"

let main x =
  let r = ref 0 in
  match_with
    (fun () -> perform (Tick x); !r)
    ()
    {
      retc = (fun v -> v);
      exnc = raise;
      effc =
        (fun (type a) (e : a eff) ->
          match e with
          | Tick v ->
              Some
                (fun (k : (a, _) continuation) ->
                  r := v;
                  continue k ()));
    }

[@@@assert "typeof(main) <: (x:int) -> {z:int | z = x + 1}"]
