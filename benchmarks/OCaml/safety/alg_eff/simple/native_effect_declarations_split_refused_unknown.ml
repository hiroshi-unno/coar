(* Two declarations of OCaml 5 effect operations ([type _ Effect.t += ...])
   separated by another item: the translation of native effects reads one
   consecutive group of declarations, so the program is refused by name, one
   error line and status 1 (never an uncaught exception). *)
open Effect
open Effect.Deep

type _ Effect.t += Get : int Effect.t

let get () = perform Get

type _ Effect.t += Put : int -> unit Effect.t

let put x = perform (Put x)

let main x =
  match_with
    (fun () ->
      put x;
      get ())
    ()
    {
      retc = (fun v -> v);
      exnc = raise;
      effc =
        (fun (type a) (e : a Effect.t) ->
          match e with
          | Get -> Some (fun (k : (a, _) continuation) -> continue k x)
          | Put _ -> Some (fun (k : (a, _) continuation) -> continue k ())
          | _ -> None);
    }

[@@@assert "typeof(main) <: (x:int) -> {z:int | z = x}"]
