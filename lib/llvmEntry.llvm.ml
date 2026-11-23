type property = Unreach_call | Termination | Thread_obligations
type refutation = Sound | Unsound of string

type var_priority = (Ast.Ident.pvar * int list) list

type answer =
  | Problem of MuCLP.Problem.t * LLVMWitness.Cmap.t option * refutation * var_priority
  | Problems of {
      problems : (string * MuCLP.Problem.t) list;
      derived : (string * string list) list;
      approximate : string option;
    }
  | Unknown of string

let available = true

let translate ?(witness = false) ?(overrides = []) ~property ~config path =
  let open Core in
  let open Or_error.Monad_infix in
  (match config with
  | None -> Result.map_error ~f:Error.of_string (LLVMFront.Config.of_members overrides)
  | Some file -> Result.map_error ~f:Error.of_string (LLVMFront.Config.load ~overrides file))
  >>| (fun (config : LLVMFront.Config.t) -> if witness then { config with witness = true } else config)
  >>= fun config ->
  let property : LLVMFront.Frontend.property =
    match property with
    | Unreach_call -> Unreach_call
    | Termination -> Termination
    | Thread_obligations -> Thread_obligations
  in
  match LLVMFront.Frontend.run ~property ~config path with
  | Ok (Problem (p, map, Sound, priority)) -> Ok (Problem (p, map, Sound, priority))
  | Ok (Problem (p, map, Unsound reason, priority)) -> Ok (Problem (p, map, Unsound reason, priority))
  | Ok (Problems { problems; derived; approximate }) -> Ok (Problems { problems; derived; approximate })
  | Ok (Unknown reason) -> Ok (Unknown reason)
  | Error message -> Or_error.error_string message
