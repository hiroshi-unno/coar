(* Deterministic callbacks; no commercial library is loaded. *)
exception Gurobi_error of string

type scenario =
  | Normal
  | Body_error
  | Model_release_error
  | Env_release_error
  | Create_error
  | Body_timeout

let scenario = ref Normal
let events = ref []
let record s = events := !events @ [ s ]

let reset s =
  scenario := s;
  events := []

module Vt = struct
  type t = CONTINUOUS | INTEGER | BINARY
end

module Cs = struct
  type t = EQ | LT
end

module Stat = struct
  type t = OPTIMAL | OTHER

  let to_string = function OPTIMAL -> "optimal" | OTHER -> "other"
end

include Stat

let model = Ctypes.int
let check _ n = if n <> 0 then raise (Gurobi_error "foreign error")

let empty_env ~start:_ () =
  record "create_env";
  1

let set_term_output _ _ = ()
let start_env _ = ()

let new_model _ _ _ _ _ _ _ =
  if !scenario = Create_error then raise (Gurobi_error "create failed");
  record "create_model";
  2

let free_model _ _ =
  record "free_model";
  if !scenario = Model_release_error then failwith "model released"

let free_env _ =
  record "free_env";
  if !scenario = Env_release_error then failwith "env released"

let set_maximize _ _ = ()
let set_minimize _ _ = ()
let add_qpterms _ _ _ _ _ = ()
let add_constr _ _ _ _ _ _ _ = ()
let add_qconstr _ _ _ _ _ _ _ _ _ _ = ()
let update_model _ _ = ()
let write _ _ _ = ()

let optimize _ _ =
  match !scenario with
  | Body_error -> raise (Gurobi_error "body failed")
  | Body_timeout -> raise Common.Timer.Timeout
  | _ -> ()

let get_status _ _ = OPTIMAL
let get_obj_val _ _ = 0.
let get_obj_x _ _ n = List.init n (fun _ -> 1.)
let get_int_attr _ _ _ = 1
