(* Configuration of MuValHFL: the RCaml configuration that types the OCaml
   representation in the Boolean HFL mode ([rcaml]); an optional MuVal
   configuration that order-1 inputs go to instead ([order1_backend], none by
   default: every input goes to RCaml; a [Filename] may name a solver
   configuration file, [["MuVal", {...}]], or a bare MuVal record); the
   dialect HES files are read in
   ([dialect]: ["coar"], the union, by default, or ["rethfl"], ["hflmc2"],
   ["muhfl"]); and the refutation of a formula RCaml cannot type by bounded
   unfolding ([refute_by_unfolding], off until measured, up to
   [unfolding_depth] unfoldings). *)

open Core
open Common.Util

type t = {
  verbose : bool; [@default false]
  rcaml : RCaml.Config.t;
      [@default Common.Util.config_default RCaml.Config.of_yojson {|{"verbose": false}|}]
  order1_backend : MuVal.Config.t ext_file option; [@default None]
  dialect : string; [@default "coar"]
  refute_by_unfolding : bool; [@default false]
  unfolding_depth : int; [@default 4]
}
[@@deriving yojson]

module type ConfigType = sig
  val config : t
end

(* [load_order1_backend f] loads [order1_backend]'s file.  Contract: a
   [Filename] whose JSON is a solver configuration tagged ["MuVal"] (the form
   of every [config/solver/*.json], so the field can name [muval.json] itself
   rather than a copy of its body) loads as that tag's record, with its nested
   files instantiated exactly as [MuVal.Config.load_ext_file] instantiates an
   [Instance]; any other [Filename] or an [Instance] is
   [MuVal.Config.load_ext_file]'s, so a bare MuVal record still loads and a
   solver file of another tag is refused there as an invalid MuVal
   configuration.  The tag is matched here rather than by the solver-level
   reader because that reader depends on this library. *)
let load_order1_backend f =
  let open Or_error in
  match f with
  | ExtFile.Filename filename -> (
      try_with (fun () -> Yojson.Safe.from_file filename) >>= function
      | `List [ `String "MuVal"; body ] -> (
          match MuVal.Config.of_yojson body with
          | Ok x -> MuVal.Config.load_ext_file (ExtFile.Instance x)
          | Error msg ->
              error_string
              @@ sprintf "Invalid MuVal Configuration (%s): %s" filename msg)
      | _ -> MuVal.Config.load_ext_file f)
  | ExtFile.Instance _ -> MuVal.Config.load_ext_file f

let instantiate_ext_files cfg =
  let open Or_error in
  RCaml.Config.instantiate_ext_files cfg.rcaml >>= fun rcaml ->
  (match cfg.order1_backend with
  | None -> Ok None
  | Some f -> load_order1_backend f >>| Option.some)
  >>= fun order1_backend -> Ok { cfg with rcaml; order1_backend }

include MakeExtFile (struct
  type nonrec t = t

  let of_yojson = of_yojson
  let to_yojson = to_yojson
  let name = "MuValHFL"
  let instantiate = instantiate_ext_files
end)
