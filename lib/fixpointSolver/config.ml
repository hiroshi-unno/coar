(* Configuration of the solver a mid-level route hands a muCLP or an LTS
   problem to: one of MuVal, MuCyc, MuStrat, PCSat, or the Printer
   (which prints the problem instead of solving it).  It is the muCLP/LTS
   counterpart of [PCSPSolver.Config]: a route that states such a problem
   (Athena's translation of a C program) names its backend with this type, so
   it depends on these libraries and not on the top-level dispatcher, which
   depends on the route.

   Contract of the JSON form: each constructor is spelt exactly as the
   top-level solver configuration spells the same backend, with the same
   payload, so a file of [config/solver/] whose backend is one of these reads
   here as it stands and reads to the same backend record as there; a file
   naming any other backend is refused when it is read.  The top-level
   dispatcher maps each constructor onto its own constructor of the same name
   (that map is the identity on payloads).

   Which constructor answers which problem is the dispatcher's business, not
   this type's: [PCSat] is accepted so that a configuration naming it reads,
   although PCSat refuses an LTS input. *)
open Core
open Common.Util

type t =
  | MuVal of MuVal.Config.t
  | MuCyc of MuCyc.Config.t
  | MuStrat of MuStrat.Config.t
  | PCSat of PCSat.Config.t
  | Printer of Printer.Config.t
[@@deriving yojson]

module type ConfigType = sig
  val config : t
end

(* Loads every nested configuration file of the chosen backend; the
   constructor is preserved. *)
let instantiate_ext_files =
  let open Or_error in
  function
  | MuVal cfg -> MuVal.Config.instantiate_ext_files cfg >>| fun cfg -> MuVal cfg
  | MuCyc cfg -> MuCyc.Config.instantiate_ext_files cfg >>| fun cfg -> MuCyc cfg
  | MuStrat cfg ->
      MuStrat.Config.instantiate_ext_files cfg >>| fun cfg -> MuStrat cfg
  | PCSat cfg -> PCSat.Config.instantiate_ext_files cfg >>| fun cfg -> PCSat cfg
  | Printer cfg ->
      Printer.Config.instantiate_ext_files cfg >>| fun cfg -> Printer cfg

include MakeExtFile (struct
  type nonrec t = t

  let of_yojson = of_yojson
  let to_yojson = to_yojson
  let name = "FixpointSolver"
  let instantiate = instantiate_ext_files
end)
