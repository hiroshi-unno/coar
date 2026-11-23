(* The template-based synthesis phase of PCSat's CEGIS loop: a thin wrapper
   over the solution template.  [run_phase] asks the template for a candidate
   consistent with the current examples and returns it as a total candidate
   (with its generalisation too when [generalize] is set) beside the partial
   candidates the template proposes for single clauses; the template may
   instead report the hypothesis space exhausted ([OutSpace]) or give the
   round up ([Yield]), which returns no candidate, or refute the examples
   whatever the templates ([Refuted]), which answers [unsat]. *)
open Core
open Common
open Ast
open PCSatCommon

module Config = struct
  type t = {
    verbose : bool; [@default false]
    generalize : bool; [@default false]
    solution_template : SolutionTemplate.Config.t; [@default Common.Util.config_default SolutionTemplate.Config.of_yojson "{}"]
  }
  [@@deriving yojson]

  let instantiate_ext_files cfg =
    let open Or_error in
    SolutionTemplate.Config.instantiate_ext_files cfg.solution_template
    >>= fun solution_template -> Ok { cfg with solution_template }

  module type ConfigType = sig
    val config : t
  end
end

module Make
    (RLCfg : RLConfig.ConfigType)
    (Cfg : Config.ConfigType)
    (WfRegionState : sig
      val state : WfRegion.t
    end)
    (CellWitnessState : sig
      val state : CellQual.WitnessState.t
    end)
    (GoalReadsState : sig
      val state : GoalReads.t
    end)
    (APCSP : PCSP.Problem.ProblemType) =
struct
  let config = Cfg.config
  let id = PCSP.Problem.id_of APCSP.problem

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  let _ = Debug.set_id id

  module MSolutionTemplate =
    SolutionTemplate.Make
      (RLCfg)
      (struct
        let config = config.solution_template
      end)
      (WfRegionState)
      (CellWitnessState)
      (GoalReadsState)
      (APCSP)

  let init () = MSolutionTemplate.init_incr ()

  let run_phase num_iters examples =
    let open State.Monad_infix in
    Ok (State.lift examples) >>=? fun vs _ ->
    Debug.print @@ lazy "**************************************";
    Debug.print @@ lazy "***** Template Based Synthesizer *****";
    Debug.print @@ lazy "**************************************";
    match MSolutionTemplate.synthesize num_iters examples with
    | SolutionTemplate.Cands (cand, part_cands) ->
        let cand = CandSol.make cand in
        let cands =
          (cand, CandSol.Total true)
          ::
          (if config.generalize then
             [ (CandSol.generalize cand, CandSol.Total true) ]
           else [])
          @ List.map part_cands ~f:(fun (cand, key) ->
                (CandSol.make cand, CandSol.Partial key))
        in
        Ok (State.Continue (vs, cands))
    | SolutionTemplate.OutSpace ps -> Ok (State.OutSpace ps)
    | SolutionTemplate.Yield -> Ok (State.Continue (vs, []))
    | SolutionTemplate.Refuted -> Ok State.Unsat
end
