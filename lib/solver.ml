open Core

module Config = struct
  type t =
    (* SAT solvers *)
    | Z3Sat of Z3Sat.Config.t  (** configuration of Z3Sat *)
    | MiniSat of MiniSat.Config.t  (** configuration of MiniSat *)
    | HOMCSat of HOMCSat.Config.t  (** configuration of HOMCSat *)
    (* SMT solvers *)
    | Z3Smt of Z3Smt.Config.t  (** configuration of Z3Smt *)
    (* HOMC solvers *)
    | TRecS of TRecS.Config.t  (** configuration of TRecS *)
    | HorSat2 of HorSat2.Config.t  (** configuration of HorSat2 *)
    (* CHC/pCSP/pfwCSP solvers *)
    | PCSat of PCSat.Config.t  (** configuration of PCSat *)
    | SPACER of SPACER.Config.t  (** configuration of SPACER *)
    | Hoice of Hoice.Config.t  (** configuration of Hoice *)
    (* CHC optimizers *)
    | OptPCSat of OptPCSat.Config.t
    (* PQE solvers *)
    | PolyQEnt of PolyQEnt.Config.t
    (* pfwCSP solver: one-shot templates for the predicate unknowns, PolyQEnt
       for their parameters *)
    | PolyQEntTempl of PolyQEntTempl.Config.t
    (* muCLP solvers *)
    | MuVal of MuVal.Config.t  (** configuration of MuVal *)
    | MuCyc of MuCyc.Config.t  (** configuration of MuCyc *)
    | MuStrat of MuStrat.Config.t  (** configuration of MuStrat *)
    (* Refinement Type Inference and Checking Tools for OCaml *)
    | RCaml of RCaml.Config.t  (** configuration of RCaml *)
    (* Verifier of effectful OCaml programs based on CPS transformation *)
    | EffCaml of EffCaml.Config.t  (** configuration of EffCaml *)
    (* HFL validity checkers built on RCaml's lambda-HFL modes *)
    | MuValHFL of MuValHFL.Config.t  (** configuration of MuValHFL *)
    | MuValQHFL of MuValQHFL.Config.t  (** configuration of MuValQHFL *)
    (* C programs to MuVal through Frama-C, clang 19 and LLVM IR *)
    | Athena of Athena.Config.t  (** configuration of Athena *)
    (* printers *)
    | Printer of Printer.Config.t
    (* several of the above, tried one after another *)
    | Portfolio of portfolio
  [@@deriving yojson]

  (* A sequential portfolio: the stages run one after another, each in a
     forked copy of this program, until one gives a definite answer
     (Common.SequentialPortfolio states what is printed).  Read from
     [["Portfolio", {"stages": [stage, ...]}]].  Invariants established by
     [instantiate_ext_files]: at least one stage, every stage's solver
     loaded (an [Instance]) and not itself a portfolio, every time limit
     finite and positive. *)
  and portfolio = { stages : stage list }

  and stage = {
    solver : t Common.Util.ext_file;
        (** the stage's configuration, a file of [config/solver/] or one
            written inline *)
    time_limit_s : float option; [@default None]
        (** seconds of wall-clock time the stage may run before it is stopped;
            [None]: until it ends, an outside limit on the whole run still
            applying *)
  }

  module type ConfigType = sig
    val config : t
  end

  let rec instantiate_ext_files cfg =
    let open Or_error in
    match cfg with
    | Z3Sat cfg ->
        Z3Sat.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (Z3Sat cfg)
    | MiniSat cfg ->
        MiniSat.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (MiniSat cfg)
    | HOMCSat cfg ->
        HOMCSat.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (HOMCSat cfg)
    | Z3Smt cfg ->
        Z3Smt.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (Z3Smt cfg)
    | TRecS cfg ->
        TRecS.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (TRecS cfg)
    | HorSat2 cfg ->
        HorSat2.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (HorSat2 cfg)
    | PCSat cfg ->
        PCSat.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (PCSat cfg)
    | SPACER cfg ->
        SPACER.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (SPACER cfg)
    | Hoice cfg ->
        Hoice.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (Hoice cfg)
    | OptPCSat cfg ->
        OptPCSat.Config.instantiate_ext_files cfg >>= fun cfg ->
        Ok (OptPCSat cfg)
    | PolyQEnt cfg ->
        PolyQEnt.Config.instantiate_ext_files cfg >>= fun cfg ->
        Ok (PolyQEnt cfg)
    | PolyQEntTempl cfg ->
        PolyQEntTempl.Config.instantiate_ext_files cfg >>= fun cfg ->
        Ok (PolyQEntTempl cfg)
    | MuVal cfg ->
        MuVal.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (MuVal cfg)
    | MuCyc cfg ->
        MuCyc.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (MuCyc cfg)
    | MuStrat cfg ->
        MuStrat.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (MuStrat cfg)
    | RCaml cfg ->
        RCaml.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (RCaml cfg)
    | EffCaml cfg ->
        EffCaml.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (EffCaml cfg)
    | MuValHFL cfg ->
        MuValHFL.Config.instantiate_ext_files cfg >>= fun cfg ->
        Ok (MuValHFL cfg)
    | MuValQHFL cfg ->
        MuValQHFL.Config.instantiate_ext_files cfg >>= fun cfg ->
        Ok (MuValQHFL cfg)
    | Athena cfg ->
        Athena.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (Athena cfg)
    | Printer cfg ->
        Printer.Config.instantiate_ext_files cfg >>= fun cfg -> Ok (Printer cfg)
    | Portfolio { stages } ->
        (if List.is_empty stages then
           error_string "a Portfolio configuration needs at least one stage"
         else return ())
        >>= fun () ->
        all
          (List.map stages ~f:(fun stage ->
               (match stage.time_limit_s with
               | Some t when not (Float.is_finite t && Float.(t > 0.)) ->
                   error_string
                   @@ sprintf "a Portfolio stage's time_limit_s must be \
                               finite and positive (got %g)" t
               | _ -> return ())
               >>= fun () ->
               (match stage.solver with
               | Common.Util.ExtFile.Filename filename -> load_config filename
               | Instance cfg -> instantiate_ext_files cfg)
               >>= function
               | Portfolio _ ->
                   error_string "a Portfolio stage cannot be a Portfolio"
               | cfg ->
                   return
                     { stage with solver = Common.Util.ExtFile.Instance cfg }))
        >>= fun stages -> Ok (Portfolio { stages })

  (* the one reader of a solver configuration file, a portfolio's stages
     included *)
  and load_config filename =
    let open Or_error in
    Common.Util.or_error_try_with_sync (fun () -> Yojson.Safe.from_file filename)
    >>= fun raw_json ->
    match of_yojson raw_json with
    | Ok x -> instantiate_ext_files x
    | Error msg ->
        error_string
        @@ sprintf "Invalid Solver Configuration (%s): %s" filename msg

  (* the backend's name, as a configuration file's first word writes it *)
  let name_of cfg =
    match to_yojson cfg with
    | `List (`String name :: _) -> name
    | _ -> "?"

  (* The configuration a plain run of this process solves with: [cfg]
     itself, unless it is a portfolio.  A portfolio's stages are run by
     Common.SequentialPortfolio, which forks a copy of this process per stage
     and returns only in a copy, with that copy's stage, so the caller goes on
     to solve as a plain run of the stage would; the calling process itself
     prints the portfolio's answer and ends there.  Assumes [cfg] is
     instantiated ([load_config]), and, for a portfolio, what
     SequentialPortfolio.run assumes: no domain spawned yet and nothing
     pending on standard output. *)
  let stage_to_run ~print = function
    | Portfolio { stages } ->
        let solver_of stage =
          Common.Util.ExtFile.unwrap_or_abort stage.solver
        in
        let i =
          Common.SequentialPortfolio.run ~print
            (List.map stages ~f:(fun stage ->
                 (name_of (solver_of stage), stage.time_limit_s)))
        in
        solver_of (List.nth_exn stages i)
    | cfg -> cfg

  (* Whether the configuration a run solves with asks for Z3 objects to be
     held until their context is deleted ([Z3interface.hold_objects]): a
     top-level PCSat, MuVal or MuCyc configuration, or the one an Athena
     configuration names as its solver (the SV-COMP route); never a solver
     nested deeper, since the setting is process-wide and must be made before
     any solver domain exists.  Assumes [cfg] is instantiated
     ([load_config]); an Athena solver file that cannot be read asks for
     nothing (its reading fails later, where it is solved). *)
  let hold_z3_objects = function
    | PCSat c -> c.PCSat.Config.z3.hold_objects
    | MuVal c -> c.MuVal.Config.hold_z3_objects
    | MuCyc c -> c.MuCyc.Config.hold_z3_objects
    | Athena c -> (
        match Common.Util.ExtFile.unwrap c.Athena.Config.solver with
        | Ok (FixpointSolver.Config.MuVal m) -> m.MuVal.Config.hold_z3_objects
        | Ok (FixpointSolver.Config.PCSat p) -> p.PCSat.Config.z3.hold_objects
        | Ok _ | Error _ -> false)
    | _ -> false

  (* The backend a muCLP/LTS solver configuration names, as this
     configuration's constructor of the same name with the same payload.
     Contract: the identity on payloads, and every constructor of
     [FixpointSolver.Config.t] has its namesake here, so a route that names its
     backend with that type (Athena) is solved here exactly as a top-level
     configuration naming the same backend would be. *)
  let of_fixpoint_solver : FixpointSolver.Config.t -> t = function
    | FixpointSolver.Config.MuVal c -> MuVal c
    | MuCyc c -> MuCyc c
    | MuStrat c -> MuStrat c
    | PCSat c -> PCSat c
    | Printer c -> Printer c
end

(* Which backends solve which problem class — the one table behind
   [main.ml]'s compatibility check.  It lists exactly the [Config.t]
   constructors the corresponding [solve_*] function below has an arm for,
   with one deliberate exception: [solve_lts]/[solve_plts] have a [PCSat] arm
   that calls [PCSP.Problem.of_lts], which refuses every input,
   so [PCSat] is not offered for LTS problems.  A second exception:
   [solve_sygus]/[solve_pcsp] have a [PolyQEnt] arm, but PolyQEnt decides
   polynomial quantified entailments, whose unknowns are real-valued template
   coefficients, and a predicate (or function) constraint problem is a
   different problem; it declined every such input with an [error:] line.
   Reaching that problem through PolyQEnt is a template reduction, which
   would be a configuration of the predicate constraint solver, not this
   backend, so [PolyQEnt] is offered for no predicate constraint class and
   the pairing is refused up front; the arms are kept, though no command line
   reaches them.  [PolyQEnt]'s own class is [-p pqe] ([solve_pqe]).
   That reduction is [PolyQEntTempl], offered for [-p pcsp] only: it declines
   (answers [unknown]) every problem whose unknowns its templates do not cover.
   A third: [Portfolio] has no [solve_*] arm, since main.ml replaces it before
   selecting a solving arm by the stage a forked copy runs, separately for
   each SMT session check ([Config.stage_to_run]); it is offered what all
   its stages are offered.
   [script/check_dispatch.sh] is the oracle that this table and the [solve_*]
   arms agree: it runs every (backend, problem) pair and reports any accepted
   pair that ends in [unimplemented] or an exception. *)
let rec supports (cfg : Config.t) (p : ProblemKind.t) =
  let open ProblemKind in
  let sat_backends = function
    | Config.Z3Sat _ | MiniSat _ | HOMCSat _ | Printer _ -> true
    | _ -> false
  in
  let pcsp_backends = function
    | Config.PCSat _ | SPACER _ | Hoice _ | MuVal _ | MuCyc _ | MuStrat _
    | Printer _ -> true
    | _ -> false
  in
  let muclp_backends = function
    | Config.MuVal _ | MuCyc _ | MuStrat _ | Printer _ -> true
    | _ -> false
  in
  match (cfg, p) with
  (* a portfolio takes what every one of its stages takes, so that whichever
     stage ends up answering was offered a pairing it supports *)
  | Config.Portfolio { stages }, _ ->
      (not (List.is_empty stages))
      && List.for_all stages ~f:(fun stage ->
             match stage.Config.solver with
             | Common.Util.ExtFile.Instance cfg -> supports cfg p
             | Filename _ -> false)
  | _, _ -> (
  match p with
  | PSAT -> sat_backends cfg
  | PDQSAT | PHOSAT -> (
      match cfg with Config.HOMCSat _ | Printer _ -> true | _ -> false)
  | PSMT -> (
      match cfg with
      | Config.Z3Smt _ | MuCyc _ | MuStrat _ | Printer _ -> true
      | _ -> false)
  (* TRecS and HorSat2 take only the HORS problems of [-p homc] and EffCaml
     both kinds; the command line refuses an EHMTT for TRecS or HorSat2 once
     the input is read, since the extension, which tells the two apart, is
     not known here *)
  | PHOMC -> (
      match cfg with
      | Config.TRecS _ | HorSat2 _ | EffCaml _ | Printer _ -> true
      | _ -> false)
  | PSyGuS -> pcsp_backends cfg
  | PPCSP -> (
      match cfg with Config.PolyQEntTempl _ -> true | _ -> pcsp_backends cfg)
  | PCHCMax -> ( match cfg with Config.OptPCSat _ -> true | _ -> false)
  (* a PQE system read from PolyQEnt's input language is what the PolyQEnt
     backend decides, whichever of its back ends the configuration selects *)
  | PPQE -> ( match cfg with Config.PolyQEnt _ -> true | _ -> false)
  (* a temporal specification of a T2 program ([.mucal]) is reduced to a
     muCLP problem before any backend sees it *)
  | PMuCLP | PCLTL | PCCTL | PLTSMuCal -> muclp_backends cfg
  | PMuCLPInter | PLTSTermInter -> (
      match cfg with Config.MuVal _ -> true | _ -> false)
  (* the printer prints the QFL problem the input reduces to, in the syntax
     of [-p qfl], solving nothing *)
  | PPGCL | PSGCL -> (
      match cfg with Config.MuVal _ | Printer _ -> true | _ -> false)
  (* MuCyc answers QFL when its config sets [stochastic_horn] (the stochastic
     Horn clause search) or [qfl_bounded_eval] (exact bounded evaluation, a
     refutation baseline), and refuses otherwise *)
  | PQFL -> (
      match cfg with
      | Config.MuVal _ | Printer _ -> true
      | MuCyc c -> c.MuCyc.Config.stochastic_horn || c.MuCyc.Config.qfl_bounded_eval
      | _ -> false)
  | PLTSSafe | PLTSNSafe | PLTSTerm | PLTSNTerm | PLTSBuchi | PLTSExBuchi
  | PPLTSTerm | PPLTSNTerm | PLLVMTerm | PLLVMConc ->
      muclp_backends cfg
  (* a relational specification is reduced to a predicate constraint problem
     with well-founded and functional unknowns and head disjunctions, which
     PCSat solves; the printer prints it as a [.clp] file *)
  | PLTSRel -> (
      match cfg with Config.PCSat _ | Printer _ -> true | _ -> false)
  (* PCSat takes the safety problem only, whose predicates are all greatest
     fixpoints, and returns its solution, which the witness is built from *)
  | PLLVMSafe -> (
      muclp_backends cfg || match cfg with Config.PCSat _ -> true | _ -> false)
  | POCaml -> (
      match cfg with Config.RCaml _ | EffCaml _ -> true | _ -> false)
  (* MuVal reads an HES as a muCLP only at order 1 and refuses any other by
     name; the printer prints the HES in a dialect, as OCaml or as a muCLP *)
  | PHFL -> (
      match cfg with
      | Config.MuValHFL _ | MuVal _ | Printer _ -> true
      | _ -> false)
  | PQHFL -> (
      match cfg with Config.MuValQHFL _ | Printer _ -> true | _ -> false)
  (* Athena's route reads a C program its own way; the C frontend's MuVal
     configurations keep [-p cltl]/[-p cctl] *)
  | PCTerm | PCSafe | PCMemSafe | PCTermMemSafe | PCNoOverflow | PCMemCleanup
  | PCNoDataRace
    -> (
      match cfg with Config.Athena _ -> true | _ -> false)
  | PBTOR2 -> (
      match cfg with
      | Config.PCSat _ | SPACER _ | MuCyc _ | Printer _ -> true
      | _ -> false)
  (* a type definition is translated, not solved: there is no question to
     answer, so only the printer takes it *)
  | PXMLType -> ( match cfg with Config.Printer _ -> true | _ -> false))

module type SolverType = sig
  val solve_sat : SAT.Problem.t -> unit Or_error.t
  val solve_dqsat : DQSAT.Problem.t -> unit Or_error.t
  val solve_hosat : HOSAT.Problem.t -> unit Or_error.t
  (* [threshold] is the file's [(set-info :threshold q)]; only MuCyc's
     probabilistic solvers read it, and every other backend ignores it *)
  val solve_smt : ?threshold:Q.t -> SMT.Problem.t -> unit Or_error.t
  val solve_homc : HOMC.Problem.t -> unit Or_error.t

  val solve_sygus :
    ?filename:string option ->
    SyGuS.Problem.Make(SyGuS.Problem.ExtTerm).t ->
    unit Or_error.t

  val solve_pcsp :
    ?bpvs:Ast.Ident.tvar_set ->
    ?filename:string option ->
    ?require_context_model:bool ->
    PCSP.Problem.t ->
    unit Or_error.t

  val solve_chcopt :
    ?filename:string option -> CHCOpt.Problem.t -> unit Or_error.t

  val solve_pqe : PCSP.Problem.t -> unit Or_error.t
  (** a polynomial quantified entailment problem ([-p pqe]), answered in
      PolyQEnt's report shape *)

  val solve_muclp : MuCLP.Problem.t -> unit Or_error.t

  val solve_muclp_lts :
    ?after_verdict:
      (Common.Verdict.t -> LLVMWitness.Certificate.t option -> unit) ->
    ?inexact:string ->
    ?template_tiers:(Ast.Ident.pvar * int list) list ->
    MuCLP.Problem.t ->
    unit Or_error.t
  (** a muCLP problem stated by a program frontend, answered in the LTS
      vocabulary ([YES]/[NO]/[MAYBE]) the competition wrappers read.
      [after_verdict] is called once the verdict line is printed, with the
      verdict and, from a backend that returns it, the evidence of the side
      that decided it, in the terms of the problem as given
      (LLVMWitness.Certificate: invariants and transitions for a YES, the
      path for a NO).  PCSat returns the invariants of a YES, and the path
      of a NO when its refutation records the examples (not when its
      preprocessing alone refuted the problem); MuVal, when its
      configuration asks for its certificate, the invariants and the checked
      rankings' transitions of a YES and the replayed path of a NO its
      primal (or ground decision) gave, and then writes its own certificate
      lines to standard error, not after the verdict.  [inexact], the reason
      the problem over-approximates the program, turns a NO into MAYBE (with
      the reason on stderr, and no evidence passed on), since only a YES of
      such a problem is an answer.  [template_tiers], a tier per argument
      position of some predicates of the problem (lower to be read first by
      the first candidate solutions), is a hint the MuVal backend takes when
      its configuration's [template_tiers] asks; every other backend, and
      MuVal by default, ignores it, and no answer depends on it. *)

  val solve_muclp_obligations :
    approximate:string option ->
    derived:(string * string list) list ->
    (string * MuCLP.Problem.t) list ->
    unit Or_error.t
  (** several named problems of one input, one [name: YES|NO|MAYBE] line
      each, then the answers [derived] from them (valid when all the named
      ones are, invalid when one is); with [approximate], the reason an
      invalid answer may not be one of the program, an invalid answer is
      MAYBE *)

  val solve_muclp_interactive : MuCLP.Problem.t -> unit Or_error.t
  val solve_qfl : ?header:string -> QFL.Problem.t list -> unit Or_error.t
  (** solved, or printed as [.qhes] by the printer after [header] as a
      comment *)

  val automaton_route : unit -> LTS.Problem.automaton_route
  (** how [-p ltsmucal] reduces a linear-time property to an automaton
      product, as the backend's configuration states it *)

  val frozen_location_invariants : unit -> bool
  (** whether [-p ltsmucal]'s automaton reductions apply their exact
      rewrites of the product (frozen-variable atoms, facts and location
      invariants, and the pruning of accept-all automaton states), as the
      backend's configuration states it *)

  val muclp_of_lts :
    print:(string lazy_t -> unit) -> LTS.Problem.t -> MuCLP.Problem.t
  (** the muCLP problem [solve_lts] solves for a transition system and a
      mode with a fixpoint backend: the system simplified by
      [LTS.Problem.analyze] with the backend's options, then
      [MuCLP.Util.of_lts] *)

  val muclp_of_parity_lts :
    print:(string lazy_t -> unit) ->
    priority:(string, int) Map.Poly.t ->
    top:int ->
    LTS.Problem.lts ->
    MuCLP.Problem.t
  (** the muCLP problem stating that every run of a transition system meets
      the min-even parity condition that gives each location in [priority]
      its value and every other location [top] (at least every value in
      [priority]): the system simplified as [muclp_of_lts] does, keeping the
      locations of [priority], then [MuCLP.Util.parity_of_lts] *)

  val lts_division : unit -> LTS.Problem.division
  (** how the T2 reader reads [/] in a file with a [BUCHI] line, as the
      backend's configuration states it *)

  val frontend : unit -> Common.FrontendConfig.t
  (** how the input is read before it is solved, as the backend's
      configuration states it; [Common.FrontendConfig.default] for a backend
      whose configuration has no [frontend] member *)

  val lts_integers : unit -> Ast.IntegerReading.t Or_error.t
  (** how the T2 reader reads a file's integers, as the backend's
      configuration states it ([t2_integers]); an error when a portfolio's
      stages state different readings *)

  val temporal_semantics : unit -> LTS.TemporalSemantics.t
  (** the reading of a temporal property of a program, as the backend's
      configuration states it; [LTS.TemporalSemantics.default] for a backend
      whose configuration has no such field *)

  val solve_lts :
    print:(string lazy_t -> unit) -> ?inexact:string -> LTS.Problem.t -> unit Or_error.t
  (** [inexact], the reason the LTS over-approximates the program it was
      translated from, turns a NO into MAYBE (with the reason on stderr),
      as for [solve_muclp_lts] *)

  val solve_lts_interactive :
    print:(string lazy_t -> unit) -> LTS.Problem.lts -> unit Or_error.t

  val solve_plts :
    print:(string lazy_t -> unit) -> PLTS.Problem.t -> unit Or_error.t

  val solve_ml : string -> unit Or_error.t

  val solve_hfl : string -> unit Or_error.t
  (** an HES file or its OCaml representation, by its file name *)

  val solve_qhfl : string -> unit Or_error.t
  (** an OCaml file in an expectation mode, by its file name *)
  val solve_c :
    print:(string lazy_t -> unit) ->
    data_model:Athena.Pipeline.data_model ->
    property:Athena.Pipeline.property ->
    string ->
    unit Or_error.t
  (** a C program by Athena's route, answered in the LTS vocabulary
      ([YES]/[NO]/[MAYBE]) the competition wrappers read; termination of a
      memory-safe program answers [UNSAFE] for a reachable violation, which
      termCOMP scores as MAYBE but tells apart from a lack of answer; under
      [undefined_behaviour] [Three_valued] an answer that depends on how
      undefined behaviour is compiled is [UB-DEPENDENT].
      The configuration's [signed_overflow] is the reading of signed
      overflow; a no-overflow question reads none, its answer being decided
      at the first overflow.  Notes on
      standard error, before solving: under [Arbitrary_value] that a NO or a
      violation may rest on a value chosen for an overflowing operation;
      under [Wraps] with [Mathematical] integers that they are read as
      [Wrapping]. *)
  val solve_btor2 :
    print:(string lazy_t -> unit) ->
    ?witness:BTOR2.Witness.target ->
    ?strict:bool ->
    BTOR2.Problem.ts ->
    unit Or_error.t

  val solve_xmltype : Grammar.RegTreeExpReader.defs -> unit Or_error.t
end

(* the solver configuration, under a name the functors below do not
   shadow with their parameter *)
module SolverConfig = Config

(* every [solve_*] but [solve_c], which solves with a configuration nested
   in its own and so instantiates this functor again *)
module Base (Config : Config.ConfigType) = struct
  open Or_error.Monad_infix

  let solve_sat cnf =
    match Config.config with
    | Z3Sat cfg ->
        let module Z3Sat = Z3Sat.Solver.Make (struct
          let config = cfg
        end) in
        Z3Sat.solve ~print_sol:true cnf >>= fun _ -> Ok ()
    | MiniSat cfg ->
        let module MiniSat = MiniSat.Solver.Make (struct
          let config = cfg
        end) in
        MiniSat.solve ~print_sol:true cnf >>= fun _ -> Ok ()
    | HOMCSat cfg ->
        let module HOMCSat = HOMCSat.Solver.Make (struct
          let config = cfg
        end) in
        HOMCSat.solve ~print_sol:true cnf >>= fun _ -> Ok ()
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_sat cnf;
        Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_sat"

  let solve_dqsat dqsat =
    match Config.config with
    | HOMCSat cfg ->
        let module HOMCSat = HOMCSat.Solver.Make (struct
          let config = cfg
        end) in
        HOMCSat.solve_dqsat ~print_sol:true dqsat >>= fun _ -> Ok ()
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_dqsat dqsat;
        Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_dqsat"

  let solve_hosat hosat =
    match Config.config with
    | HOMCSat cfg ->
        let module HOMCSat = HOMCSat.Solver.Make (struct
          let config = cfg
        end) in
        HOMCSat.solve_hosat ~print_sol:true hosat >>= fun _ -> Ok ()
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_hosat hosat;
        Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_hosat"

  let solve_smt ?threshold phi =
    match Config.config with
    | Z3Smt cfg ->
        let module Z3Smt = Z3Smt.Solver.Make (struct
          let config = cfg
        end) in
        Z3Smt.solve ~print_sol:true phi >>= fun _ -> Ok ()
    | MuCyc cfg ->
        let module MuCyc = MuCyc.Solver.Make (struct
          let config = cfg
        end) in
        MuCyc.solve_smt ~print_sol:true ?threshold phi >>= fun _ -> Ok ()
    | MuStrat cfg ->
        let module MuStrat = MuStrat.Solver.Make (struct
          let config = cfg
        end) in
        MuStrat.solve_smt ~print_sol:true phi >>= fun _ -> Ok ()
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_smt phi;
        Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_smt"

  let solve_homc homc =
    match Config.config with
    | TRecS cfg ->
        let module TRecS = TRecS.Solver.Make (struct
          let config = cfg
        end) in
        TRecS.solve ~print_sol:true homc >>= fun _ -> Ok ()
    | HorSat2 cfg ->
        let module HorSat2 = HorSat2.Solver.Make (struct
          let config = cfg
        end) in
        HorSat2.solve ~print_sol:true homc >>= fun _ -> Ok ()
    | EffCaml cfg ->
        let module EffCaml = EffCaml.Solver.Make (struct
          let config = cfg
        end) in
        EffCaml.solve_homc ~print_sol:true homc >>= fun _ -> Ok ()
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_homc homc;
        Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_homc"

  (* The same treatment as [solve_pcsp] below: a backend that cannot carry a
     predicate kind refuses the problem with [NoTemplate], and a refusal is an
     unsupported input, reported as the ordinary verdict [unknown].  An [Int]- or
     [Real]-returning [synth-fun] is a function to synthesise and gets such a
     kind, so every backend but PCSat refuses it. *)
  let rec solve_sygus ?(filename = None) sygus =
    try solve_sygus_aux ~filename sygus
    with PCSP.Problem.NoTemplate reason ->
      print_endline "unknown";
      prerr_endline ("unsupported input: " ^ reason);
      Ok ()

  (* One run prints one answer.  A backend called with [~print_sol:true]
     (PCSat, MuVal, MuStrat, MuCyc, Mu2CHC, PolyQEnt) prints its verdict
     itself, in its configured format -- under PCSat's SyGuS format the
     [define-fun]s alone -- so its arm prints nothing more; an arm that adds a
     line of its own calls its backend without [~print_sol].  Printing in both
     places put [sat,0] and then [sat] on stdout. *)
  and solve_sygus_aux ~filename sygus =
    let pcsp = PCSP.Problem.of_sygus sygus in
    match Config.config with
    | PCSat cfg ->
        let module PCSat = PCSat.Solver.Make (struct
          let config = cfg
        end) in
        let synth_funs, _, _ = sygus in
        PCSat.solve ~filename ~print_sol:true
          ~sygus_signature:(Map.Poly.map synth_funs ~f:fst)
          pcsp
        >>= fun _ -> Ok ()
    | SPACER cfg ->
        let module SPACER = SPACER.Solver.Make (struct
          let config = cfg
        end) in
        SPACER.solve pcsp >>= fun solution ->
        Out_channel.print_endline (PCSP.Problem.str_of_solution solution);
        Out_channel.flush stdout;
        Ok ()
    | Hoice cfg ->
        let module Hoice = Hoice.Solver.Make (struct
          let config = cfg
        end) in
        Hoice.solve pcsp >>= fun solution ->
        Out_channel.print_endline (PCSP.Problem.str_of_solution solution);
        Out_channel.flush stdout;
        Ok ()
    | MuVal cfg ->
        let module MuVal = MuVal.Solver.Make (struct
          let config = cfg
        end) in
        MuVal.solve_pcsp ~print_sol:true pcsp >>= fun _ -> Ok ()
    | MuStrat cfg ->
        let module MuStrat = MuStrat.Solver.Make (struct
          let config = cfg
        end) in
        MuStrat.solve_pcsp ~print_sol:true pcsp >>= fun _ -> Ok ()
    | MuCyc cfg ->
        let module MuCyc = MuCyc.Solver.Make (struct
          let config = cfg
        end) in
        (* the input's [(set-info :coar-lemma ...)] claims, which only the
           relational search reads, and only once it has proved them *)
        MuCyc.solve_pcsp ~print_sol:true
          ~lemmas:(Ast.LogicOld.get_pred_lemmas ())
          pcsp
        >>= fun _ -> Ok ()
    | PolyQEnt cfg ->
        let module PolyQEnt = PolyQEnt.Solver.Make (struct
          let config = cfg
        end) in
        PolyQEnt.solve ~print_sol:true pcsp >>= fun _ -> Ok ()
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_pcsp pcsp >>= fun _ -> Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_sygus"

  (* [dq_spec_attempt cfg pcsp]: with [cfg.dq_spec_solver] set and [pcsp] a
     dependency-quantified system of the shape [PCSP.DqSpec] reads, solve its
     specialisation with that (Spacer) configuration and return the verdict
     it transfers, [Some (verdict, witness)]: [unsat] always (every
     specialised clause is an instance of an input clause; no witness), [sat]
     only when the specialisation is exact and Spacer's model passes a
     clause-by-clause validity check against it (the witness is the model
     read back on the input's unknowns).  [None] for any other outcome (a
     refusal, [unknown], a failed check, a non-Spacer configuration, an
     exception other than an asynchronous one), with the reason on standard
     error.  Prints nothing on standard output. *)
  let dq_spec_attempt (cfg : PCSat.Config.t) pcsp =
    match cfg.dq_spec_solver with
    | None -> None
    | Some path -> (
        let declined why =
          Common.PhaseTime.event "dq-spec/declined";
          prerr_endline ("dq-spec: declined: " ^ why);
          None
        in
        try
          match PCSP.DqSpec.build pcsp with
          | None -> None
          | Some spec -> (
              prerr_endline
                ("dq-spec: " ^ PCSP.DqSpec.str_of_stats spec.PCSP.DqSpec.stats);
              match SolverConfig.load_config path with
              | Error e -> declined (Error.to_string_hum e)
              | Ok (SolverConfig.SPACER scfg) -> (
                  let module S = SPACER.Solver.Make (struct
                    let config = scfg
                  end) in
                  match S.solve ~print_sol:false spec.PCSP.DqSpec.problem with
                  | Ok (PCSP.Problem.Unsat _) -> Some ("unsat", None)
                  | Ok (PCSP.Problem.Sat sol) ->
                      if spec.PCSP.DqSpec.stats.PCSP.DqSpec.exact
                         && spec.PCSP.DqSpec.stats.PCSP.DqSpec.free = 0
                         && SPACER.Solver.solution_valid ~timeout:None
                              ~undecided_valid:false ~on_undecided:ignore
                              spec.PCSP.DqSpec.problem sol
                      then
                        Some ("sat", Some (PCSP.DqSpec.str_of_witness spec sol))
                      else declined "sat not transferred (inexact, free clauses or a failed check)"
                  | Ok _ -> declined "no verdict from the specialisation"
                  | Error e -> declined (Error.to_string_hum e))
              | Ok _ -> declined "the configuration is not a Spacer one")
        with
        | PCSP.DqSpec.Refuse why -> declined why
        | e when not (Common.Timer.is_async e) ->
            declined ("exception " ^ Exn.to_string e))

  (* [dq_spec_print cfg (verdict, witness)]: print a verdict of
     [dq_spec_attempt] as the answer of the run, in [cfg]'s format; the
     witness goes to standard output beside the verdict when [cfg] checks
     solutions, to standard error otherwise. *)
  let dq_spec_print (cfg : PCSat.Config.t) (v, witness) =
    Common.PhaseTime.event "dq-spec/fired";
    Common.ForkGuard.before_verdict ();
    print_endline
      (match cfg.sol_printer with
      | Common.Util.ExtFile.Instance
          { PCSat.SolPrinter.Config.format = Verdict_and_iterations; _ } ->
          v ^ ",0"
      | _ -> v);
    Option.iter witness ~f:(fun w ->
        if cfg.check_solution then print_endline w else prerr_endline w)

  (* [with_dq_spec_race cfg pcsp solve]: [solve ()] (the constraint solver on
     [pcsp], which prints its own verdict), raced against [dq_spec_attempt cfg
     pcsp] in a forked copy of this process when [cfg.dq_spec_solver] is set
     and [pcsp] declares a dependent unknown; just [solve ()] otherwise.

     The first verdict to be printed is the run's.  The copy builds the
     specialisation, solves and checks it, and when it has a verdict asks for
     the right to answer ([PCSatCommon.ParallelRace.start]); given it, it
     prints that verdict and ends the run, and this process, which is then
     parked, prints nothing more.  A copy with no verdict (a refusal, Spacer's
     [unknown], a failed check, a crash) ends silently, and [solve ()] goes
     on alone.  When [solve ()] reaches its verdict first -- any verdict,
     [unknown] included -- the race is finished just before that verdict is
     printed ([Common.ForkGuard.before_verdict], through which every verdict
     of the constraint solver is printed), which kills the copy, or, when the
     copy has been given the run in the meantime, never returns; and once
     more when [solve ()] returns or raises (a timeout, an error printed by a
     caller), so no copy outlives the call and nothing is printed beside the
     copy's answer.  Neither side waits for the other beyond that, so the
     race costs the run a second core and never its time.

     Sound because each side's verdict is one the sequential order could
     print: the copy's is [dq_spec_attempt]'s (see there), the process's is
     the solver's own.  When no copy can be forked (the process has a domain,
     the memory budget refuses it) only [solve ()] runs: the attempt has no
     time bound of its own, so it is not run in its sequential place.

     Assumes no solver domain exists yet (as [ParallelRace.start] does).  The
     finishing hook is installed in this process only: a copy that the
     solver forks later inherits it and must not kill a sibling, so it acts
     only in the process that started the race, and is removed when
     [solve ()] ends. *)
  let with_dq_spec_race (cfg : PCSat.Config.t) pcsp solve =
    match cfg.dq_spec_solver with
    | None -> solve ()
    (* a problem with no dependent unknown: [dq_spec_attempt] would return
       [None] at once, printing nothing, so the copy would end silently;
       not forking it is the same run without the fork's cost.  A check that
       raises takes the race, where [dq_spec_attempt] reports the exception
       as before *)
    | Some _
      when not
             (try PCSP.DqSpec.has_dependent_unknowns pcsp
              with e when not (Common.Timer.is_async e) -> true) ->
        solve ()
    | Some _ -> (
        match
          PCSatCommon.ParallelRace.start ~reads:`None ~site:"dq-spec-race"
            ~reason:"dq-spec-copy-answered"
            (fun () -> dq_spec_attempt cfg pcsp)
        with
        | `Won answer ->
            dq_spec_print cfg answer;
            Ok ()
        | `Not_started ->
            Common.PhaseTime.event "dq-spec/not-forked";
            prerr_endline "dq-spec: declined: no copy could be forked";
            solve ()
        | `Racing race ->
            let owner = Core_unix.getpid () in
            let finished = ref false in
            let finish_once () =
              if (not !finished) && Pid.equal (Core_unix.getpid ()) owner
              then (
                finished := true;
                PCSatCommon.ParallelRace.finish race)
            in
            let hook = !Common.ForkGuard.verdict_hook in
            Common.ForkGuard.verdict_hook :=
              (fun () ->
                finish_once ();
                hook ());
            Common.Timer.protect
              ~finally:(fun () ->
                if Pid.equal (Core_unix.getpid ()) owner then
                  Common.ForkGuard.verdict_hook := hook;
                finish_once ())
              solve)


  (* A backend that cannot carry this problem's predicate kinds refuses it, and a
     refusal is an UNSUPPORTED INPUT rather than an internal error: it is reported
     as the ordinary verdict [unknown], with the reason on the diagnostic stream.
     Delivered as an escaping exception instead, it would reach the user as a
     backtrace with nothing on the verdict stream, and a harness reads a non-zero
     exit with no verdict as the tool CRASHING, so a backend behaving correctly
     would be recorded as the one outcome a dispatch check exists to catch.  The constraint solver catches the same
     exception inside its own coordinator and answers the same way; this is that
     treatment for the backends that raise it at the entry the dispatcher calls. *)
  let rec solve_pcsp ?(bpvs = Set.Poly.empty) ?(filename = None)
      ?(require_context_model = false) pcsp =
    let run () =
      Ast.LogicOld.with_declared_measures
        (PCSP.Problem.params_of pcsp).PCSP.Params.declared_measures ~f:(fun () ->
      try
      (* SMT-LIB file contexts require a model of definitions AND assertions.
         Clause validity alone is vacuous for an inconsistent environment.
         Internal pCSP calls keep their per-background-structure semantics;
         the file entry explicitly requests this additional obligation.
         Check the full environment before any backend preprocessing/pruning.
         A body can constrain an unknown also constrained by a clause; checking
         definitions alone misses that contradiction if preprocessing drops the
         clause. Close each original clause's own universal environment, leaving
         definition-site globals free. Ordinary first-order satisfiability is
         only a necessary relaxation of kind/dependency/uniformity obligations,
         not a solution or a pruning certificate. *)
      (* Definitions that no constraint reaches (directly or through another
         reached definition) are dropped, before anything below reads the
         environment, when they provably have a model in every structure
         whatever the rest denotes (constant interpretations making each of
         their equations valid): then the kept context is satisfiable exactly
         when the whole one is.  Without that proof they stay, since an unused
         definition can be inconsistent ([f x = f 0 + 1]) and make the file
         unsatisfiable.  Why: the check below cannot always find a model of an
         unused recursive definition over a global or a forall function, and
         then declined a file whose constraints never read it.  The printer
         exports the input as read, so it keeps every definition. *)
      let pcsp =
        if not require_context_model then pcsp
        else
          match Config.config with
          | Printer _ -> pcsp
          | _ ->
              let pruned = PCSP.Problem.prune_unreached_definitions pcsp in
              let kept = PCSP.Problem.fenv_of pruned in
              (* the walk follows applications only; a nullary definition
                 can also be read as a variable *)
              let read_by_constraints =
                PCSP.Problem.known_functions_read_by_constraints
                  ~applied_only:false (PCSP.Problem.fenv_of pcsp) pcsp
              in
              let read_as_variable var =
                Set.mem read_by_constraints var
                || List.exists (Map.Poly.data kept)
                     ~f:(fun (_, _, body, _, property) ->
                       Set.mem (Ast.LogicOld.Term.fvs_of body) var
                       || Set.mem (Ast.LogicOld.Formula.fvs_of property) var)
              in
              if phys_equal pruned pcsp then pcsp
              else if
                List.exists (Map.Poly.keys (PCSP.Problem.fenv_of pcsp))
                  ~f:(fun var -> (not (Map.Poly.mem kept var)) && read_as_variable var)
              then pcsp
              else if
                Z3Smt.Z3interface.omitted_definitions_have_constant_model
                  ~id:None ~kept:(PCSP.Problem.fenv_of pruned)
                  (PCSP.Problem.fenv_of pcsp)
              then (
                Common.PhaseTime.event_here "context/unreached-definitions-dropped";
                pruned)
              else pcsp
      in
      let fenv = PCSP.Problem.fenv_of pcsp in
      let original_phis () =
        (* Conversion must use this problem's known signatures, even when an
           API caller restored the parser's process-global environment. Keep
           those signatures out of the original universal closure. *)
        let known_senv = Ast.Logic.of_old_sort_env_map
            (Map.Poly.map fenv ~f:(fun (formals,sret,_,_,_) ->
                 Ast.LogicOld.Sort.mk_fun (List.map formals ~f:snd @ [sret]))) in
        PCSP.Problem.formulas_of pcsp
        |> Set.to_list
        |> List.map ~f:(fun (uni_senv, phi) ->
            Ast.LogicOld.Formula.mk_forall_if_bounded
              (Map.Poly.to_alist @@ Ast.Logic.to_old_sort_env_map uni_senv)
              (Ast.Logic.ExtTerm.to_old_fml
                 (PCSP.Problem.senv_of pcsp)
                 (Map.Poly.merge known_senv uni_senv ~f:(fun ~key:_ -> function
                      | `Left sort | `Right sort -> Some sort
                      | `Both (_,sort) -> Some sort)) phi))
      in
      let total_context = lazy (Z3Smt.Z3interface.has_total_defining_context ~id:None fenv) in
      let context_has_globals =
        List.exists (Map.Poly.data fenv) ~f:(fun (params, _, body, _, _) ->
            let references = Set.union (Ast.LogicOld.Term.fvs_of body)
                (Set.Poly.filter_map (Ast.LogicOld.Term.fvar_apps_of body) ~f:(function
                   | Ast.LogicOld.Term.FunApp (Ast.LogicOld.FVar (var, _, _), _, _) -> Some var
                   | _ -> None)) in
            Set.exists references ~f:(fun var ->
                not (Map.Poly.mem fenv var)
                && not (List.exists params ~f:(fun (formal, _) -> Poly.(formal = var)))))
      in
      (* A term the theory leaves open (a division by zero, a selector on the
         wrong constructor) is a background value exactly as a global is:
         fixed in each model and different across models.  A body reading one
         can have a model in some backgrounds and none in others -- with
         [f x = ite (div 1 0 = 0) (f x + 1) 0], none where the division
         returns 0 -- and the satisfiable full-equation question below only
         says that some background admits one. *)
      let context_has_open_terms =
        List.exists (Map.Poly.data fenv) ~f:(fun (_, _, body, _, _) ->
            Ast.ClauseOld.has_theory_open_term body)
      in
      (* A defined symbol is chosen in each background together with the
         unknowns, so one background with no defining model refutes the file:
         [f x = ite (div 1 0 = 0) (f x + 1) 0] has none where [div 1 0 = 0].
         The certificate is a variable-free constraint on the open terms that
         is satisfiable by itself and unsatisfiable with the defining
         equations and the constraints; without one nothing is claimed. *)
      let open_term_refutation = lazy (
        context_has_open_terms
        && (try
              Z3Smt.Z3interface.refutes_defining_context_by_open_term_pins
                ~phis:(original_phis ()) ~id:None fenv
            with exn when not (Common.Timer.is_async exn) -> false))
      in
      (* Over Boolean signatures, the full equation model supplies finite
         predicate tables. For a relation on the two Boolean states, WF is
         exactly the absence of the two self-loops and the two-state cycle.
         These conditions certify a joint witness, not just clause validity. *)
      let finite_boolean_constraints = lazy (
        if not (Z3Smt.Z3interface.supports_boolean_equations fenv) then None
        else
        let open Ast.LogicOld in
        let params = PCSP.Problem.params_of pcsp in
        let unknowns = Ast.Logic.to_old_sort_env_map (PCSP.Problem.senv_of pcsp) in
        let allowed var = Map.Poly.mem unknowns var || Map.Poly.mem fenv var in
        let rec boolean_signature = function
          | Sort.SArrow (arg, c) -> Term.is_bool_sort arg
              && Sort.is_pure_triple c && boolean_signature c.val_type
          | sort -> Term.is_bool_sort sort in
        let boolean_terms term =
          Set.for_all (Term.filtered_terms_of term ~f:(fun _ -> true))
            ~f:(fun term -> Term.is_bool_sort (Term.sort_of term)
                && match term with
                   | Term.FunApp (FVar (var, _, _), _, _) -> allowed var
                   | _ -> true) in
        let kinds = PCSP.Problem.kind_map_of pcsp in
        let kind_supported var = function
          | Ast.Kind.Ord -> true
          | Ast.Kind.WF -> (match Map.Poly.find unknowns var with
              | Some sort -> List.length (Sort.args_of sort) = 2
                  && boolean_signature sort
              | None -> false)
          | _ -> false in
        if Map.Poly.for_all unknowns ~f:boolean_signature
           && Map.Poly.for_alli kinds ~f:(fun ~key ~data -> kind_supported key data)
           && Map.Poly.is_empty params.dep_graph
           && Map.Poly.is_empty params.sol_space
           && Map.Poly.is_empty params.sol_for_eliminated
           && Map.Poly.is_empty params.sol_for_resolved
           && Map.Poly.is_empty params.partial_sol_targets
           && List.for_all (Map.Poly.data fenv) ~f:(fun (formals, _, body, _, _) ->
                boolean_terms body
                && Set.for_all (Term.fvs_of body) ~f:(fun var ->
                    allowed var || List.exists formals ~f:(fun (formal, _) -> Poly.(formal = var))))
           && List.for_all (original_phis ()) ~f:(fun phi ->
                Set.for_all (Formula.filtered_terms_of phi ~f:(fun _ -> true)) ~f:boolean_terms
                && Set.for_all (Formula.fvs_of phi) ~f:allowed)
        then Some (Map.Poly.to_alist kinds |> List.concat_map ~f:(fun (var,kind) ->
             match kind with
             | Ast.Kind.WF ->
                 let app x y = Formula.of_bool_term
                     (Term.mk_fsym_app (FVar (var,[T_bool.SBool;T_bool.SBool],T_bool.SBool))
                        [T_bool.make x;T_bool.make y]) in
                 [Formula.mk_neg (app false false); Formula.mk_neg (app true true);
                  Formula.mk_neg (Formula.and_of [app false true;app true false])]
             | _ -> []))
        else None)
      in
      let finite_constraints =
        if require_context_model then Lazy.force finite_boolean_constraints else None in
      let context_has_unknowns =
        let unknowns = PCSP.Problem.senv_of pcsp in
        List.exists (Map.Poly.data fenv) ~f:(fun (formals, _, body, _, _) ->
            let open Ast.LogicOld in
            let refs = Set.union (Term.fvs_of body)
                (Set.Poly.filter_map (Term.fvar_apps_of body) ~f:(function
                    | Term.FunApp (FVar (var, _, _), _, _) -> Some var
                    | _ -> None)) in
            Set.exists refs ~f:(fun var -> Map.Poly.mem unknowns var
                && not (List.exists formals ~f:(fun (formal, _) -> Poly.(formal = var))))) in
      (* [context_admission.skip_whole_questions_when_total] (PCSat): a total
         context is left to the backend without the two admission questions
         that assert the whole problem; see the field *)
      let skip_whole_questions_when_total () =
        match Config.config with
        | PCSat c ->
            c.PCSat.Config.context_admission.skip_whole_questions_when_total
        | _ -> false
      in
      (* [context_admission.full_major_every] (PCSat): see the field *)
      let admission_full_major_every =
        match Config.config with
        | PCSat c -> c.PCSat.Config.context_admission.full_major_every
        | _ -> 1
      in
      let admission =
        Common.PhaseTime.with_phase "context-admission" @@ fun () ->
        (if admission_full_major_every <= 1 then fun f -> f ()
         else
           Z3Smt.Z3interface.with_new_context_full_major_every
             admission_full_major_every)
        @@ fun () ->
        if
          require_context_model
          && Z3Smt.Z3interface.supports_defining_equations fenv
        then
          Some
            (Z3Smt.Z3interface.check_sat_base ~timeout:(Some 5000)
               ~fresh_solver:true ~defining_equations:true ~id:None fenv
               (original_phis () @ Option.value finite_constraints ~default:[]))
        else if
          require_context_model
          && (not
                (skip_whole_questions_when_total ()
                && Lazy.force total_context))
          && (try
                (* the scalar instances as before, then, where they refute
                   nothing and the context is not certified total, instances
                   over every first-order signature (datatypes, bit-vectors,
                   arrays, sequences, declared sorts), each a consequence of
                   the definitions.  A total context has a defining model in
                   every structure, so it is left to the backend, and no
                   datatype input whose only definitions are the generated
                   sizes is asked the extra question. *)
                (Z3Smt.Z3interface.supports_defining_equation_instances fenv
                 && Common.PhaseTime.with_phase "scalar-instances" (fun () ->
                        Z3Smt.Z3interface.refutes_defining_context_by_instances
                          ~phis:(original_phis ()) ~id:None fenv))
                || (not (Lazy.force total_context))
                   && Common.PhaseTime.with_phase "first-order-instances" (fun () ->
                          Z3Smt.Z3interface
                          .refutes_defining_context_by_first_order_instances
                            ~phis:(original_phis ()) ~id:None fenv)
              with exn when not (Common.Timer.is_async exn) -> false)
        then Some `Unsat
        else if
          require_context_model
          && skip_whole_questions_when_total ()
          && Lazy.force total_context
        then (
          Common.PhaseTime.event "context-admission/skip-whole-total";
          None)
        else if require_context_model && not (Map.Poly.is_empty fenv) then
          (try
             match
               Common.PhaseTime.with_phase "projection-model" (fun () ->
                   Z3Smt.Z3interface.defining_context_projection_model
                     ~id:None fenv (original_phis ()))
             with
             | Some _ -> None
             | None when Lazy.force total_context -> None
             | None
               when Option.is_some
                      (Z3Smt.Z3interface.defining_context_projection_model_over_total
                         ~id:None fenv (original_phis ())) ->
                 (* a total sub-context (on a datatype input, at least the
                    generated sizes) kept as defined, candidates for the rest *)
                 None
             | None when Lazy.force open_term_refutation -> Some `Unsat
             | None -> Some (`Unknown "no verified known-function context model")
           with exn when not (Common.Timer.is_async exn) ->
             Some (`Unknown "known-function context model conversion refused"))
        else None
      in
      match admission with
      | Some `Unsat ->
          Common.ForkGuard.before_verdict ();
          print_endline "unsat";
          Ok ()
      | Some (`Unknown reason) ->
          Common.ForkGuard.before_verdict ();
          print_endline "unknown";
          prerr_endline ("known-function context check: " ^ reason);
          Ok ()
      | Some `Timeout ->
          Common.ForkGuard.before_verdict ();
          print_endline "unknown";
          prerr_endline "known-function context check: timeout";
          Ok ()
      | Some (`Sat _) when Option.is_some finite_constraints ->
          (* A joint model is not validity in every defining model. Over this
             Boolean fragment, totality gives unique known interpretations for
             each chosen predicate table. Otherwise the clauses must not read
             the potentially underdetermined known functions. *)
          let clauses_read_known = List.exists (original_phis ()) ~f:(fun phi ->
              not (Set.is_empty (Ast.LogicOld.Formula.filtered_terms_of phi ~f:(function
                  | Ast.LogicOld.Term.Var (var,_,_)
                  | Ast.LogicOld.Term.FunApp (Ast.LogicOld.FVar (var,_,_),_,_) ->
                      Map.Poly.mem fenv var
                  | _ -> false)))) in
          Common.ForkGuard.before_verdict ();
          if not clauses_read_known || Lazy.force total_context then
            print_endline "sat"
          else (
            print_endline "unknown";
            prerr_endline "joint context model does not certify every defining interpretation");
          Ok ()
      | None | Some (`Sat _) ->
          (* An ordinary model may choose globals that the backend's kinded or
             uniform witness cannot choose. Prevent vacuous validity for the
             actual witness by requiring a defining model for every background
             interpretation when known bodies depend on such globals or on
             terms the theory leaves open.  A background with no defining model
             is one the problem must still be satisfied in (a defined symbol is
             chosen per background with the unknowns), so where the context
             reads open terms, a background whose pinned open-term values admit
             no defining model refutes it; otherwise the answer is declined,
             which is sound but incomplete. *)
          if require_context_model && context_has_unknowns then (
            let refuted = Lazy.force open_term_refutation in
            Common.ForkGuard.before_verdict ();
            if refuted then print_endline "unsat"
            else (
              print_endline "unknown";
              prerr_endline "known-function context needs a joint admissible predicate model");
            Ok ())
          else if require_context_model
             && (context_has_globals || context_has_open_terms)
             && not (Lazy.force total_context)
             && Option.is_none
                  (Z3Smt.Z3interface.defining_context_projection_model
                     ~id:None fenv [Ast.LogicOld.Formula.mk_true ()])
             && Option.is_none
                  (Z3Smt.Z3interface.defining_context_projection_model_over_total
                     ~id:None fenv [Ast.LogicOld.Formula.mk_true ()])
          then (
            let refuted = Lazy.force open_term_refutation in
            Common.ForkGuard.before_verdict ();
            if refuted then print_endline "unsat"
            else (
              print_endline "unknown";
              prerr_endline "known-function context needs a model for every background interpretation");
            Ok ())
          else
            (* A defined function is chosen once per model, before the
               universal functions, among the solutions of its equations; the
               backend's validity questions read a definition as "every
               solution", so its refutation stands only for a context with
               one solution per model, which the totality certificate shows.
               Without it the backend's [unsat] is printed as [unknown]
               (PCSat's [unsat_withheld] says why); its [sat] stands. *)
            let withheld =
              if
                require_context_model
                && (not (Map.Poly.is_empty fenv))
                && not (Lazy.force total_context)
              then
                Some
                  "a recursive definition is not certified total, so its \
                   equations may have several solutions and a refutation \
                   that holds under every one of them does not refute the \
                   choice of one"
              else None
            in
            PCSat.Solver.with_unsat_withheld withheld (fun () ->
                solve_pcsp_aux ~bpvs ~filename pcsp)
    with PCSP.Problem.NoTemplate reason ->
      Common.ForkGuard.before_verdict ();
      print_endline "unknown";
      prerr_endline ("unsupported input: " ^ reason);
      Ok ())
    in
    match Config.config with
    | PCSat c ->
        PCSat.Solver.with_seq_axiom_fork_runner c (fun () ->
            PCSat.Solver.with_left_to_right_creation c (fun () ->
            PCSat.Solver.with_drop_universe_fun_values c (fun () ->
            PCSat.Solver.with_fp_policy c (fun () ->
            PCSat.Solver.with_int_to_bv_policy c (fun () ->
            PCSat.Solver.with_words_policy c (fun () ->
            PCSat.Solver.with_flat_connective_policy c (fun () ->
                PCSat.Solver.with_z3_context_policy c (fun () ->
                    PCSat.Solver.with_seq_axiom_policy c run))))))))
    | _ -> run ()

  and solve_pcsp_aux ?(bpvs = Set.Poly.empty) ?(filename = None) pcsp =
    match Config.config with
    | PCSat cfg ->
        with_dq_spec_race cfg pcsp (fun () ->
            let module PCSat = PCSat.Solver.Make (struct
              let config = cfg
            end) in
            PCSat.solve ~bpvs ~filename ~print_sol:true ~solution_read:false
              pcsp
            >>= fun _ -> Ok ())
    | SPACER cfg ->
        let module SPACER = SPACER.Solver.Make (struct
          let config = cfg
        end) in
        SPACER.solve ~print_sol:true pcsp >>= fun _ -> Ok ()
    | Hoice cfg ->
        let module Hoice = Hoice.Solver.Make (struct
          let config = cfg
        end) in
        Hoice.solve ~print_sol:true pcsp >>= fun _ -> Ok ()
    | PolyQEnt cfg ->
        let module PolyQEnt = PolyQEnt.Solver.Make (struct
          let config = cfg
        end) in
        PolyQEnt.solve ~print_sol:true pcsp >>= fun _ -> Ok ()
    | PolyQEntTempl cfg ->
        let module PolyQEntTempl = PolyQEntTempl.Solver.Make (struct
          let config = cfg
        end) in
        PolyQEntTempl.solve ~print_sol:true pcsp >>= fun _ -> Ok ()
    | MuVal cfg ->
        let module MuVal = MuVal.Solver.Make (struct
          let config = cfg
        end) in
        MuVal.solve_pcsp ~print_sol:true pcsp >>= fun _ -> Ok ()
    | MuCyc cfg ->
        let module MuCyc = MuCyc.Solver.Make (struct
          let config = cfg
        end) in
        (* the input's [(set-info :coar-lemma ...)] claims, which only the
           relational search reads, and only once it has proved them *)
        MuCyc.solve_pcsp ~print_sol:true
          ~lemmas:(Ast.LogicOld.get_pred_lemmas ())
          pcsp
        >>= fun _ -> Ok ()
    | MuStrat cfg ->
        let module MuStrat = MuStrat.Solver.Make (struct
          let config = cfg
        end) in
        MuStrat.solve_pcsp ~print_sol:true pcsp >>= fun _ -> Ok ()
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_pcsp pcsp >>= fun _ -> Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_pcsp"

  let solve_chcopt ?(filename = None) chcopt =
    match Config.config with
    | OptPCSat cfg ->
        let module OptPCSat = OptPCSat.Solver.Make (struct
          let config = cfg
        end) in
        OptPCSat.solve ~filename ~print_sol:true chcopt |> fun _ -> Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_chcopt"

  (* A polynomial quantified entailment problem read from PolyQEnt's input
     language ([-p pqe]), decided by the PolyQEnt backend -- CoAR's own
     encoding with [Native], the external tool with [External] -- and its
     answer printed in PolyQEnt's report shape ([PolyQEnt.Report]), and the
     completeness of the last encoding on stderr.  With [Native]: [sat] only
     with values checked against every assertion, [unsat] only where the
     encoding is complete (every case affine in real universals, emptiness
     certificates included: Farkas/Motzkin at degree 1), [unknown] otherwise
     (an unsatisfiable encoding elsewhere refutes only a degree-bounded
     relaxation).  The external PolyQEnt's [unsat] stays [unknown]. *)
  let solve_pqe pqe =
    match Config.config with
    | PolyQEnt cfg ->
        let module PolyQEnt' = PolyQEnt.Solver.Make (struct
          let config = cfg
        end) in
        PolyQEnt'.solve_standalone pqe >>= fun (sol, account) ->
        if not (String.is_empty account) then prerr_endline account;
        print_endline (PolyQEnt.Report.str_of_solution pqe sol);
        Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_pqe"

  let solve_muclp muclp =
    match Config.config with
    | MuVal cfg ->
        let module MuVal = MuVal.Solver.Make (struct
          let config = cfg
        end) in
        MuVal.solve ~print_sol:true muclp >>= fun _ -> Ok ()
    | MuCyc cfg ->
        let module MuCyc = MuCyc.Solver.Make (struct
          let config = cfg
        end) in
        MuCyc.solve ~print_sol:true muclp >>= fun _ -> Ok ()
    | MuStrat cfg ->
        let module MuStrat = MuStrat.Solver.Make (struct
          let config = cfg
        end) in
        MuStrat.solve ~print_sol:true muclp >>= fun _ -> Ok ()
    | Printer cfg -> (
        let pfwcsp_side =
          match cfg.Printer.Config.muclp_format with
          | Printer.Config.PfwCSP_primal -> Some true
          | PfwCSP_dual -> Some false
          | MuCLP | Fix_smt2 | ECHC | UCHC -> None
        in
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        match pfwcsp_side with
        | Some primal ->
            (* the problem MuVal solves, reduced by MuVal itself under the
               configuration the printer names *)
            (SolverConfig.load_config cfg.muval_config >>= function
             | SolverConfig.MuVal mcfg -> Ok mcfg
             | _ ->
                 Or_error.errorf
                   "the printer's muval_config %s is not a MuVal configuration"
                   cfg.muval_config)
            >>= fun mcfg ->
            let module MuVal = MuVal.Solver.Make (struct
              let config = mcfg
            end) in
            MuVal.pfwcsp_of_query ~primal muclp >>= fun pcsp ->
            (* a reduction can give a clause with a disjunctive head, which
               the SMT-LIB2 printer refuses (a Horn clause has one head
               atom); a refusal, not a crash *)
            (try Printer.print_pcsp pcsp
             with PCSP.Problem.NoTemplate reason ->
               Common.Refusal.refuse "no SMT-LIB2 form of the %s pfwCSP: %s"
                 (if primal then "primal" else "dual")
                 reason)
        | None ->
            Printer.print_muclp muclp;
            Ok ())
    | _ -> Or_error.unimplemented "Solver.solve_muclp"

  (* A muCLP problem whose predicates are all greatest fixpoints (or [Fix],
     read as greatest) and whose quantifiers are all universal, as a pCSP: each
     predicate is an unknown [U_<name>_] constrained by [U(x) => body], and
     the query is a goal.  A solution of the pCSP is a post-fixpoint below the
     greatest one, so it proves the query, and each unknown's solution holds of
     every state the predicate is applied to.  The problem is simplified, as
     MuVal does first (which also puts a quantifier under an implication into
     a position the reduction reads), but not optimised, so every predicate
     keeps its name and its parameters. *)
  let pcsp_of_nu_muclp (muclp : MuCLP.Problem.t) =
    let muclp = MuCLP.Problem.simplify muclp in
    if
      List.exists muclp.preds ~f:(fun p ->
          Stdlib.( = ) p.MuCLP.Pred.kind Ast.LogicOld.Predicate.Mu)
    then
      Or_error.error_string
        "PCSat answers a muCLP problem only when it has no least fixpoint"
    else if not (MuCLP.Problem.has_only_forall muclp) then
      Or_error.error_string
        "PCSat answers a muCLP problem only when it has no existential \
         quantifier"
    else
      let module Reducer = MuCLP.Reducer.Make (struct
        let config =
          MuCLP.Reducer.Config.
            {
              verbose = false;
              use_dwf = false;
              reduction =
                Wf_reduction
                  {
                    restrict_ranking_to_cycles = true;
                    record_on_head = false;
                    one_relation_per_block = false;
                  };
            }
      end) in
      let muclp' =
        MuCLP.Problem.complete_psort Map.Poly.empty
        @@ MuCLP.Problem.complete_tsort
        @@ MuCLP.Problem.aconv_tvar muclp
      in
      Ok
        (fst
           (Reducer.f ~exchange:false ~messenger:None muclp'
              (Map.Poly.empty, Map.Poly.empty)))

  (* The solution of each predicate of [muclp] in a pCSP solution of
     [pcsp_of_nu_muclp muclp], over the predicate's own parameters (the
     unknown's are renamed by position).  A predicate the solution does not
     hold, or holds at another arity, is left out. *)
  let muclp_solution_of (muclp : MuCLP.Problem.t) sub =
    Map.Poly.of_alist_exn
    @@ List.filter_map muclp.preds ~f:(fun (pred : MuCLP.Pred.t) ->
        let key = Ast.Ident.pvar_to_tvar (Ast.Ident.uninterp_pvar pred.name) in
        Option.bind (Map.Poly.find sub key) ~f:(fun data ->
            let args, term = Ast.Logic.ExtTerm.let_lam data in
            match List.zip args pred.args with
            | Unequal_lengths -> None
            | Ok pairs ->
                let phi =
                  Ast.Logic.ExtTerm.to_old_formula Map.Poly.empty
                    (Map.Poly.of_alist_exn args) term []
                in
                Some
                  ( pred.name,
                    Ast.LogicOld.Formula.rename
                      (Map.Poly.of_alist_exn
                      @@ List.map pairs ~f:(fun ((v, _), (x, _)) -> (v, x)))
                      phi )))

  (* The evidence of [Witness w], MuVal's grounds for [verdict], in the form
     a correctness or violation witness is built from.  Assumes [w] is about
     the problem MuVal received (its names and parameters), as MuVal's
     witness always is.  Guarantees:
     - for a valid verdict, [Holds] with every invariant [w] holds and, for
       each least-fixpoint predicate whose ranking's decrease Z3 checked on
       every return, that ranking's transition relation, which is over the
       parameters and their earlier-visit copies named as
       [LLVMWitness.Certificate.prev_name] names them;
     - for an invalid verdict with a replayed path, [Fails] with the path's
       steps in execution order (the refutation tree's preorder), each with
       every parameter's value and the bindings met from it to the next step
       (the query's before the first step), and with the step whose body is
       falsified at the end as [violated_in]; with a replayed lasso, [Cycles] with the
       steps before the cycle's first step as the stem and the rest as the
       cycle, the bindings as for [Fails]; with a checked recurrent set,
       [Cycles] whose stem ends at the loop head in a state of the set (that
       last step with no bindings), with the set as [recurrent]; with a
       cycle head only, [Cycles] whose stem is that loop head without values
       and whose cycle is empty;
     - [None] otherwise (an invalid verdict the dual or the ground decision
       gave without a path, an unknown, a timeout).
     Nothing is added that [w] does not hold, so a predicate left out only
     weakens the witness. *)
  let muval_witness_lines = MuVal.Witness.lines

  let certificate_of_muval_witness verdict (w : MuVal.Witness.t) =
    match (verdict : Common.Verdict.t) with
    | Valid ->
        let transitions =
          Map.Poly.of_alist_reduce ~f:(fun first _ -> first)
          @@ List.filter_map w.entries ~f:(function
            | MuVal.Witness.Ranking
                { rname; transition; rstatus = Direct_returns_checked; _ } ->
                Some (rname, transition)
            | _ -> None)
        in
        Some
          (LLVMWitness.Certificate.Holds
             { invariants = w.invariants; transitions })
    | Invalid -> (
        let pairs =
          List.map ~f:(fun (b : MuVal.Witness.binding) -> (b.var, b.value))
        in
        (* the steps of [v] with their bindings, each up to the next step *)
        let steps_of (v : MuVal.Witness.violation) =
          let binds = MuVal.Witness.binds_by_step v in
          List.map v.steps ~f:(fun (step : MuVal.Witness.step) ->
              LLVMWitness.Certificate.
                {
                  pred = step.pred;
                  args = pairs step.args;
                  binds = pairs binds.(step.index);
                  parent = step.parent;
                })
        in
        match w.violation with
        | Some ({ cycle_from = None; _ } as v) ->
            Some
              (LLVMWitness.Certificate.Fails
                 {
                   path = steps_of v;
                   violated_in =
                     Option.map (List.nth v.steps v.error.estep)
                       ~f:(fun (s : MuVal.Witness.step) -> s.pred);
                 })
        | Some ({ cycle_from = Some k; _ } as v) ->
            let stem, cycle =
              List.partition_tf (List.zip_exn v.steps (steps_of v))
                ~f:(fun ((s : MuVal.Witness.step), _) -> s.index < k)
            in
            Some
              (LLVMWitness.Certificate.Cycles
                 {
                   stem = List.map stem ~f:snd;
                   cycle = List.map cycle ~f:snd;
                   recurrent = None;
                 })
        | None ->
            List.find_map w.entries ~f:(function
              | MuVal.Witness.Recurrent { head; set; stem; entry; _ } ->
                  Some
                    (LLVMWitness.Certificate.Cycles
                       {
                         stem =
                           steps_of stem
                           @ [ { pred = head; args = pairs entry; binds = []; parent = None } ];
                         cycle = [];
                         recurrent = Some (head, set);
                       })
              | MuVal.Witness.Cycle_head { head; _ } ->
                  Some
                    (LLVMWitness.Certificate.Cycles
                       {
                         stem = [ { pred = head; args = []; binds = []; parent = None } ];
                         cycle = [];
                         recurrent = None;
                       })
              | _ -> None))
    | _ -> None

  (* The verdict of a muCLP problem stated by a program frontend, by the
     configured fixpoint solver, with the evidence of the side that decided
     it from a backend that returns it (as [after_verdict] receives it) and
     MuVal's own certificate lines (empty for every other backend, and for
     MuVal unless its configuration asks for its certificate); [None] under
     the printer, which prints the problem instead. *)
  let muclp_verdict ?template_tiers muclp =
    match Config.config with
    | MuVal cfg ->
        let module MuVal = MuVal.Solver.Make (struct
          let config = cfg
        end) in
        MuVal.solve_witnessed ~print_sol:false ?template_tiers muclp
        >>= fun (solution, _, _, witness) ->
        Ok
          (Some
             ( solution,
               Option.bind witness ~f:(certificate_of_muval_witness solution),
               Option.value_map witness ~default:[] ~f:muval_witness_lines ))
    | MuCyc cfg ->
        let module MuCyc = MuCyc.Solver.Make (struct
          let config = cfg
        end) in
        MuCyc.solve ~print_sol:false muclp >>= fun solution -> Ok (Some (solution, None, []))
    | MuStrat cfg ->
        let module MuStrat = MuStrat.Solver.Make (struct
          let config = cfg
        end) in
        MuStrat.solve ~print_sol:false muclp >>= fun (solution, _, _) -> Ok (Some (solution, None, []))
    | PCSat cfg -> (
        let module PCSat = PCSat.Solver.Make (struct
          let config = cfg
        end) in
        pcsp_of_nu_muclp muclp >>= fun pcsp ->
        PCSat.solve ~print_sol:false pcsp >>= fun (solution, _) ->
        match solution with
        | PCSP.Problem.Sat sub ->
            Ok
              (Some
                 ( Common.Verdict.Valid,
                   Some
                     (LLVMWitness.Certificate.of_invariants
                        (muclp_solution_of muclp sub)),
                   [] ))
        | Unsat (Some (PCSP.Problem.Proof r)) -> (
            let preds =
              List.map muclp.preds ~f:(fun (pred : MuCLP.Pred.t) ->
                  (pred.name, List.map pred.args ~f:fst))
            in
            match LLVMWitness.Certificate.path_of_refutation ~preds r with
            | [] -> Ok (Some (Common.Verdict.Invalid, None, []))
            | path ->
                Ok
                  (Some
                     ( Common.Verdict.Invalid,
                       Some (LLVMWitness.Certificate.Fails { path; violated_in = None }),
                       [] )))
        | Unsat _ -> Ok (Some (Common.Verdict.Invalid, None, []))
        | Timeout -> Ok (Some (Common.Verdict.Timeout, None, []))
        | Unknown | OutSpace _ -> Ok (Some (Common.Verdict.Unknown, None, [])))
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_muclp muclp;
        Ok None
    | _ -> Or_error.unimplemented "Solver.solve_muclp_lts"

  let solve_muclp_lts ?after_verdict ?inexact ?template_tiers muclp =
    muclp_verdict ?template_tiers muclp >>= function
    | Some (verdict, evidence, lines) ->
        (* a NO of a problem that over-approximates the program is no
           answer: MAYBE, with no evidence passed on *)
        let verdict, evidence, lines =
          match (verdict, inexact) with
          | Common.Verdict.Invalid, Some reason ->
              prerr_endline
                ("unknown: a refutation of an over-approximation (" ^ reason
               ^ ")");
              (Common.Verdict.Unknown, None, [])
          | _ -> (verdict, evidence, lines)
        in
        print_endline @@ Common.Verdict.lts_str_of verdict;
        (* With a caller's [after_verdict] the caller writes what follows the
           verdict, so MuVal's own lines go to standard error; without one
           they follow the verdict on standard output. *)
        (match after_verdict with
        | Some after_verdict ->
            List.iter lines ~f:prerr_endline;
            after_verdict verdict evidence
        | None -> List.iter lines ~f:print_endline);
        Ok ()
    | None -> Ok ()

  (* Several named problems of one input, answered in order, one line each
     ([name: YES|NO|MAYBE]) as soon as it is decided, so that a run stopped
     from outside keeps the answers it reached; then the answers made from
     them ([derived]: valid when all its parts are, invalid when one is).
     With [approximate] an invalid answer may come from a run the program
     does not have (an interleaving, or an over-approximated value), so it
     is answered MAYBE, with the reason on standard error.  The printer prints
     each problem after a comment line naming it. *)
  let solve_muclp_obligations ~approximate ~derived problems =
    let report name verdict =
      print_endline (name ^ ": " ^ Common.Verdict.lts_str_of verdict);
      Out_channel.flush stdout
    in
    let rec go answers = function
      | [] -> Ok (List.rev answers)
      | (name, muclp) :: rest -> (
          (match Config.config with Printer _ -> print_endline ("; " ^ name) | _ -> ());
          muclp_verdict muclp >>= function
          | None -> go answers rest
          | Some (verdict, _, lines) ->
              (* MuVal's certificate lines would interleave with the answer
                 lines; the answers are what this output is read for *)
              List.iter lines ~f:prerr_endline;
              let verdict =
                match (verdict, approximate) with
                | Common.Verdict.Invalid, Some reason ->
                    prerr_endline (name ^ ": invalid answered MAYBE: " ^ reason);
                    Common.Verdict.Unknown
                | v, _ -> v
              in
              report name verdict;
              go ((name, verdict) :: answers) rest)
    in
    go [] problems >>= fun answers ->
    List.iter derived ~f:(fun (name, parts) ->
        match Option.all (List.map parts ~f:(List.Assoc.find answers ~equal:String.equal)) with
        | None -> ()
        | Some verdicts ->
            report name
              (if List.for_all verdicts ~f:(function Common.Verdict.Valid -> true | _ -> false) then Common.Verdict.Valid
               else if List.exists verdicts ~f:(function Common.Verdict.Invalid -> true | _ -> false) then
                 Common.Verdict.Invalid
               else Common.Verdict.Unknown));
    Ok ()

  let solve_muclp_interactive muclp =
    match Config.config with
    | MuVal cfg ->
        let module MuVal = MuVal.Solver.Make (struct
          let config = cfg
        end) in
        MuVal.solve_interactive muclp >>= fun _ -> Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_muclp_interactive"

  let solve_qfl ?header qfl =
    match Config.config with
    | MuVal cfg ->
        let module MuVal = MuVal.Solver.Make (struct
          let config = cfg
        end) in
        MuVal.solve_qfl ~print_sol:true qfl >>= fun _ -> Ok ()
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_qfl ?header qfl
    | MuCyc cfg ->
        let module MuCyc = MuCyc.Solver.Make (struct
          let config = cfg
        end) in
        MuCyc.solve_qfl ~print_sol:true qfl >>= fun _ -> Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_qfl"

  (* Hands the backend's options of the transition-system conversion to [LTS]
     before a conversion; MuVal's and MuStrat's configurations carry them, and
     the other backends get [LTS]'s own defaults (choices copied). *)
  let set_lts_conversion_options () =
    match Config.config with
    | MuVal cfg ->
        LTS.Problem.set_wp_share_choice_policy cfg.wp_share_choice
          cfg.wp_share_choice_min_size
    | MuStrat cfg ->
        LTS.Problem.set_wp_share_choice_policy cfg.wp_share_choice
          cfg.wp_share_choice_min_size
    | MuCyc cfg ->
        LTS.Problem.set_wp_share_choice_policy cfg.wp_share_choice
          cfg.wp_share_choice_min_size
    | _ ->
        LTS.Problem.set_wp_share_choice_policy false 256

  (* How [-p ltsmucal] reduces a linear-time property to an automaton
     product: MuVal's and MuStrat's configurations carry it (MuVal's default
     is the existential route, MuStrat's the universal one), and the other
     backends take the existential route. *)
  let automaton_route () =
    match Config.config with
    | MuVal cfg -> cfg.automaton.route
    | MuStrat cfg -> cfg.automaton.route
    | _ -> LTS.Problem.default_automaton.route

  (* Whether [-p ltsmucal]'s automaton reductions apply their exact
     rewrites of the product
     ([LTS.Problem.automaton]'s field): MuVal's and MuStrat's configurations
     carry it, and the other backends leave it off. *)
  let frozen_location_invariants () =
    match Config.config with
    | MuVal cfg -> cfg.automaton.frozen_location_invariants
    | MuStrat cfg -> cfg.automaton.frozen_location_invariants
    | _ -> LTS.Problem.default_automaton.frozen_location_invariants

  (* How the T2 reader reads [/] in a file with a [BUCHI] line: MuVal's and
     MuStrat's configurations carry it, and the other backends read it
     exactly, the default of both. *)
  let lts_division () =
    match Config.config with
    | MuVal cfg -> cfg.t2_division
    | MuStrat cfg -> cfg.t2_division
    (* the QFL translation reads [/] itself, as exact division by a constant
       over the reals; the integer rewriting of [Exact] would put a
       nondeterministic value in its place *)
    | Printer { lts_format = QFL _; _ } -> LTS.Problem.Truncate
    | _ -> LTS.Problem.Exact

  (* How the input is read before it is solved: the configuration's
     [frontend] member, for every backend that takes an input some frontend
     reads (a T2 file, a C program for the C frontend, a pGCL program, a
     relational specification, a BTOR2 model, LLVM IR); every other backend
     reads the defaults.  A portfolio has been replaced by the stage this copy
     runs before this is asked. *)
  let frontend () =
    match Config.config with
    | MuVal cfg -> cfg.frontend
    | MuCyc cfg -> cfg.frontend
    | MuStrat cfg -> cfg.frontend
    | PCSat cfg -> cfg.frontend
    | SPACER cfg -> cfg.frontend
    | Printer cfg -> cfg.frontend
    | _ -> Common.FrontendConfig.default

  (* How the T2 reader reads a file's integers ([Ast.IntegerReading]): the
     configuration's [t2_integers], which every configuration of a backend
     that takes a transition system carries (MuVal, MuStrat, MuCyc and the
     printer), every other backend reading [Mathematical]; a
     portfolio reads what its stages state, which must be one reading since
     the file is read once, before any stage runs.  Guarantees: [Ok
     Mathematical] for every configuration that does not state
     [Bit_vector], which is the reading of every plain [-p] name before the
     field existed. *)
  let lts_integers () =
    let rec stated = function
      | SolverConfig.MuVal cfg -> [ cfg.MuVal.Config.t2_integers ]
      | MuStrat cfg -> [ cfg.MuStrat.Config.t2_integers ]
      | MuCyc cfg -> [ cfg.MuCyc.Config.t2_integers ]
      | Printer cfg -> [ cfg.Printer.Config.t2_integers ]
      | Portfolio { stages } ->
          List.concat_map stages ~f:(fun stage ->
              match stage.SolverConfig.solver with
              | Common.Util.ExtFile.Instance cfg -> stated cfg
              | Common.Util.ExtFile.Filename _ -> [])
      | _ -> [ Ast.IntegerReading.default ]
    in
    match
      List.dedup_and_sort ~compare:Stdlib.compare (stated Config.config)
    with
    | [] -> Ok Ast.IntegerReading.default
    | [ reading ] ->
        Result.map_error (Ast.IntegerReading.validate reading)
          ~f:(fun msg -> Error.of_string ("t2_integers: " ^ msg))
    | _ ->
        Or_error.error_string
          "the stages of this portfolio read a T2 file's integers \
           differently (t2_integers); the file is read once for every \
           stage, so they must agree"

  (* The reading of a temporal property: MuVal's and MuStrat's configurations
     carry it, as they carry [t2_division]; every other backend reads the
     default. *)
  let temporal_semantics () =
    match Config.config with
    | MuVal cfg -> cfg.temporal_semantics
    | MuStrat cfg -> cfg.temporal_semantics
    | _ -> LTS.TemporalSemantics.default

  (* Which cut set the termination encoding of a transition system uses:
     MuVal's and MuStrat's configurations carry it, and the other backends
     take the graph order, the default of both. *)
  let lts_cut_point_choice () =
    match Config.config with
    | MuVal cfg -> cfg.lts_cut_point_choice
    | MuStrat cfg -> cfg.lts_cut_point_choice
    | _ -> LTS.Problem.Graph_order

  (* Whether the termination encoding of a transition system first moves its
     constant-valued variables into the control ([LTS.Problem.analyze]'s
     [finite_control]): MuVal's configuration carries it, for the
     termination and non-termination questions only. *)
  let lts_finite_control mode =
    match (Config.config, mode) with
    | MuVal cfg, (LTS.Problem.Term | LTS.Problem.NonTerm) ->
        cfg.lts_finite_control
    | _ -> false

  (* Whether [LTS.Problem.analyze]'s finite-control split collects its
     assignments and guard variables over each shared command once
     ([finite_control_dag_walk]): MuVal's configuration carries it, and the
     other backends walk the commands as trees. *)
  let lts_finite_control_dag_walk () =
    match Config.config with
    | MuVal cfg -> cfg.lts_finite_control_dag_walk
    | _ -> false

  (* [compact_after_conversion ()]: one compaction of the major heap between
     reading and converting a transition system and solving the converted
     problem.  Reading a large integer transition system and converting it
     leave a major heap far above what stays live: on a 55 MB input the heap
     was 2.2 GB and the resident size 3.0 GB at the end of the conversion,
     against about 320 MB live and a converted problem of a few MB, and the
     collector does not give that space back by itself.  The fixpoint backends
     fork copies of the process (a continued check, a raced question), and a
     copy's collector writes every page of the heap it inherits, so each
     copy came to cost the whole inflated heap again.  Compacting here
     returned the resident size to about 470 MB.  It changes no value, only
     where the live blocks sit; its cost is a pass over the live heap, once
     per run.

     It runs only when the major heap is at least
     [compact_after_conversion_min_bytes].  A [Gc.compact] costs a full major
     cycle over the program's own live data however small the input is: about
     8 ms on every small input (7-21 ms on inputs under 64 KB), a fixed share
     of a run that takes 0.2 s.  On such inputs the heap is a few tens of MB,
     so what a copy could inherit beyond its live data is bounded by the
     threshold, far below the gigabytes the compaction is there to return.
     Skipping it changes no value either.  [print] reports the heap size and
     the choice. *)
  let compact_after_conversion_min_bytes = 256 * 1024 * 1024

  let compact_after_conversion ~print () =
    let heap = Common.ForkGuard.major_heap_bytes () in
    let compact = heap >= compact_after_conversion_min_bytes in
    print
    @@ lazy
         (sprintf "major heap %d MB after the conversion: %s" (heap / 1_048_576)
            (if compact then "compacting" else "below the threshold, kept"));
    if compact then
      Common.PhaseTime.with_phase "compact-after-conversion" Gc.compact

  (* [lts_scc_precheck_yes ~print (lts, mode)]: whether MuVal's
     [lts_scc_precheck] proves [lts] terminating by its strongly connected
     components alone.  Asked only for [Term] with MuVal, the option on, and
     no error or Buechi location; [false] otherwise.  The restriction of
     [lts] to its components ([LTS.Problem.scc_restriction]) is converted and
     solved as [solve_lts] would solve a whole system, in a forked copy (the
     solver may spawn domains and fork copies of its own, which this process
     must not have done before its own solve) limited to
     [lts_scc_precheck_limit] seconds; the copy prints a marker line only when
     the answer is [YES].  The restriction enters each component as
     [lts_scc_precheck_entry] says.  Sound for [true] by the argument stated at
     [scc_restriction], for either entry; [false] decides nothing, and the caller then solves
     the whole system as it would have.  With [lts_scc_precheck_lasso] off
     the copy's solve runs no lasso search: a lasso answers only [NO], which
     is never accepted here, so the result is [true] on no input it would not
     have been without the search, given the same primal and dual answers;
     the cost is that a restriction with a lasso runs to the limit (or to
     the primal's and dual's own answer) instead of stopping at the lasso.
     Assumes no domain has been spawned
     yet (the conversion of the whole system has not run). *)
  let lts_scc_precheck_marker = "scc-precheck: the components terminate"

  let lts_scc_precheck_yes ~print (((_, _, e, _, _, b) as lts), mode) =
    match (Config.config, mode) with
    | MuVal cfg, LTS.Problem.Term
      when cfg.lts_scc_precheck && Option.is_none e && Option.is_none b -> (
        Common.PhaseTime.with_phase "lts-scc-precheck" @@ fun () ->
        match
          LTS.Problem.scc_restriction ~entry:cfg.lts_scc_precheck_entry lts
        with
        | None ->
            print
            @@ lazy "scc pre-check: no cycle is entered, the system terminates";
            true
        | Some sub ->
            let solve () =
              (* The solve's lasso search ([lasso_race]) can answer only
                 [NO], which this pre-check never accepts; with
                 [lts_scc_precheck_lasso] off it is not run here (the whole
                 system's solve below keeps it). *)
              let cfg =
                if cfg.lts_scc_precheck_lasso then cfg
                else { cfg with lasso_race = MuVal.Config.No_lasso_race }
              in
              let module MuVal = MuVal.Solver.Make (struct
                let config = cfg
              end) in
              let lvs, cps, sub =
                LTS.Problem.analyze ~print
                  ~cut_point_choice:(lts_cut_point_choice ())
                  ~finite_control:cfg.lts_finite_control
                  ~finite_control_dag_walk:cfg.lts_finite_control_dag_walk sub
              in
              let muclp =
                MuCLP.Util.of_lts ~print ~live_vars:(Some lvs)
                  ~cut_points:(Some cps) (sub, LTS.Problem.Term)
              in
              match MuVal.solve_certified ~print_sol:false muclp with
              | Ok (solution, _, _, _)
                when String.equal (Common.Verdict.lts_str_of solution) "YES"
                ->
                  lts_scc_precheck_marker
              | Ok (solution, _, _, _) ->
                  "scc-precheck: " ^ Common.Verdict.lts_str_of solution
              | Error err -> "scc-precheck: " ^ Error.to_string_hum err
            in
            let out =
              Common.SequentialPortfolio.run_in_copy
                ~limit:(Some cfg.lts_scc_precheck_limit) solve
            in
            let answered =
              match out with
              | Some out ->
                  List.exists (String.split_lines out)
                    ~f:(String.equal lts_scc_precheck_marker)
              | None -> false
            in
            print
            @@ lazy
                 (sprintf "scc pre-check: %s"
                    (if answered then "the components terminate"
                     else
                       sprintf "undecided (%s), solving the whole system"
                         (match out with
                         | Some o -> String.prefix (String.strip o) 200
                         | None -> "stopped by a signal")));
            answered)
    | _ -> false

  (* [lts_explicit_answer ~print (lts, mode)]: [Some "YES"] or [Some "NO"]
     when MuVal's [lts_explicit_states] is positive, [mode] is [Term], no
     certificate is asked for, and [LTS.ExplicitSearch.decide] decides [lts]
     within that many configurations; [None] otherwise, and the caller then
     solves [lts] as it would have.  The answer is exact on the shape the
     search accepts (its header), so it is the system's verdict.  With
     [lts_explicit_fold_values] positive, a system outside the shape is
     first rewritten by [LTS.ExplicitSearch.fold_constant_values], which
     keeps the runs from the start, so the verdict is still the system's.
     With [lts_explicit_wide], a system [decide] leaves undecided is given,
     as it came, to [LTS.ExplicitSearch.decide_wide], whose decided answer is
     exact too. *)
  let lts_explicit_answer ~print (lts, mode) =
    match (Config.config, mode) with
    | MuVal cfg, LTS.Problem.Term
      when cfg.lts_explicit_states > 0
           && (match cfg.print_certificates with
              | MuVal.Config.No_certificates -> true
              | _ -> false)
      -> (
        Common.PhaseTime.with_phase "lts-explicit" @@ fun () ->
        let original = lts in
        let lts =
          if cfg.lts_explicit_fold_values <= 0 then lts
          else
            match
              LTS.ExplicitSearch.fold_constant_values
                ~max_values:cfg.lts_explicit_fold_values lts
            with
            | Some (lts', n) ->
                (* one stderr line per input it acts on: what a census counts *)
                prerr_endline
                  (sprintf "explicit-search-fold: %d commands or transitions rewritten" n);
                lts'
            | None -> lts
        in
        match LTS.ExplicitSearch.decide ~max_states:cfg.lts_explicit_states lts with
        | Some (v, n) ->
            (* one stderr line per decided input: what a census counts *)
            prerr_endline
              (sprintf "explicit-search: %s after %d configurations"
                 (match v with
                 | LTS.ExplicitSearch.Terminates -> "every run is finite"
                 | Infinite_run -> "a reachable cycle")
                 n);
            Some
              (match v with
              | LTS.ExplicitSearch.Terminates -> "YES"
              | Infinite_run -> "NO")
        | None -> (
            print @@ lazy "explicit search: not in its shape, or past its bound";
            if not cfg.lts_explicit_wide then None
            else
              (* the wide search reads the system as given: it needs no fold *)
              match
                LTS.ExplicitSearch.decide_wide ~offsets:cfg.lts_explicit_wide_offsets
                  ~stats:prerr_endline ~max_states:cfg.lts_explicit_states
                  ~max_values:(Int.max 1 cfg.lts_explicit_fold_values) original
              with
              | LTS.ExplicitSearch.Wide_decided (v, n) ->
                  let answer =
                    match v with LTS.ExplicitSearch.Terminates -> "YES" | Infinite_run -> "NO"
                  in
                  prerr_endline
                    (sprintf "explicit-search-wide: decided %s after %d configurations" answer n);
                  Some answer
              | Wide_declined r ->
                  prerr_endline ("explicit-search-wide: declined " ^ r);
                  None
              | Wide_stopped r ->
                  prerr_endline ("explicit-search-wide: declined at run time: " ^ r);
                  None
              | Wide_bound n ->
                  prerr_endline (sprintf "explicit-search-wide: bound reached after %d configurations" n);
                  None))
    | _ -> None

  (* [muclp_of_lts ~print (lts, mode)]: the system simplified by
     [LTS.Problem.analyze] (contraction keeping the start and the Buechi
     locations, live variables, a cut set) with the backend's options, then
     reduced by [MuCLP.Util.of_lts]; the one conversion of a transition
     system for the fixpoint backends, which [-p ltsmucal]'s automaton
     products also take. *)
  let analyzed_lts ~print (lts, mode) =
    set_lts_conversion_options ();
    Common.DagCensus.report "lts-to-muclp: input" lts;
    let lvs, cps, lts =
      LTS.Problem.analyze ~print
        ~cut_point_choice:(lts_cut_point_choice ())
        ~finite_control:(lts_finite_control mode)
        ~finite_control_dag_walk:(lts_finite_control_dag_walk ())
        lts
    in
    Common.DagCensus.report "lts-to-muclp: analyzed" lts;
    print @@ lazy "************* converting LTS to muCLP ***************";
    (lvs, cps, lts)

  let muclp_of_lts ~print (lts, mode) =
    let lvs, cps, lts = analyzed_lts ~print (lts, mode) in
    MuCLP.Util.of_lts ~print ~live_vars:(Some lvs) ~cut_points:(Some cps)
      (lts, mode)

  (* [muclp_of_parity_lts ~print ~priority ~top lts]: requires [lts]'s
     Buechi field to name exactly the locations of [priority], which
     [LTS.Problem.analyze] then keeps as vertices, as the parity encoding
     needs of its significant locations *)
  let muclp_of_parity_lts ~print ~priority ~top lts =
    let _, _, _, _, _, b = lts in
    if
      not
        (Set.equal
           (Set.Poly.of_list (Option.value b ~default:[]))
           (Map.Poly.key_set priority))
    then failwith "muclp_of_parity_lts: the Buechi field must name the prioritised locations";
    let lvs, cps, lts = analyzed_lts ~print (lts, LTS.Problem.Buchi) in
    MuCLP.Util.parity_of_lts ~print ~live_vars:(Some lvs)
      ~cut_points:(Some cps) ~significant:(Map.Poly.key_set priority)
      ~priority:(fun l -> Option.value (Map.Poly.find priority l) ~default:top)
      lts

  (* [lts_range_guards_relaxed (lts, mode)]: [Some (relaxed, r)] when MuVal's
     [lts_range_guards_relaxed_raced] is on, [mode] is [Term], no certificate
     is asked for, and [lts] carries machine-range assumptions, [relaxed]
     being [lts] without them and [r] what was taken out
     ([LTS.Problem.relax_range_guards], with the ranges of typed values too
     when [lts_range_relaxed_values] is on); [None] otherwise.  A certificate
     is excluded because a relaxed copy's would certify the relaxed system,
     not [lts]. *)
  let lts_range_guards_relaxed (lts, mode) =
    match (Config.config, mode) with
    | MuVal cfg, LTS.Problem.Term
      when cfg.lts_range_guards_relaxed_raced
           && (match cfg.print_certificates with
              | MuVal.Config.No_certificates -> true
              | _ -> false) ->
        LTS.Problem.relax_range_guards ~values:cfg.lts_range_relaxed_values lts
    | _ -> None

  (* [race_range_guards_relaxed ~print cfg ~guarded ~relaxed mode]: the
     answer to [guarded]'s termination question, raced against [relaxed]'s.
     Requires [relaxed] to have every run of [guarded] (what
     [LTS.Problem.relax_range_guards] guarantees) and [mode] to be [Term].
     Each system is solved in a forked copy, as [solve_lts] solves a system
     after its explicit search (the components' pre-check, the conversion,
     MuVal); the first decisive value wins and the other copy is killed: the
     guarded copy's [YES] or [NO], the relaxed copy's [YES], or its [NO]
     with a witness checked on [guarded] (below).  Sound: an
     infinite run of [guarded] is one of [relaxed], so [relaxed] terminating
     means [guarded] terminates; a relaxed [NO] may rest on a run the guards
     forbid and is never decisive by itself.  With neither decisive, the guarded copy's
     own answer (an [unknown], a [timeout]) or its error stands, as without
     the race; its refusal is raised again as a refusal.  A guarded copy
     that sends nothing (it died -- a memory cap kills the largest process
     -- or was stopped) is not an error of the run: the relaxed copy's [YES]
     still decides, and otherwise the answer is [MAYBE], the unknown a run
     with no answer stands for (without the race the same system would have
     died with the whole process and printed nothing); a relaxed [NO] beside
     a dead guarded copy is still not decisive unless its witness is.  The relaxed copy's
     standard output goes nowhere, so nothing it prints can be taken for the
     answer.

     A relaxed [NO] is decisive only through its witness, checked on
     [guarded] ([MuVal.Nontermination.recheck]): the relaxed copy is solved
     with its certificate kept (unchecked: the check that matters is the one
     below), and on [NO] it converts [guarded] as the guarded copy does and
     hands that witness over.  Accepted only when it is a lasso replayed on
     [guarded]'s muCLP by ground evaluation, or a recurrent set whose
     closure under [guarded]'s own one-round preimage is a VALID formula,
     with a stem into it replayed on [guarded]'s muCLP; then [guarded] has an
     infinite run and its answer is [NO].  A cycle head, a witness whose
     cut point has other parameters in [guarded]'s conversion, or one that
     fails the replay or the validity check, is refused, and the relaxed
     [NO] stays non-decisive as before.  One stderr line says which.
     Assumes, as [lts_scc_precheck_yes] does, that no solver domain exists
     yet. *)
  let race_range_guards_relaxed ~print cfg ~guarded ~relaxed mode =
    let caught f =
      match f () with
      | Ok answer -> `Answer answer
      | Error err -> `Error (Error.to_string_hum err)
      | exception Common.Refusal.Refused why -> `Refused why
      | exception exn when not (Common.Timer.is_async exn) ->
          `Raised (Exn.to_string exn)
    in
    let solve lts =
      caught (fun () ->
          if lts_scc_precheck_yes ~print (lts, mode) then Ok "YES"
          else
            let muclp = muclp_of_lts ~print (lts, mode) in
            compact_after_conversion ~print ();
            let module MuVal = MuVal.Solver.Make (struct
              let config = cfg
            end) in
            MuVal.solve_certified ~print_sol:false muclp
            >>| fun (solution, _, _, _) -> Common.Verdict.lts_str_of solution)
    in
    (* the relaxed system's answer, and on [NO] whether its witness is one
       of [guarded]: [`Checked_no] or [`Answer "NO"] (refused) *)
    let solve_relaxed () =
      let witness = ref None in
      let r =
        caught (fun () ->
            if lts_scc_precheck_yes ~print (relaxed, mode) then Ok "YES"
            else
              let muclp = muclp_of_lts ~print (relaxed, mode) in
              compact_after_conversion ~print ();
              let module MuVal = MuVal.Solver.Make (struct
                let config =
                  {
                    cfg with
                    MuVal.Config.print_certificates =
                      MuVal.Config.Unchecked_certificates;
                  }
              end) in
              MuVal.solve_witnessed ~print_sol:false muclp
              >>| fun (solution, _, _, w) ->
              witness := w;
              Common.Verdict.lts_str_of solution)
      in
      match r with
      | `Answer "NO" -> (
          let verdict =
            match !witness with
            | None -> Error "the relaxed copy kept no witness"
            | Some w -> (
                try
                  let received = muclp_of_lts ~print (guarded, mode) in
                  Common.PhaseTime.with_phase "lts-range-guards-no-recheck"
                    (fun () ->
                      MuVal.Nontermination.recheck ~id:None ~print ~received w)
                with exn when not (Common.Timer.is_async exn) ->
                  Error ("raised " ^ Exn.to_string exn))
          in
          match verdict with
          | Ok src ->
              prerr_endline
                (sprintf
                   "range guards: the relaxed system's NO is one of the \
                    guarded system (its %s, checked on the guarded system)"
                   src);
              `Checked_no
          | Error why ->
              prerr_endline
                (sprintf
                   "range guards: the relaxed system's NO not accepted for \
                    the guarded system: %s"
                   why);
              r)
      | r -> r
    in
    let guarded_copy () = `Guarded (solve guarded) in
    let relaxed_copy () =
      (try
         let null = Core_unix.openfile ~mode:[ O_WRONLY ] "/dev/null" in
         Core_unix.dup2 ~src:null ~dst:Core_unix.stdout ();
         Core_unix.close null
       with exn when not (Common.Timer.is_async exn) -> ());
      let r = solve_relaxed () in
      PCSatCommon.ForkedQuery.race_log
        (sprintf "range-guards relaxed copy: %s"
           (match r with
           | `Answer a -> a
           | `Checked_no -> "NO (checked on the guarded system)"
           | _ -> "no answer"));
      `Relaxed r
    in
    let decisive = function
      | `Guarded (`Answer a) -> String.(a = "YES" || a = "NO")
      | `Relaxed (`Answer a) -> String.(a = "YES")
      | `Relaxed `Checked_no -> true
      | `Guarded _ | `Relaxed _ -> false
    in
    let of_guarded = function
      | `Answer a -> Ok a
      | `Error e -> Or_error.error_string e
      | `Refused why -> raise (Common.Refusal.Refused why)
      | `Raised e -> failwith e
    in
    match
      Common.PhaseTime.with_phase "lts-range-guards-race" (fun () ->
          PCSatCommon.ForkedQuery.race_all ~tree:true ~ms:(86_400 * 1000)
            ~decisive [ guarded_copy; relaxed_copy ])
    with
    | `First (_, `Relaxed `Checked_no) -> Ok "NO"
    | `First (_, `Relaxed _) ->
        prerr_endline "range guards: the relaxed system terminates";
        Ok "YES"
    | `First (_, `Guarded g) -> of_guarded g
    | `None_decisive got -> (
        match got.(0) with
        | Some (`Guarded g) -> of_guarded g
        | Some (`Relaxed _) | None ->
            prerr_endline
              "range guards: the guarded system's copy sent no answer (it \
               died or was stopped); answering unknown";
            Common.PhaseTime.event "lts-range-guards-guarded-lost";
            Ok (Common.Verdict.lts_str_of Common.Verdict.Unknown))

  (* [inexact]: why a NO of [lts] is not one of the program it was
     translated from, when the translation over-approximates it (a float
     read as an arbitrary value); such a NO is answered MAYBE *)
  let solve_lts ~print ?inexact (lts, mode) =
    let refuted answer =
      match inexact with
      | Some reason when String.equal answer "NO" ->
          prerr_endline ("unknown: a refutation of an over-approximation (" ^ reason ^ ")");
          true
      | _ -> false
    in
    let say answer = print_endline (if refuted answer then "MAYBE" else answer) in
    (* the Buechi modes read a final state as [temporal_semantics] says:
       [Stutter] gives a location without outgoing transitions a self-loop,
       [No_run] leaves it a dead end that ends no run *)
    let lts =
      match mode with
      | LTS.Problem.Buchi | LTS.Problem.ExBuchi -> (
          let sem = temporal_semantics () in
          LTS.TemporalSemantics.check
            ~mode:
              (match mode with
              | LTS.Problem.Buchi -> "ltsbuchi"
              | _ -> "ltsexbuchi")
            sem;
          match sem.terminating with
          | LTS.TemporalSemantics.Terminating.Stutter ->
              LTS.Problem.stutter_dead_ends lts
          | _ -> lts)
      | _ -> lts
    in
    let lts =
      match Config.config with
      | MuVal cfg when cfg.lts_scalarize_arrays ->
          let lts, report =
            Common.PhaseTime.with_phase "lts-scalarize-arrays" @@ fun () ->
            LTS.Problem.scalarize_arrays ~print lts
          in
          (* one stderr line per input it acts on: what a census counts *)
          if not (List.is_empty report) then
            prerr_endline
              (sprintf "lts-scalarize-arrays: %s"
                 (String.concat ~sep:", "
                    (List.map report ~f:(fun (m, n) ->
                         sprintf "%s (%d cells)" m n))));
          lts
      | _ -> lts
    in
    set_lts_conversion_options ();
    let explicit = lts_explicit_answer ~print (lts, mode) in
    match Config.config with
    | PCSat cfg ->
        let module PCSat = PCSat.Solver.Make (struct
          let config = cfg
        end) in
        PCSat.solve ~print_sol:false (PCSP.Problem.of_lts (lts, mode))
        >>= fun (sol, _) ->
        say @@ PCSP.Problem.lts_str_of_solution sol;
        Ok ()
    | MuVal _ when Option.is_some explicit ->
        say (Option.value_exn explicit);
        Ok ()
    | MuVal cfg when Option.is_some (lts_range_guards_relaxed (lts, mode)) ->
        let relaxed, r =
          Option.value_exn (lts_range_guards_relaxed (lts, mode))
        in
        (* one stderr line per input it acts on: what a census counts *)
        prerr_endline
          (sprintf
             "range guards: %d taken out in a raced copy (%d operation \
              guards, %d value ranges, %d typed draws)"
             (r.LTS.Problem.operation_guards + r.value_ranges + r.typed_draws)
             r.operation_guards r.value_ranges r.typed_draws);
        Common.PhaseTime.event "lts-range-guards-relaxed-raced";
        race_range_guards_relaxed ~print cfg ~guarded:lts ~relaxed mode
        >>= fun answer ->
        say answer;
        Ok ()
    | MuVal _ when lts_scc_precheck_yes ~print (lts, mode) ->
        say "YES";
        Ok ()
    | MuVal _ | MuCyc _ | MuStrat _ -> (
        let muclp = muclp_of_lts ~print (lts, mode) in
        compact_after_conversion ~print ();
        (* with COAR_SHARE_CENSUS set, the sharing of the muCLP the conversion
           made (an instrument: prints only) *)
        Common.DagCensus.report
          ~items:(List.length muclp.MuCLP.Problem.preds)
          "lts-to-muclp: output" muclp;
        match Config.config with
        | MuVal cfg ->
            let module MuVal = MuVal.Solver.Make (struct
              let config = cfg
            end) in
            MuVal.solve_certified ~print_sol:false muclp
            >>= fun (solution, _, _, cert_lines) ->
            let answer = Common.Verdict.lts_str_of solution in
            let refuted = refuted answer in
            print_endline (if refuted then "MAYBE" else answer);
            (* empty unless the config asks for the certificate, and none
               for a NO answered MAYBE *)
            if not refuted then List.iter cert_lines ~f:print_endline;
            Ok ()
        | MuCyc cfg ->
            let module MuCyc = MuCyc.Solver.Make (struct
              let config = cfg
            end) in
            MuCyc.solve ~print_sol:false muclp >>= fun solution ->
            say @@ Common.Verdict.lts_str_of solution;
            Ok ()
        | MuStrat cfg ->
            let module MuStrat = MuStrat.Solver.Make (struct
              let config = cfg
            end) in
            MuStrat.solve ~print_sol:false muclp >>= fun (solution, _, _) ->
            say @@ Common.Verdict.lts_str_of solution;
            Ok ()
        | _ -> assert false)
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_lts (lts, mode);
        Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_lts"

  let solve_lts_interactive ~print lts =
    set_lts_conversion_options ();
    match Config.config with
    | MuVal cfg ->
        let muclp =
          let lvs, cps, lts =
            LTS.Problem.analyze ~print
              ~cut_point_choice:(lts_cut_point_choice ()) lts
          in
          print @@ lazy "************* converting LTS to muCLP ***************";
          MuCLP.Util.of_lts ~print ~live_vars:(Some lvs) ~cut_points:(Some cps)
            (lts, LTS.Problem.Term)
        in
        let module MuVal = MuVal.Solver.Make (struct
          let config = cfg
        end) in
        MuVal.solve_interactive muclp >>= fun _ -> Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_lts_interactive"

  let solve_plts ~print (plts, mode) =
    set_lts_conversion_options ();
    let lts =
      Common.PhaseTime.with_phase "plts-to-lts" @@ fun () ->
      PLTS.Problem.lts_of ~print plts
    in
    let mode = PLTS.Problem.lts_mode_of mode in
    match Config.config with
    | PCSat cfg ->
        let module PCSat = PCSat.Solver.Make (struct
          let config = cfg
        end) in
        PCSat.solve ~print_sol:true (PCSP.Problem.of_lts (lts, mode))
        >>= fun _ -> Ok ()
    | MuVal _ | MuCyc _ | MuStrat _ -> (
        let muclp =
          Common.PhaseTime.with_phase "lts-to-muclp" @@ fun () ->
          Common.DagCensus.report "lts-to-muclp: input" lts;
          let lvs, cps, lts =
            LTS.Problem.analyze ~print
              ~cut_point_choice:(lts_cut_point_choice ()) lts
          in
          Common.DagCensus.report "lts-to-muclp: analyzed" lts;
          print @@ lazy "************* converting LTS to muCLP ***************";
          MuCLP.Util.of_lts ~print ~live_vars:(Some lvs) ~cut_points:(Some cps)
            (lts, mode)
        in
        compact_after_conversion ~print ();
        (* with COAR_SHARE_CENSUS set, the sharing of the muCLP the conversion
           made (an instrument: prints only) *)
        Common.DagCensus.report
          ~items:(List.length muclp.MuCLP.Problem.preds)
          "lts-to-muclp: output" muclp;
        (* with COAR_DUMP_MUCLP naming a file, the muCLP the conversion made
           is written there (and with COAR_DUMP_MUCLP_EXIT also set, the run
           stops): a check that a change to the conversion is exact *)
        (match Sys.getenv "COAR_DUMP_MUCLP" with
        | Some file ->
            Out_channel.write_all file ~data:(MuCLP.Problem.str_of muclp);
            if Option.is_some (Sys.getenv "COAR_DUMP_MUCLP_EXIT") then
              Common.ProcessExit.exit 0
        | None -> ());
        match Config.config with
        | MuVal cfg ->
            let module MuVal = MuVal.Solver.Make (struct
              let config = cfg
            end) in
            MuVal.solve_certified ~print_sol:false muclp
            >>= fun (solution, _, _, cert_lines) ->
            print_endline @@ Common.Verdict.lts_str_of solution;
            (* empty unless the config asks for the certificate *)
            List.iter cert_lines ~f:print_endline;
            Ok ()
        | MuCyc cfg ->
            let module MuCyc = MuCyc.Solver.Make (struct
              let config = cfg
            end) in
            MuCyc.solve ~print_sol:false muclp >>= fun solution ->
            print_endline @@ Common.Verdict.lts_str_of solution;
            Ok ()
        | MuStrat cfg ->
            let module MuStrat = MuStrat.Solver.Make (struct
              let config = cfg
            end) in
            MuStrat.solve ~print_sol:false muclp >>= fun (solution, _, _) ->
            print_endline @@ Common.Verdict.lts_str_of solution;
            Ok ()
        | _ -> assert false)
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_lts (lts, mode);
        Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_plts"

  let solve_hfl filename =
    match Config.config with
    | MuValHFL cfg ->
        let module S = MuValHFL.Solver.Make (struct
          let config = cfg
        end) in
        S.solve_from_file filename
    | MuVal cfg ->
        let module S = MuValHFL.Solver.Make (struct
          let config =
            {
              (Common.Util.config_default MuValHFL.Config.of_yojson "{}") with
              order1_backend = Some (Common.Util.ExtFile.Instance cfg);
            }
        end) in
        S.solve_order1_from_file filename
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_hfl filename
    | _ -> Or_error.unimplemented "Solver.solve_hfl"

  let solve_qhfl filename =
    match Config.config with
    | MuValQHFL cfg ->
        let module S = MuValQHFL.Solver.Make (struct
          let config = cfg
        end) in
        S.solve_from_file filename
    | Printer _ ->
        print_string (In_channel.read_all filename);
        Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_qhfl"

  let solve_ml filename =
    match Config.config with
    | RCaml cfg ->
        let module RCaml = RCaml.Solver.Make (struct
          let config = cfg
        end) in
        RCaml.solve_from_file ~print_sol:true filename >>= fun _ -> Ok ()
    | EffCaml cfg when CPS.Pipeline.has_check_ltl filename ->
        (* a linear-time property ([check_ltl]): the CPS framework's order-1
           route to one muCLP problem per attribute, each answered on its own
           line by the solver [ltl_solver] names *)
        CPS.Pipeline.buchi_of_ml_file ~verbose:cfg.verbose ~mbcsol:cfg.mbcsol
          filename
        >>= fun problems ->
        SolverConfig.load_config cfg.ltl_solver >>= fun nested ->
        Or_error.combine_errors_unit
        @@ List.map problems ~f:(fun (_ltl, muclp) ->
            match nested with
            | SolverConfig.MuVal mcfg ->
                let module MuVal = MuVal.Solver.Make (struct
                  let config = mcfg
                end) in
                MuVal.solve ~print_sol:true muclp >>= fun _ -> Ok ()
            | SolverConfig.Printer pcfg ->
                let module Printer = Printer.Solver.Make (struct
                  let config = pcfg
                end) in
                Printer.print_muclp muclp;
                Ok ()
            | _ ->
                Or_error.errorf
                  "EffCaml's ltl_solver %s is neither MuVal nor the printer"
                  cfg.ltl_solver)
    | EffCaml cfg ->
        let module EffCaml = EffCaml.Solver.Make (struct
          let config = cfg
        end) in
        EffCaml.solve_from_file ~print_sol:true filename >>= fun _ -> Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_ml"

  (* A BTOR2 safety question is answered in the Hardware Model Checking Competition's form:
     one line, [sat] when a bad state is reachable and [unsat] when none is, which is the
     reverse of the constraint problem's answer, and nothing at all when the backend
     settles neither.  The Printer backend prints the constraint problem instead.

     With [witness], a [sat] answer also gets a counterexample in the BTOR2 witness format,
     and nothing about it is computed without: the witness is found by a bounded unrolling of
     its own after the backend has answered.  On standard output the witness replaces the
     [sat] line, since its own first line is [sat], so the output is one well-formed witness;
     into a file it goes beside the [sat] line.  A witness that cannot be built (an array
     value to write, no trace within the depth bound, a query the solver does not settle)
     is reported on standard error; the answer is then still [sat], unless [strict], where it
     is withheld: a competition penalises a [sat] whose certificate is missing more than no
     answer. *)
  let solve_btor2 ~print ?witness ?(strict = false) ts =
    match BTOR2.Chc.pcsp_of ~print ts with
    | exception BTOR2.Chc.Unsupported reason ->
        prerr_endline ("unsupported input: " ^ reason);
        Common.ProcessExit.exit 1
    | pcsp -> (
        let reachable () =
          match witness with
          | None -> print_endline "sat"
          | Some target -> (
              let written =
                Result.bind (BTOR2.Witness.build ts) ~f:(fun lines ->
                    match (target : BTOR2.Witness.target) with
                    | Stdout ->
                        List.iter lines ~f:print_endline;
                        Ok ()
                    | File path -> (
                        match Out_channel.write_lines path lines with
                        | () ->
                            print_endline "sat";
                            Ok ()
                        | exception Sys_error reason -> Error reason))
              in
              match written with
              | Ok () -> ()
              | Error reason ->
                  prerr_endline ("BTOR2: no witness: " ^ reason);
                  if not strict then print_endline "sat")
        in
        let answer = function
          | PCSP.Problem.Sat _ -> print_endline "unsat"
          | PCSP.Problem.Unsat _ -> reachable ()
          | PCSP.Problem.Unknown | OutSpace _ | Timeout -> ()
        in
        match Config.config with
        | PCSat cfg ->
            let module PCSat = PCSat.Solver.Make (struct
              let config = cfg
            end) in
            PCSat.solve ~print_sol:false pcsp >>= fun (sol, _) -> Ok (answer sol)
        | SPACER cfg ->
            let module SPACER = SPACER.Solver.Make (struct
              let config = cfg
            end) in
            SPACER.solve ~print_sol:false pcsp >>= fun sol -> Ok (answer sol)
        | MuCyc cfg ->
            let module MuCyc = MuCyc.Solver.Make (struct
              let config = cfg
            end) in
            MuCyc.solve_pcsp ~print_sol:false pcsp >>= fun (sol, _) -> Ok (answer sol)
        | Printer cfg ->
            let module Printer = Printer.Solver.Make (struct
              let config = cfg
            end) in
            Printer.print_pcsp pcsp
        | _ -> Or_error.unimplemented "Solver.solve_btor2")

  let solve_xmltype defs =
    match Config.config with
    | Printer cfg ->
        let module Printer = Printer.Solver.Make (struct
          let config = cfg
        end) in
        Printer.print_xmltype defs;
        Ok ()
    | _ -> Or_error.unimplemented "Solver.solve_xmltype"
end

module Make (Config : Config.ConfigType) : SolverType = struct
  include Base (Config)
  open Or_error.Monad_infix

  (* Athena's route builds the problem to solve, and the nested solver
     configuration (MuVal by default) solves it exactly as [-p ltsterm]/[-p ltssafe] solve a T2
     file (the llvm2lts route) and [-p llvmterm]/[-p llvmsafe] a translation
     of LLVM IR (the direct route).  The intermediate files may be removed
     once the problem is read, so each callback reads its file and leaves the
     solving for later. *)
  let solve_c ~print ~data_model ~property filename =
    match Config.config with
    | Athena cfg ->
        Athena.Config.reading cfg >>= fun (_, so) ->
        if Athena.Config.wraps_mathematical cfg then
          prerr_endline
            "note: signed_overflow Wraps reads integers as Wrapping (the \
             Mathematical reading has no wrap-around)";
        (match (so, property) with
        | ( Some Athena.Config.Arbitrary_value,
            ( Athena.Pipeline.Termination | Unreach_call | Memory_safety
            | Memory_cleanup | Termination_memory_safe ) ) ->
            (* printed before solving, so it must hold whatever the answer *)
            prerr_endline
              "note: signed overflow is read as yielding an arbitrary value of \
               its type; a NO or a violation may rest on such a value"
        | _ -> ());
        Common.Util.ExtFile.unwrap cfg.solver
        >>= fun nested ->
        let nested = SolverConfig.of_fixpoint_solver nested in
        let module Nested = Base (struct
          let config = nested
        end) in
        (* whether [property] asks termination (else a safety question) *)
        let term_of_property =
          match property with
          | Athena.Pipeline.Termination | Termination_memory_safe -> true
          | Unreach_call | Memory_safety | No_overflow | Memory_cleanup
          | No_data_race ->
              false
        in
        (* [file] is a translation of the program into T2, written for T2's
           sequential reading of a block, so it is read that way whatever
           reading the user chose for the T2 files they name *)
        let lts_for ~term ~bv_mode ?inexact file =
          LTS.Parser.from_file ~blocks:LTS.Problem.Sequential
            ~integers:(Ast.IntegerReading.of_bit_vector bv_mode) file
          >>| fun lts ->
          Athena.Pipeline.Problem
            (fun () ->
              Nested.solve_lts ~print ?inexact
                (lts, if term then LTS.Problem.Term else LTS.Problem.Safe))
        in
        let lts = lts_for ~term:term_of_property in
        (* an input the frontend cannot read ends the run with MAYBE, as the
           competition script answers when CoAR fails on it *)
        let direct_for ~term ~bv_mode ~config ~overrides file =
          match
            LlvmEntry.translate ~witness:cfg.witness
              ~overrides:(Athena.Pipeline.llvmfront_overrides ~bv_mode overrides)
              ~property:(if term then LlvmEntry.Termination else LlvmEntry.Unreach_call)
              ~config:(Some config) file
          with
          | Ok (LlvmEntry.Problem (muclp, map, refutation, var_priority)) ->
              (* the variable priority is read only when MuVal's
                 configuration's [template_tiers] asks *)
              Ok
                (Athena.Pipeline.Problem
                   (fun () ->
                     Nested.solve_muclp_lts
                       ?after_verdict:
                         (match map with
                         | Some map ->
                             Some (LLVMWitness.Cinvariant.after_verdict map)
                         | None when cfg.witness ->
                             (* No map from the encoding's predicates to C
                                locations (a program that creates threads,
                                encoded other than as the product of its
                                threads): MuVal's certificate names predicates
                                the witness writer cannot place, so nothing
                                follows the verdict and the witness is written
                                without invariants (a TRUE) or with the target
                                alone (a FALSE). *)
                             Some (fun _ _ -> ())
                         | None -> None)
                       ?inexact:
                         (match refutation with
                         | LlvmEntry.Sound -> None
                         | Unsound reason -> Some reason)
                       ~template_tiers:var_priority muclp))
          | Ok (LlvmEntry.Problems _) ->
              (* several named problems come only from the per-thread
                 obligations, which this route does not ask for *)
              Ok (Athena.Pipeline.Unknown "the frontend answered with several problems")
          | Ok (LlvmEntry.Unknown reason) -> Ok (Athena.Pipeline.Unknown reason)
          | Error err -> Ok (Athena.Pipeline.Unknown (Error.to_string_hum err))
        in
        let direct = direct_for ~term:term_of_property in
        let unknown reason =
          prerr_endline ("unknown: " ^ reason);
          print_endline "MAYBE";
          Ok ()
        in
        (match property with
        | _
          when (match cfg.undefined_behaviour with
               | Athena.Config.Three_valued -> true
               | Path_stops | Is_violation -> false) -> (
            (* two runs of this executable, as for [Termination_memory_safe];
               each reads its answer off its run's standard output, so a
               solver that prints a problem instead of answering has none *)
            match nested with
            | Printer _ ->
                Or_error.error_string
                  "Athena: undefined_behaviour Three_valued reads the answers of \
                   two runs, and a Printer configuration prints a problem \
                   instead of answering; use Is_violation or Path_stops to \
                   print each"
            | _ ->
                let solver_config =
                  Filename_unix.temp_file "athena_solver" ".json"
                in
                (* the verdict is printed (and flushed) as soon as the two
                   runs decide it, before any run for a witness starts, so a
                   run stopped from outside keeps it *)
                let print_verdict = function
                  | Athena.Pipeline.Robust_yes -> print_endline "YES"
                  | Robust_no -> print_endline "NO"
                  | Ub_dependent ->
                      prerr_endline
                        "UB-DEPENDENT: the property holds when every undefined \
                         operation stops the execution (as under a trapping \
                         build) and fails under some compilation that exploits \
                         undefined behaviour";
                      print_endline "UB-DEPENDENT"
                  | Undecided -> print_endline "MAYBE"
                in
                Exn.protect
                  ~finally:(fun () ->
                    try Sys_unix.remove solver_config
                    with exn when not (Common.Timer.is_async exn) -> ())
                  ~f:(fun () ->
                    Yojson.Safe.to_file solver_config
                      (SolverConfig.to_yojson nested);
                    Athena.Pipeline.run_three_valued
                      ~on_verdict:(fun v ->
                        print_verdict v;
                        Out_channel.flush stdout)
                      ~on_witness:(List.iter ~f:print_endline)
                      cfg ~data_model ~property
                      ~direct_available:LlvmEntry.available ~solver_config
                      filename)
                >>| fun (_ : Athena.Pipeline.three_valued) -> ())
        | Termination_memory_safe when (match nested with Printer _ -> true | _ -> false) ->
            (* the side-by-side runs read each side's standard output as its
               answer, so a printed problem would be dropped: the two sides
               are prepared as those runs prepare them and printed in turn,
               each under a heading *)
            Athena.Pipeline.show_term_memsafe cfg ~data_model
              ~direct_available:LlvmEntry.available
              ~show:(fun ~term prepared ->
                print_endline
                  (if term then
                     "; termination side (a memory violation ends the execution)"
                   else "; memory-safety side");
                let problem =
                  match prepared with
                  | Athena.Pipeline.Declined reason ->
                      Ok (Athena.Pipeline.Unknown reason)
                  | Holds_unchecked -> Ok Athena.Pipeline.Holds
                  | Lts_file { file; bv_mode; inexact } ->
                      lts_for ~term ~bv_mode ?inexact file
                  | Ir_file { file; bv_mode; config; overrides } ->
                      direct_for ~term ~bv_mode ~config ~overrides file
                in
                problem >>= function
                | Athena.Pipeline.Problem print_it -> print_it ()
                | Unknown reason ->
                    print_endline ("; not translated: " ^ reason);
                    Ok ()
                | Holds ->
                    print_endline "; no check of the property was placed";
                    Ok ())
              filename
        | Termination_memory_safe ->
            (* each side is a run of this executable, given the nested solver
               configuration as a file: the instance written out, which a
               configuration reads back as the same instance *)
            let solver_config =
              Filename_unix.temp_file "athena_solver" ".json"
            in
            Exn.protect
              ~finally:(fun () ->
                try Sys_unix.remove solver_config
                with exn when not (Common.Timer.is_async exn) -> ())
              ~f:(fun () ->
                Yojson.Safe.to_file solver_config
                  (SolverConfig.to_yojson nested);
                Athena.Pipeline.run_term_memsafe cfg ~data_model
                  ~direct_available:LlvmEntry.available ~solver_config
                  filename)
            >>= (function
            | `Unknown reason -> unknown reason
            | `Unsafe ->
                print_endline "UNSAFE";
                Ok ()
            | `Answer answer ->
                print_endline answer;
                Ok ())
        | Termination | Unreach_call | Memory_safety | No_overflow
        | Memory_cleanup | No_data_race -> (
            Athena.Pipeline.run cfg ~data_model ~property
              ~direct_available:LlvmEntry.available ~direct ~lts filename
            >>= function
            | Athena.Pipeline.Problem solve -> solve ()
            | Unknown reason -> unknown reason
            | Holds ->
                (* no check of the property was placed *)
                print_endline "YES";
                Ok ()))
    | _ -> Or_error.unimplemented "Solver.solve_c"
end
