(* Configuration of RCaml: the predicate constraint solver for assertion
   problems ([solver]), the CHC optimisation solver for type-optimization
   problems ([chc_optimizer]), the refinement-type constraint generator's own settings
   ([cgen_config]), whether predicate variables are eliminated before solving
   ([enable_pvar_elim]), a per-problem timeout in seconds, and the fixpoint
   logic solver ([fixpoint_solver]) for an assertion problem that carries least
   or greatest fixpoint predicates (the temporal effects of recursive
   functions): with none, such a problem is printed and answered [unknown]; and
   whether a counterexample is printed after an [unsat] line
   ([report_counterexample]); [mucyc_solver] names a MuCyc configuration that
   replaces [solver] for assertion problems; [check_main_asserts] makes the
   [assert]s of [main] the property of a file that states none; whether an
   operation that escapes a top-level item is a failure or the program is
   refused ([toplevel_effects]); which operations are answer-type
   polymorphic ([atp_operations]); whether the problems with one shared
   instance per abstracted predicate of a predicate-polymorphic definition
   are tried first ([merge_instantiation_copies], within
   [merged_attempt_timeout]); whether ghost integer parameters are inserted
   before function-typed parameters ([ghost_params]) and how their
   instantiations are synthesised ([ghost_inst_selector]); and the
   effect-constraint solver's settings ([mbcsol]); and whether a false upper
   bound on an expectation is refuted by evaluating finite unfoldings
   ([expectation_unfolding_refutation]). *)

open Core
open Common.Util

type t = {
  solver : PCSPSolver.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/solver/pcsat.json"]
      (** the predicate constraint solver: by default PCSat at its own default
          (templates with quantified-array atoms and cells, adaptive restarts),
          so an RCaml run and a PCSat run on the same constraints use one
          solver; a configuration that names another file keeps it *)
  chc_optimizer : CHCOptSolver.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/solver/optpcsat_nc_pcsat_improver.json"]
      (** the CHC optimisation solver: by default OptPCSat with no side
          condition whose improving and checking solvers are both PCSat at its
          default, the same solver as [solver]'s default *)
  cgen_config : Ast.Rtype.config; [@default Common.Util.config_default Ast.Rtype.config_of_yojson "{}"]
  verbose : bool; [@default true]
  enable_pvar_elim : bool; [@default true]
  timeout : int option; [@default None]
  mucyc_solver : string option; [@default None]
      (** a MuCyc solver configuration file (["MuCyc", {...}], as under
          [config/solver/]) that solves assertion problems in place of
          [solver]; MuCyc reaches the predicate constraint solvers itself, so
          this is a path rather than a [solver] value *)
  report_counterexample : bool; [@default false]
      (** print, after an [unsat] verdict line, the counterexample the
          constraint solver gave (PPDP 2009's, from the [Unwind] solver),
          once it has passed the evaluation check; nothing else changes *)
  fixpoint_solver : MuVal.Config.t ext_file option; [@default None]
  nonterm_witness : bool; [@default false]
      (** for an assertion whose computation's infinite-trace effect is
          [false] (it states that the call terminates), search a looping run
          of the program before its constraints are solved, and answer
          [invalid] at once when one is found: a run
          that reaches a call of some function and, inside that call's own
          evaluation and with no store write or control effect between,
          calls the same code in an equal environment, so that the same
          steps and choices repeat forever.  Needs [enable_temp_eff].  Off:
          such assertions answer [valid] or [unknown] only.  A program that
          diverges without looping (an argument that grows) has no such
          run and stays [unknown] *)
  check_main_asserts : bool; [@default false]
      (** a file with no [[@@@assert]] that binds [main] is checked as if it
          asserted [typeof(main) <:] main's simple type: every [assert] that
          [main] can reach must hold (the input form of Horn-entailment
          benchmarks, whose property is an [assert] in [main]) *)
  toplevel_effects : ToplevelHandler.toplevel_effects;
      [@default ToplevelHandler.Fail_on_escape]
      (** what a top-level item that performs an operation or raises means:
          [Fail_on_escape] (OCaml's semantics: an operation or exception
          that escapes every handler is a failure, so the item is read under
          a handler whose every clause fails), or [Refuse] (the program is
          refused, as before 2026-11-02) *)
  atp_operations : MBcgen.Config.atp_operations; [@default Annotated]
      (** which effect operations the effect inference reads as
          answer-type polymorphic: with [Annotated], an operation every
          [perform] of which is written [perform_atp], whose every handler
          clause must then resume its continuation in tail position; a file
          with no [perform_atp] is read as with [Off] *)
  merge_instantiation_copies : bool; [@default true]
      (** first solve the problems generated with every use of a
          predicate-polymorphic definition sharing one instance of each of
          its abstracted predicates (one per predicate and argument sorts)
          instead of a fresh copy per use; an assertion that problem answers
          [sat] is answered [sat] (a solution of the shared system gives
          one of the copying system), and every other assertion is answered
          by the ordinary copying generation, as without this option.
          On by default: the copying generation doubles its constraints with
          each nesting of a polymorphic call and exhausts memory on a
          three-deep nesting that the shared system answers in about a
          second, and on 684 OCaml inputs the shared attempt changed no
          verdict, gained two and lost none.  The attempt runs in a forked
          copy raced against the copying run, the first to answer every
          assertion winning: run first instead, it delayed the copying run by
          up to [merged_attempt_timeout] on every input whose shared system
          it did not answer, and on relational inputs, where one predicate
          shared by several calls of a function must hold of all of their
          contexts at once, that shared system is often far harder than the
          copies (seconds or never, against under a second), so answers the
          copying run gives in most of a caller's time limit were lost.  Its
          cost is a second core for at most [merged_attempt_timeout] *)
  merged_attempt_timeout : int; [@default 20]
      (** the wall-clock budget, in seconds, of the shared attempt as a whole
          (its constraint generation and the solving of all its problems);
          when it runs out, the attempt gives up and the copying run, which
          has been running beside it, answers alone.  A time budget, because
          nothing in the problem predicts how long the constraint solver
          takes to find a solution or to give up; it bounds the second core
          the attempt takes, not the copying run's time *)
  ghost_params : bool; [@default false]
      (** insert an integer parameter before every function-typed parameter
          and an instantiation before every argument passed there, the
          constraint solver choosing each instantiation as a function of the
          integer variables in scope (the extra parameters of Unno, Terauchi
          and Kobayashi, POPL 2013, with which the refinement type system is
          relatively complete; [GhostParams] gives the transformation and
          what it refuses, in which case the program is read as without the
          option).  Off by default: unmeasured beyond the programs it was
          written for, and each instantiation adds a functional unknown *)
  ghost_inst_selector : int option; [@default None]
      (** with [ghost_params], how an instantiation is synthesised: [None], as
          a functional unknown over the integer variables in scope (any
          function the constraint solver can express); [Some k], as one
          integer constant per site that selects a candidate [x + d] with [x]
          an integer variable in scope and [|d| <= k] ([GhostInst.rtype]).
          Sound either way, the site being total.  The functional unknown
          did not find the instantiations of programs that need several
          (copies of arguments) within minutes, which [Some 0] finds in
          seconds; a larger [k] multiplies the ite chain that every
          constraint assuming a site carries, and programs whose ghosts are
          irrelevant then time out.  The default stays [None] because
          [ghost_params] itself is off *)
  ghost_inst_negations : bool; [@default false]
      (** with [ghost_inst_selector = Some k], also offer the negation [-x]
          of each in-scope integer [x], after the copies; ignored with
          [None].  Passing [f x] where [f] negates its argument needs it.
          With the selector an [FN] atom, the longer chain cost answers where
          ghosts are irrelevant and did not answer such a program, whose
          constraints were never built (see
          [ghost_inst_selector_constant]); with the selector a constant it
          answers one in 14 s and cost none of 116 programs at 30 s.  Off by
          default because [ghost_params] itself is off *)
  ghost_inst_selector_constant : bool; [@default false]
      (** with [ghost_inst_selector = Some k], make each site's selector an
          integer unknown of no argument (one constant for the whole
          problem) instead of the argument of a fresh [FN] unknown of one
          place; ignored with [None].  Same candidates and the same totality
          ([GhostInst.rtype]).  The [FN] atom is an unknown application in
          the body of every constraint that assumes the site, and the joint
          condensation that runs while the definitions of recursive
          predicates are read off enumerated about 100,000 refused closures
          per resolvent seeded on its copies, on a program passing a closure
          of a closure, before any constraint was built; a constant is a
          term, so nothing seeds on it.  Off by default because
          [ghost_params] itself is off; the SMT-LIB2 printer cannot state an
          integer-valued unknown and refuses such an instance *)
  ghost_effects : bool; [@default false]
      (** with [ghost_params], also translate effectful programs: an
          [annot]-prefixed type annotation gets the ghost parameters in its
          text instead of refusing the program, and each operation of the
          effect type ([external perform : 'a t -> 'a]) gets a ghost integer
          argument first, passed an instantiation at every construction and
          bound by a fresh never-read variable in every handler pattern, so
          that a handler's refinements may read what the performing context
          supplies (the hand-written ghost of POPL 2024's state handler).
          Sound for the same reason as the parameters: no code reads a
          ghost.  Off by default: measured only on the programs it was
          written for *)
  ghost_op_from_context : bool; [@default true]
      (** with [ghost_effects], an operation constructed inside a function
          with an integer parameter gets that parameter as its ghost argument
          (the innermost such function's last one, when not shadowed), and a
          site the constraint solver fills only where there is none.  This
          is the hand-written ghost of POPL 2024's state handler, a copy of
          the performing function's integer.  With a site at every
          operation instead, the state handler without its hand-written
          ghost timed out where the hand-written version answers in seconds,
          and the hand-written version itself slowed from 5 s to 45 s:
          choosing the copy among the selector's candidates was the cost,
          not the ghost.  On by default, but read only under
          [ghost_effects], which is off *)
  ghost_skip_handler_sites : bool; [@default true]
      (** with [ghost_effects], on a program with operations, insert no ghost
          before the function-typed parameters of a function that runs a
          handler ([match_with], [try_with]) and whose type changes only
          there, nor at its applications ([GhostParams.handler_runners]).
          Leaving them out is sound (fewer ghosts is the program with fewer
          extra parameters, which the constraint generator handles as any
          program); it can only cost typings that need the context of the
          closure passed to the handler-running function, which the operation
          ghost then has to carry.  Read only under [ghost_effects], which is
          off *)
  run_search_first : bool; [@default true]
      (** search for a failing run of every safety assertion (no fixpoint
          predicate, no temporal effect) by executing the program on small
          inputs before its constraints are solved, and answer [invalid] at
          once when one is found.  A failing run is evidence of a violation
          on its own, so the answer needs no refutation; without the search
          first, a program outside the fragment where a refutation is
          evidence gets its run only after the constraint solver has refuted
          the constraints, which for a multi-shot handler such as a
          choose-the-maximum client takes longer than the whole time limit
          although the run is on the first input.  Off: the search then
          runs only after a refutation that is not evidence, ghost
          parameters or not.  The search is
          bounded by shape (steps, inputs, choice sequences, Z3 questions),
          so on a safe program it costs at most those bounds.  The printer
          configurations set it off: a run found first answers [invalid]
          before the constraints reach the printer, so an unsafe program's
          problem would not be printed *)
  toplevel_failure_run : bool; [@default true]
      (** wherever a failing run is searched (before solving, or after a
          refutation that is not evidence), first evaluate the program's top
          level alone ([ConcreteEval.toplevel_failure]) and answer [invalid]
          when an [assert] fails or [Division_by_zero] escapes there in an
          item before the assertion's own: an assertion problem carries the
          constraints of the items before it, so that run violates the
          assertion (a failure in a later item is not reported for it).
          Unlike the search of [find_violation],
          this one also reads a program with a [[@@@mode]] annotation, under
          which a refutation is never evidence.  An exception or effect
          escaping the top level reaches it as well, since the top-level
          handler wraps it in [assert false].  On by default: over the RCaml
          safety, relational, optimisation, synthesis and QHFL inputs it
          turned seven answers from [unknown] to [invalid] and answered
          [invalid] on no input named safe.  The printer configurations set
          it off for the reason given at [run_search_first] *)
  expectation_unfolding_refutation : bool; [@default true]
      (** in the mode [hfl_prop_as_expectation], before an assertion's
          constraints are solved, evaluate the program with every fixed point
          cut at unfolding depth 1, 2, ... ([ExpectationApprox]) and answer
          [invalid] when the value so computed, a lower bound of the
          expectation in exact rationals, already violates the asserted upper
          bound: the approximants of a least fixed point lie below it, so the
          bound is false.  It answers only false bounds, which no typing
          proves, so it can turn an [unknown] or a [timeout] into [invalid]
          and nothing else; its cost on other assertions is bounded by the
          evaluator's step, depth and Z3 budgets, and it reads nothing
          outside that mode.  The printer configurations set it off for the
          reason given at [run_search_first] *)
  mbcsol : MBcsol.Config.t;
      [@default Common.Util.config_default MBcsol.Config.of_yojson "{}"]
      (** the effect-constraint solver's settings; its [verbose] is replaced
          by this configuration's *)
}
[@@deriving yojson]

module type ConfigType = sig
  val config : t
end

let instantiate_ext_files cfg =
  let open Or_error in
  PCSPSolver.Config.load_ext_file cfg.solver >>= fun solver ->
  CHCOptSolver.Config.load_ext_file cfg.chc_optimizer >>= fun chc_optimizer ->
  (match cfg.fixpoint_solver with
  | None -> Ok None
  | Some f -> MuVal.Config.load_ext_file f >>| Option.some)
  >>= fun fixpoint_solver -> Ok { cfg with solver; chc_optimizer; fixpoint_solver }

include MakeExtFile (struct
  type nonrec t = t

  let of_yojson = of_yojson
  let to_yojson = to_yojson
  let name = "RCaml"
  let instantiate = instantiate_ext_files
end)
