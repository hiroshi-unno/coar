open Core
open Common
open Common.Util
open Preprocessing
open Ast

module Make (Cfg : Config.ConfigType) = struct
  let config = Cfg.config

  let () =
    Atomic.set Evaluator.simplify_inline_lets_once
      config.simplify_inline_lets_once

  let with_bv_eval_policy f =
    Evaluator.with_skip_settled_bv_eval
      config.simplify_skip_settled_bv_eval f

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  let pcsp_solver () (* ToDo *) =
    let open Or_error in
    ExtFile.unwrap config.pcsp_solver >>= fun cfg ->
    Ok
      PCSPSolver.(
        (module Solver.Make (struct
          let config = cfg
        end) : Solver.SolverType))

  (* [uchc_unfolding ()]: the decision of a universally quantified Horn
     system by its unfolding into plain Horn clauses ([UchcBoundedUnfolding]),
     which [pcsp_solver] solves whole; outside the bounded fragment it answers
     [Unknown] with the reason on stderr.  Only the CHC solver's verdict is
     read, never its solution, so a verdict-only solver (which may run the
     rule transformations a solution would forbid) is enough. *)
  let uchc_unfolding () =
        let solve_chc clauses sorts =
          match pcsp_solver () with
          | Error e ->
              Debug.print @@ lazy ("[uchc-unfold] " ^ Error.to_string_hum e);
              `Unknown
          | Ok (module PCSPSolver : PCSPSolver.Solver.SolverType) -> (
              let senv = LogicOld.Term.pred_to_sort_env_map sorts in
              let params =
                PCSP.Params.make ~dtenv:(LogicOld.get_dtenv ())
                  ~fenv:(LogicOld.get_fenv ())
                  ~declared_measures:(LogicOld.get_declared_measures ())
                  (Logic.of_old_sort_env_map senv)
              in
              let bpvs = Map.key_set senv in
              PCSPSolver.reset ();
              match
                PCSPSolver.solve ~bpvs
                  (PCSP.Problem.of_old_formulas ~params
                     (Set.Poly.of_list clauses))
              with
              | Ok (PCSP.Problem.Sat _, _) -> `Sat
              | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
              | Ok (PCSP.Problem.Timeout, _) -> `Timeout
              | Ok _ -> `Unknown
              | Error e ->
                  Debug.print
                  @@ lazy ("[uchc-unfold] " ^ Error.to_string_hum e);
                  `Unknown)
        in
        UchcBoundedUnfolding.decide ~split:config.uchc_unfold_domain_split
          ~print:Debug.print ~solve_chc

  (* [uchc_decide ()]: under [Uchc_bounded_unfolding], [uchc_unfolding] in
     place of the refinement; [None] under the other proof searches. *)
  let uchc_decide () =
    match config.proof_search with
    | Config.Uchc_bounded_unfolding -> Some (uchc_unfolding ())
    | Config.Frame_search | Config.Relational | Config.Uchc_refine -> None

  (* [uchc_collapse ()]: under [Uchc_refine] with [uchc_collapse] set, the
     same unfolding as a first step of the procedure: an input in the bounded
     fragment is decided by the plain Horn clauses when their solver answers,
     and the refinement runs otherwise (a decline or an undecided answer). *)
  let uchc_collapse () =
    match config.proof_search with
    | Config.Uchc_refine when config.uchc_collapse -> Some (uchc_unfolding ())
    | Config.Uchc_refine | Config.Uchc_bounded_unfolding | Config.Frame_search
    | Config.Relational ->
        None

  let preprocess ~print problem =
    let timed name f x = FrameSearch.phase_time name (fun () -> f x) in
    problem
    |> (if config.simplify then timed "pre-simplify" Problem.simplify else Fn.id)
    |> (if config.gen_lemmas_with_ai then Problem.gen_lemmas ~print else Fn.id)
    |>
    if config.gen_determ_conjs then Problem.gen_determ_conjs ~print ~config
    else Fn.id
  (*|> Problem.infer |> snd*)

  (* [with_user_lemmas lemmas problem]: [problem] with the user's lemmas
     ([lemmas]: closed formulas over its predicates) added as conjectures for
     the relational search, which uses one only once it has proved it
     ([Problem.add_user_lemmas]).  A lemma naming a predicate the problem
     does not define is refused with a line on stderr, never kept unread.
     The frame search has no use for lemmas: under it they are reported as
     ignored, and ignoring a claim is always sound. *)
  let with_user_lemmas lemmas problem =
    if List.is_empty lemmas then problem
    else
      match config.proof_search with
      | Config.Frame_search | Config.Uchc_refine | Config.Uchc_bounded_unfolding
        ->
          Out_channel.eprintf
            "[MuCyc] %d user lemma(s) ignored: only the relational proof \
             search reads lemmas\n%!"
            (List.length lemmas);
          problem
      | Config.Relational ->
          let problem, refused =
            Problem.add_user_lemmas ~timeout:config.timeout_prove_each_conj
              lemmas problem
          in
          List.iter refused ~f:(fun (phi, why) ->
              Out_channel.eprintf
                "[MuCyc relational] user lemma refused (%s): %s\n%!" why
                (LogicOld.Formula.str_of phi));
          if config.generalise_goals_by_containment then
            Problem.generalise_goals_by_containment
              ~timeout:config.timeout_prove_each_conj
              (List.filter lemmas ~f:(fun phi ->
                   not (List.exists refused ~f:(fun (r, _) -> phys_equal r phi))))
              problem
          else problem

  let solve_chc_shaped ?on_counterexample ?(lemmas = []) ~dtenv muclp =
    let open Or_error.Monad_infix in
    (FrameSearch.phase_time "pre-of-muclp" (fun () ->
         Problem.of_muclp ~dtenv muclp)
    |> preprocess ~print:Debug.print
    |> with_user_lemmas lemmas
    |>
    (* Instead of storing it inside Problem.t, pass it directly to FrameSearch here *)
    (* ToDo: Pass everything from pCSP to muCLP *)
    (* [proof_search] selects the procedure; the relational one ignores
       [dtenv] and the frame search's own fields *)
    match config.proof_search with
    | Config.Frame_search ->
        FrameSearch.solve ~dtenv ~print:Debug.print ~config ?on_counterexample
          pcsp_solver
    | Config.Relational ->
        InductiveEntailmentSearch.solve ~print:Debug.print ~config pcsp_solver
    | Config.Uchc_refine | Config.Uchc_bounded_unfolding ->
        fun _ ->
          Or_error.error_string
            "MuCyc's UCHC procedure reads an SMT-LIB input's assertions (-p \
             pcsp on an .smt2 file); it does not take a fixpoint-logic problem")
    >>= fun (sol, _) -> Ok sol

  (* [FrameSearch] is a Spacer-style frame search whose frames over-approximate
     the least fixpoints; that is sound only for goals in which the predicates
     occur negatively (CHC shape: [body => false]).  A positive occurrence would
     be "proved" by the over-approximation, and greatest fixpoints are not
     supported at all.

     [is_closed_query muclp]: the query has no universal prefix and no free
     term variable.  It licenses the caller's negate-and-flip step, which is
     sound only for a sentence (the least fixpoints fix one interpretation, so
     a sentence is true there iff its negation is not): an open query means
     its universal closure, and the negation of [forall x. phi] is
     [exists x. not phi], not the [forall x. not phi] that solving the negated
     open query asks.  Counting only the universal prefix read a free [x] as
     closed, and [x < 0 \/ P x] with [P] a least fixpoint false at [x = -1]
     was answered [valid].  The readers close their queries, so this guards
     the callers that may not.  A positive occurrence under a universal stays
     refused: proving it needs an under-approximation of the least fixpoint,
     which a frame search does not build, and stripping the universal into
     free variables changes nothing about that. *)
  let is_closed_query muclp =
    let query = muclp.MuCLP.Problem.query in
    Set.is_empty (fst @@ LogicOld.Formula.rm_quant ~forall:true query)
    && Set.is_empty (LogicOld.Formula.tvs_of query)

  (* [polarity_of_query muclp]: whether the query, its universal prefix
     stripped, has negative and positive predicate occurrences, as read off
     its clausal form.  [Error] when that form cannot be built -- the clausal
     form refuses an existential over a predicate occurrence, as in
     [exists a. P (3 * a)] -- with the clausal form's own message. *)
  let polarity_of_query muclp =
    let exi_senv =
      LogicOld.Term.pred_to_sort_env_map @@ MuCLP.Problem.penv_of muclp
    in
    let _, query =
      LogicOld.Formula.rm_quant ~forall:true
      @@ LogicOld.Formula.aconv_tvar muclp.MuCLP.Problem.query
    in
    match Sequent.of_formula exi_senv query with
    | exception Failure msg -> Or_error.error_string msg
    | seqs ->
        let seqs = Set.to_list seqs in
        Ok
          ( List.exists seqs ~f:(fun s ->
                Fn.non List.is_empty s.Sequent.left_atms),
            List.exists seqs ~f:(fun s ->
                Fn.non List.is_empty s.Sequent.right_atms) )

  let solve_by_proof_search ?on_counterexample ?lemmas ~dtenv muclp =
    let open Or_error.Monad_infix in
    (* A muCLP predicate carries one of three fixpoint kinds, [Mu], [Nu] and
       [MuOrNu].  This guard used to test [= Nu], so a [MuOrNu] predicate slipped
       through and died deeper down in [FrameSearch.def_of], whose lookup
       matches [Some (Mu, _, _)] only, with the message "FrameSearch.def_of"
       and nothing else -- which is what every `-p ltsterm`/`ltsnsafe` run with
       this backend hit, because the LTS-to-muCLP reduction marks every
       non-cut-point location [MuOrNu].  Refusing anything that is not [Mu] gives
       those runs the explanation this branch was written to give.
       ([MuOrNu] means the kind is immaterial: every cycle through a
       non-cut-point location passes a cut point, so its least and greatest
       fixpoints coincide and the search could in principle treat it as
       [Mu].  That is a change to what
       this solver attempts, not to what it says, so it is left alone.) *)
    if
      List.exists muclp.MuCLP.Problem.preds ~f:(fun (p : MuCLP.Pred.t) ->
          Stdlib.(p.kind <> LogicOld.Predicate.Mu))
    then
      Or_error.error_string
        "MuCyc supports only least-fixpoint (mu) predicates; use MuVal or \
         MuStrat for this problem"
    else
      let closed = is_closed_query muclp in
      (* a closed query whose clausal form shows only positive occurrences,
         or has no clausal form at all (an existential over an occurrence):
         [lfp |= phi] iff the CHC [{defs} + {phi => false}] is unsat iff the
         query [not phi] is invalid; the negated query is tried when it is
         CHC-shaped *)
      let solve_negated () =
        let muclp' =
          {
            muclp with
            query = LogicOld.Formula.mk_neg muclp.MuCLP.Problem.query;
          }
        in
        match polarity_of_query muclp' with
        | Error e ->
            Error
              (Error.tag e
                 ~tag:
                   "MuCyc cannot handle this query: neither it nor its \
                    negation has a clausal form; use MuVal or MuStrat")
        | Ok (_, true) ->
            Or_error.error_string
              "MuCyc cannot handle this query: the negated query still has a \
               positive predicate occurrence; use MuVal or MuStrat"
        | Ok (_, false) -> (
          Debug.print
          @@ lazy
               "[MuCyc] the query has only positive predicate occurrences; \
                solving the negated query and flipping the verdict";
          (* the lemmas are facts of the same least fixpoints, so they
             serve the negated query as well *)
          solve_chc_shaped ?lemmas ~dtenv muclp' >>= fun sol ->
          Ok
            (match sol with
            | Verdict.Valid -> Verdict.Invalid
            | Verdict.Invalid -> Verdict.Valid
            | sol -> sol))
      in
      match polarity_of_query muclp with
      | Ok (_, false) ->
          solve_chc_shaped ?on_counterexample ?lemmas ~dtenv muclp
      | Ok (false, true) when closed -> solve_negated ()
      | Error _ when closed -> solve_negated ()
      | Error e ->
          (* an open query (a universal prefix or a free variable) whose
             clausal form fails, as [forall l. exists n. Len l n] does: the
             negate-and-flip step needs a sentence, so this is a refusal, and
             it says whose and why rather than passing on the clausal form's
             bare message *)
          Error
            (Error.tag e
               ~tag:
                 "MuCyc cannot handle this query: it has no clausal form and, \
                  being open (a universal prefix or a free variable), cannot \
                  be negated; use MuVal or MuStrat")
      | Ok _ ->
          Or_error.error_string
            "MuCyc cannot handle a query with a positive predicate occurrence \
             under a universal quantifier or mixed with negative occurrences \
             (its frame search is sound only for CHC-shaped goals); use MuVal \
             or MuStrat"

  (* [preprocess_muclp muclp]: the problem the ground-query solve and the
     proof search work on.  Under [As_converted], [muclp] itself.  Under
     [Optimize], the muCLP optimizer's output after [rounds] runs (at least
     one), each on its simplified input, as MuVal runs it; first comes the
     undefined-predicate check MuVal applies (it turns a predicate applied
     without a definition into an error that names the input, where the
     optimizer's passes would otherwise fail on a lookup).
     Contract: the result's query has the same truth value as [muclp]'s under
     the muCLP fixpoint semantics -- every optimizer step is obliged to preserve
     it -- so a verdict for the result is a verdict for [muclp].  Nothing else
     carries over: predicates may be inlined away, renamed, given fewer
     arguments or added (a quantifier the optimizer erases becomes a fresh
     predicate standing for the quantified projection, with its source's
     fixpoint sign), which costs nothing here because MuCyc reports a verdict
     and no interpretation.  The result is any muCLP; the proof search's own
     guards (least fixpoints only, a CHC-shaped or negatable query) are applied
     to it afterwards as to any input.  The optimizer draws fresh predicate
     names from the global counter, so this runs before any solver domain
     exists. *)
  let preprocess_muclp muclp =
    match config.muclp_preprocessing with
    | Config.As_converted -> Ok muclp
    | Config.Optimize { optimizer; rounds } ->
        let open Or_error.Monad_infix in
        ExtFile.unwrap optimizer >>= fun optimizer_cfg ->
        let (module Optimizer : MuCLP.Optimizer.OptimizerType) =
          MuCLP.Optimizer.make optimizer_cfg
        in
        let muclp = MuCLP.Problem.check_problem muclp in
        Debug.print
        @@ lazy (sprintf "before optimization: %s\n" @@ MuCLP.Problem.str_of muclp);
        let muclp =
          Common.PhaseTime.with_phase "mucyc-optimize" @@ fun () ->
          Fn.apply_n_times ~n:(max 1 rounds)
            (fun muclp -> Optimizer.f (MuCLP.Problem.simplify muclp))
            muclp
        in
        Debug.print
        @@ lazy (sprintf "after optimization: %s\n" @@ MuCLP.Problem.str_of muclp);
        Ok muclp

  let solve ?(print_sol = false) ?(dtenv = Map.Poly.empty) ?on_counterexample
      ?lemmas muclp =
    let open Or_error.Monad_infix in
    (* [ground_query_solve]: asked on the problem [preprocess_muclp] returns,
       the one the proof search would receive; an answer is that problem's,
       hence [muclp]'s.  [None] leaves the run as it was.  Its one-line
       account goes to the debug log, and also to stderr while the phase-time
       account is on (a diagnostic run), so that a run tells a ground-decided
       answer from a proof search's. *)
    preprocess_muclp muclp >>= fun muclp ->
    (match
       MuCLP.GroundSolve.run ~phase:"mucyc-ground-solve"
         ~report:(fun line ->
           Debug.print @@ lazy line;
           if !Common.PhaseTime.on then (
             Out_channel.output_string stderr (line ^ "\n");
             Out_channel.flush stderr))
         config.ground_query_solve muclp
     with
      | Some sol -> Ok sol
      | None -> (
          match config.proof_search with
          | Config.Uchc_refine | Config.Uchc_bounded_unfolding -> (
              (* the UCHC procedure takes a fixpoint-logic problem of one
                 fixpoint kind as a universally quantified Horn system (the
                 greatest-fixpoint kind through its dual), and refuses the
                 rest with the reason *)
              (* An experiment switch, [COAR_UCHC_SEED_FILE] naming an
                 SMT-LIB file: its assertions, over predicates declared with
                 [declare-fun] under the names the conversion gave them, are
                 the claims [COAR_UCHC_SEED_LEMMAS] seeds (each a closed
                 [forall x. P(x) => phi(x)]).  A fixpoint-logic problem made
                 by a conversion (a transition system's termination) has no
                 input of its own to carry them, unlike an SMT-LIB file's
                 [(set-info :coar-lemma ...)].  Nothing checks the claims. *)
              (match Sys.getenv "COAR_UCHC_SEED_FILE" with
              | Some file ->
                  UchcRefine.seed_lemmas :=
                    LogicOld.Formula.conjuncts_list_of
                      (SMT.Smtlib2.from_smt2_file ~print:Debug.print
                         ~inline:true ~decl_reading:SMT.Problem.Synthesize file)
              | None -> ());
              match
                UchcRefine.solve_muclp ?decide:(uchc_decide ())
                  ?collapse:(uchc_collapse ()) ~config
                  ~print:Debug.print muclp
              with
              | v -> Ok v
              | exception Common.Refusal.Refused msg -> Or_error.error_string msg)
          | Config.Frame_search | Config.Relational ->
              solve_by_proof_search ?on_counterexample ?lemmas ~dtenv muclp))
    >>= fun sol ->
    if print_sol then print_endline @@ Verdict.str_of sol;
    Ok sol

  (* [lemmas]: claims about [pcsp]'s predicates the user states (RCaml's
     [[@@@lemma]], an SMT-LIB file's [(set-info :coar-lemma ...)]), closed
     formulas over its predicate variables.  They are not part of the
     problem: the relational search tries to prove each and uses only the
     proved ones, so they can change how fast an answer comes, never which
     answer.  Their predicates are kept through the predicate elimination
     below, which would otherwise be free to remove them. *)
  (* [solve_uchc ~print_sol pcsp]: [pcsp]'s answer by the UCHC procedure, which
     reads the assertions the reader kept as written ([main] asks for them
     under this proof search); [pcsp] itself is not read, since the reader has
     replaced every universal over a predicate occurrence in a clause body by a
     functional predicate, which this backend cannot take.  The answer is the
     assertions', hence [pcsp]'s.  An input read without kept assertions (a
     [.clp] file, or a reading with switches) is refused.

     The UCHC procedure reads every declared unknown as an ordinary predicate:
     a kind the input declares ([declare-fnp], [declare-wfp], ...) is not read,
     so the procedure answers the question without the kind's obligation.  A
     satisfiable answer therefore says nothing about such an input (reported
     [unknown]: on two clauses forcing one functional predicate to be both
     true and false at the same argument it answered satisfiable).  An
     unsatisfiable answer carries over exactly when every declared kind only
     adds an obligation on the predicate's interpretation (functional,
     single-valued, total, well-founded, disjunctively well-founded): every
     solution of the kinded problem then solves the clauses alone, so clauses
     without a solution leave the kinded problem none.  Any other kind (an
     admissible, parity or real-valued one) changes what the clauses mean, and
     its answers are reported [unknown] in both directions. *)
  let solve_uchc ~print_sol pcsp =
    match PCSP.Parser.get_last_plain_assertions () with
    | None ->
        Or_error.error_string
          "MuCyc's UCHC procedure needs an SMT-LIB input read without reader \
           switches"
    | Some (_, phis, (envs : SMT.Problem.envs)) ->
        let declared_kinds =
          Map.Poly.to_alist
          @@ Map.Poly.filter_keys ~f:(Map.Poly.mem envs.exi_senv)
          @@ Map.Poly.filter ~f:(Fn.non Kind.is_ord) envs.kind_map
        in
        let restriction_only =
          List.for_all declared_kinds ~f:(fun (_, k) ->
              match k with
              | Kind.FN | Kind.Uniq _ | Kind.Tot _ | Kind.WF | Kind.DWF -> true
              | _ -> false)
        in
        let kinds_str () =
          String.concat ~sep:", "
          @@ List.map declared_kinds ~f:(fun (v, k) ->
              sprintf "%s (%s)" (Ident.name_of_tvar v) (Kind.str_of k))
        in
        let sol =
          match
            UchcRefine.solve ?decide:(uchc_decide ())
              ?collapse:(uchc_collapse ()) ~config
              ~print:Debug.print phis envs
          with
          | Verdict.Valid when not (List.is_empty declared_kinds) ->
              Out_channel.eprintf
                "[uchc] satisfiable without the declared kinds of %s, which \
                 says nothing about the input\n\
                 %!"
                (kinds_str ());
              PCSP.Problem.Unknown
          | Verdict.Invalid when not restriction_only ->
              Out_channel.eprintf
                "[uchc] unsatisfiable without the declared kinds of %s, which \
                 change what the clauses mean: says nothing about the input\n\
                 %!"
                (kinds_str ());
              PCSP.Problem.Unknown
          | Verdict.Valid -> PCSP.Problem.Sat Map.Poly.empty
          | Verdict.Invalid -> PCSP.Problem.Unsat None
          | Verdict.Unknown -> PCSP.Problem.Unknown
          | Verdict.Timeout -> PCSP.Problem.Timeout
        in
        ignore pcsp;
        if print_sol then print_endline (PCSP.Problem.str_of_solution sol);
        Or_error.return
          ( sol,
            {
              PCSatCommon.State.num_cegis_iters = -1;
              unsat_witness = None;
              kind_certificates = Map.Poly.empty;
            } )

  (* [solve_pfwn ~print_sol pcsp]: [pcsp] (a clause file's problem, with
     functional and well-founded unknowns allowed) translated by [PfwnUchc]
     into a universally quantified Horn system and solved by the UCHC
     procedure.  Only an unsatisfiable answer carries over (the translation is
     sound for refutation only); a satisfiable one is reported as [unknown]. *)
  let solve_pfwn ~print_sol pcsp =
    let sol =
      match
        PfwnUchc.translate ~print:Debug.print
          ~projection:config.uchc_pfwn_projection
          ~split_bools:config.uchc_pfwn_split_bools
          ~max_instances:config.uchc_pfwn_max_instances pcsp
      with
      | exception Common.Refusal.Refused msg ->
          Out_channel.eprintf "[pfwn-uchc] refused: %s\n%!" msg;
          PCSP.Problem.Unknown
      | tr -> (
          Out_channel.eprintf "[pfwn-uchc] %s\n%!" tr.PfwnUchc.summary;
          List.iter tr.phis ~f:(fun phi ->
              Debug.print
              @@ lazy ("[pfwn-uchc] " ^ LogicOld.Formula.str_of phi));
          match
            UchcRefine.solve_assertions ~config ~print:Debug.print tr.phis
              tr.exi_senv
          with
          | Verdict.Invalid -> PCSP.Problem.Unsat None
          | Verdict.Valid ->
              Out_channel.eprintf
                "[pfwn-uchc] the translated system is satisfiable, which says \
                 nothing about the input\n%!";
              PCSP.Problem.Unknown
          | Verdict.Unknown -> PCSP.Problem.Unknown
          | Verdict.Timeout -> PCSP.Problem.Timeout
          | exception Common.Refusal.Refused msg ->
              Out_channel.eprintf
                "[pfwn-uchc] the UCHC procedure refused: %s\n%!" msg;
              PCSP.Problem.Unknown)
    in
    if print_sol then print_endline (PCSP.Problem.str_of_solution sol);
    Or_error.return
      ( sol,
        {
          PCSatCommon.State.num_cegis_iters = -1;
          unsat_witness = None;
          kind_certificates = Map.Poly.empty;
        } )

  let solve_pcsp ?(print_sol = false) ?(lemmas = []) pcsp =
    (* This backend reduces a predicate constraint problem to fixpoint logic,
       and a fixpoint problem has no place to carry a predicate's KIND: the
       reduction makes every predicate an ordinary least fixpoint.  Every kind
       but the ordinary one states an obligation the clauses do not -- a
       functional predicate must be total and deterministic, a well-founded one
       may not contain a cycle, a non-empty one may not be false everywhere --
       so dropping it answers a weaker question, and the answer comes back
       "satisfiable" on inputs the kind is what refutes.  Measured over the
       eighteen shipped `.clp` files that declare such a kind, the predicate
       constraint solver refutes four and this path answered satisfiable on
       all eighteen of them, among them a three-line file whose two clauses force one
       functional predicate to take two values at the same argument.

       The problem constructor is shared -- the class name on the command line
       documents the input and nothing checks it -- so the compatibility table
       cannot refuse the pairing and the check has to happen here.  Naming the
       one kind that IS supported cannot go stale the way a list of kinds to
       refuse did: the kinds nobody thought of were accepted by such a list. *)
    match config.proof_search with
    | Config.Uchc_refine
      when config.uchc_pfwn_translation
           && Option.is_none (PCSP.Parser.get_last_plain_assertions ()) ->
        UchcRefine.seed_lemmas := lemmas;
        solve_pfwn ~print_sol pcsp
    | Config.Uchc_refine | Config.Uchc_bounded_unfolding ->
        UchcRefine.seed_lemmas := lemmas;
        solve_uchc ~print_sol pcsp
    | Config.Frame_search | Config.Relational ->
    PCSP.Problem.refuse_non_ord_kinds ~backend:"MuCyc" pcsp;
    (* A universally quantified array that a clause only reads becomes one
       element variable per read ([ReadOnlyArrays.elim_clause], exact in every
       model of the array theory).  Left as it is, preprocessing substitutes a
       read into a predicate argument, the array becomes a variable of the
       sequent, and every induction hypothesis built from it quantifies over
       arrays, so each query that uses one asks the SMT solver a quantified
       array question. *)
    let pcsp =
      if config.elim_read_only_arrays then
        PCSP.Problem.map_old_changed pcsp ~f:(fun c ->
            match ReadOnlyArrays.elim_clause c with
            | None -> None
            | Some c ->
                Common.PhaseTime.event_here "mucyc-fire-read-only-array";
                Some c)
      else pcsp
    in
    let (module Preprocessor : Preprocessor.PreprocessorType) =
      Preprocessor.(
        make @@ Config.make config.enable_pvar_elim config.verbose 4 4 true)
    in
    Debug.print
    @@ lazy "************* converting pfwCSP to muCLP ***************";
    let bpvs =
      Set.Poly.union_list
      @@ List.map lemmas ~f:(fun phi ->
          Set.Poly.map ~f:Ident.pvar_to_tvar @@ LogicOld.Formula.pvs_of phi)
    in
    FrameSearch.phase_time "pre-pcsp" @@ fun () ->
    Preprocessor.solve ~bpvs
      (fun ?oracle pcsp ->
        ignore oracle;
        let open Or_error.Monad_infix in
        (* the counterexample of a refuted expansion, when the unwinding
           route gives one ([report_counterexample]); only the direct
           (CHC-shaped) query records it, never a negated one *)
        let cex = ref None in
        solve ~print_sol:false
          ~dtenv:(PCSP.Problem.dtenv_of pcsp)
          ~on_counterexample:(fun c -> cex := Some c)
          ~lemmas
          (FrameSearch.phase_time "pre-of-chc" (fun () ->
               MuCLP.Util.of_chc ~print:Debug.print ~only_pos:false pcsp))
        >>= fun sol ->
        let sol =
          match sol with
          | Verdict.Valid -> PCSP.Problem.Sat Map.Poly.empty (* ToDo *)
          | Verdict.Invalid ->
              PCSP.Problem.Unsat
                (Option.map !cex ~f:(fun c -> PCSP.Problem.Counterexample c))
          | Verdict.Unknown -> PCSP.Problem.Unknown
          | Verdict.Timeout -> PCSP.Problem.Timeout
        in
        if print_sol then print_endline (PCSP.Problem.str_of_solution sol);
        Or_error.return
          ( sol,
            {
              PCSatCommon.State.num_cegis_iters = -1 (*ToDo*);
              unsat_witness = None;
              kind_certificates = Map.Poly.empty;
            } ))
      pcsp

  (* [threshold] is the probability a stochastic problem (one with a [(random
     ...)] quantifier) is compared with, from the file's [(set-info :threshold
     q)], one half when the file states none.  Such a problem is answered by
     the CAD elimination engine ([SsmtCad]) over the reals: [sat] only where
     the probability is strictly greater than the threshold, [unsat] where it
     is at most the threshold.  A threshold of one is answered [unsat]
     outright, a uniform distribution whose constant bounds leave no interval
     [unknown], and a real draw with equal constant bounds is the point mass
     at that value.  A problem the engine declines, an integer draw, or the
     generator engine ([ssmt_engine = Generator_or_unknown], not part of this
     build) is answered [unknown] with the reason on stderr.
     Problems without a [random] quantifier ignore the threshold. *)
  (* [solve_qfl_bounded qfls]: each QFL problem answered by exact bounded
     evaluation (a refutation or nothing; [solve_qfl] calls it when
     [qfl_bounded_eval] is set); the depth values go to stderr. *)
  let solve_qfl_bounded ?(print_sol = false) (qfls : QFL.Problem.t list) =
    if not config.qfl_bounded_eval then
      Or_error.error_string "internal: solve_qfl_bounded without qfl_bounded_eval"
    else
      Or_error.return
        (List.map qfls ~f:(fun qfl ->
             let note s = prerr_endline ("note: " ^ s) in
             let answer =
               match BoundedEval.of_qfl qfl with
               | exception BoundedEval.Declined r ->
                   note ("bounded evaluation declines the problem: " ^ r);
                   QFL.Problem.Unknown
               | exception SsmtCad.Declined r ->
                   note ("bounded evaluation declines the problem: " ^ r);
                   QFL.Problem.Unknown
               | sys, init, s0, p, strict -> (
                   match
                     BoundedEval.evaluate ~report:note
                       ~max_depth:config.qfl_bounded_eval_max_depth sys init s0
                       p ~strict
                   with
                   | BoundedEval.Refuted n ->
                       note (sprintf "refuted at depth %d" n);
                       QFL.Problem.Invalid
                   | BoundedEval.Unknown r ->
                       note r;
                       QFL.Problem.Unknown)
             in
             if print_sol then print_endline (QFL.Problem.str_of_solution answer);
             answer))

  let solve_smt ?(print_sol = false) ?(threshold = Q.of_ints 1 2) g =
    Debug.print
    @@ lazy (sprintf "original input: %s\n" @@ LogicOld.Formula.str_of g);
    (* the declared constants, closed here with an outermost existential;
       kept only so that a refusal of their sorts names them *)
    let free = Set.to_list @@ LogicOld.Formula.sort_env_of g in
    let g = LogicOld.Formula.mk_exists_if_bounded free g in
    Debug.print @@ lazy (sprintf "closed: %s\n" @@ LogicOld.Formula.str_of g);
    let g =
      LogicOld.Formula.move_quantifiers_to_front @@ Normalizer.normalize
      @@ Evaluator.simplify @@ LogicOld.Formula.elim_ite @@ Normalizer.normalize
      @@ LogicOld.Formula.elim_let
      @@ Normalizer.normalize_let ~rename:true
      @@ Typeinf.typeinf_formula
           ~print:(*Debug.print*) (fun _ -> ())
           ~default:(Some LogicOld.T_int.SInt (*ToDo*))
      @@ LogicOld.Formula.aconv_tvar g
    in
    Debug.print
    @@ lazy (sprintf "prenex normal form: %s\n" @@ LogicOld.Formula.str_of g);
    (* A real draw [Uniform(a, a)] with equal constant bounds is the point
       mass at [a] (the measure that [Uniform(a, b)] tends to as [b] tends to
       [a]; it has no density, and the exact solver's interval measure gave
       it probability 0 while its propositional check read it as a point).
       Drawing from it is substituting [a]: the probability of the matrix is
       1 where the substituted formula holds and 0 elsewhere, so the binder is
       replaced by the substitution, exactly.  Assumes the prenex form above
       (binders in front, variables renamed apart); bounds mentioning a
       variable are left to the solvers.  [point_draws] says whether one was
       replaced, since the threshold still applies to such a problem. *)
    let g, point_draws =
      let const t =
        if not (Set.is_empty (LogicOld.Term.tvs_of t)) then None
        else
          match Evaluator.eval_term t with
          | Value.Int z -> Some (Q.of_bigint z)
          | Value.Real q -> Some q
          | _ -> None
      in
      let rec elim = function
        | LogicOld.Formula.Bind
            ( LogicOld.Formula.Random (LogicOld.Rand.Uniform (t1, t2)),
              [ (x, _) ],
              body,
              _ )
          when match (const t1, const t2) with
               | Some q1, Some q2 -> Q.equal q1 q2
               | _ -> false ->
            let body, _ = elim body in
            (LogicOld.Formula.subst (Map.Poly.singleton x t1) body, true)
        | LogicOld.Formula.Bind (binder, senv, body, info) ->
            let body, found = elim body in
            (LogicOld.Formula.mk_bind ~info binder senv body, found)
        | phi -> (phi, false)
      in
      elim g
    in
    (* Read before [elim_redundant_quantifiers], which drops a [random] binder
       whose variable does not occur: the problem stays stochastic and its
       threshold still applies, but the remaining prefix no longer says so. *)
    let distributions =
      List.filter_map (fst @@ LogicOld.Formula.split_quantifiers g)
        ~f:(function LogicOld.Formula.Random rand, _ -> Some rand | _ -> None)
    in
    let g, div_mod_defs =
      LogicOld.Formula.rm_div_mod_defs
        ~universal_under_forall:config.qsat_universal_quotients
        ~drop_implied_pairs:config.qsat_drop_implied_quotient_pairs
      @@ LogicOld.Formula.elim_redundant_quantifiers g
    in
    let g = Normalizer.normalize @@ Evaluator.simplify g in
    (* With universally bound quotients, the dividend and the quotient and
       remainder of an operation share a block, and the projection eliminates
       a block's variables in the order of their depth here: 0 for an input
       variable, one more than the deepest operand variable for a quotient or
       remainder ([div_mod_defs] is acyclic).  Without the option the map is
       empty and the order is the one before. *)
    let aux_depth =
      if not config.qsat_universal_quotients then Map.Poly.empty
      else
        let memo = Hashtbl.Poly.create () in
        let rec depth x =
          match Map.Poly.find div_mod_defs x with
          | None -> 0
          | Some operands -> (
              match Hashtbl.find memo x with
              | Some d -> d
              | None ->
                  let d =
                    1
                    + Set.fold operands ~init:0 ~f:(fun acc y ->
                          Int.max acc (depth y))
                  in
                  Hashtbl.set memo ~key:x ~data:d;
                  d)
        in
        Map.Poly.mapi div_mod_defs ~f:(fun ~key ~data:_ -> depth key)
    in
    Debug.print @@ lazy (sprintf "input: %s\n" (LogicOld.Formula.str_of g));
    let quantifiers, f = LogicOld.Formula.split_quantifiers g in
    (* A uniform distribution whose constant bounds leave no interval
       (lower > upper) is no distribution at all, and the
       bounds constraint is then unsatisfiable, which every route read as
       probability 0 and answered [unsat].  Bounds mentioning variables are
       not checked here. *)
    let degenerate_support =
      let value t =
        if not (Set.is_empty (LogicOld.Term.tvs_of t)) then None
        else
          match Evaluator.eval_term t with
          | Value.Int z -> Some (Q.of_bigint z)
          | Value.Real q -> Some q
          | _ -> None
      in
      List.exists distributions ~f:(function
        | LogicOld.Rand.Uniform (t1, t2) -> (
            match (value t1, value t2) with
            | Some q1, Some q2 -> Q.(q1 > q2)
            | _ -> false)
        | LogicOld.Rand.IntUniform (t1, t2) -> (
            match (value t1, value t2) with
            | Some q1, Some q2 -> Q.(q1 > q2)
            | _ -> false)
        | _ -> false)
    in
    let res =
      if degenerate_support then (
        Out_channel.output_string Out_channel.stderr
          "note: a uniform distribution of this problem has an empty support, \
           so the answer is unknown\n";
        Out_channel.flush Out_channel.stderr;
        `Unknown)
      else if
        ((not (List.is_empty distributions)) || point_draws)
        && Q.(threshold >= one)
      then
        (* A probability never exceeds one, so a threshold of one (the parser
           admits no larger) is never strictly exceeded.  The solvers below
           cannot be left to find this: when the event holds for every draw,
           the exact solver's propositional check answers [sat] before it
           compares any probability with the threshold, and when the drawn
           variable does not occur its binder is gone and the problem is
           solved as a non-stochastic one. *)
        `Res Qsat.UNSAT
      else
      (* the SMT solver's [unknown] on a check the search needed decided is the
         answer [unknown], with its reason on stderr (the stdout line stays the
         verdict alone) *)
      let res_of solve =
        match solve () with
        | r -> `Res r
        | exception Qsat.Undecided reason ->
            Out_channel.output_string Out_channel.stderr
              (sprintf
                 "note: the SMT solver answered unknown to a check MuCyc's \
                  QSAT solver needed decided, so the answer is unknown; the \
                  solver's reason: %s\n"
                 reason);
            Out_channel.flush Out_channel.stderr;
            `Unknown
      in
      match Qsat.decide_theory ~free quantifiers with
      | QBF ->
          let open Qsat.QSAT (Mbp.Boolean) in
          res_of (fun () ->
              solve ~aux_depth ~config ~print:Debug.print quantifiers f)
      | LRA when config.lra_one_sided_rest ->
          let open Qsat.QSAT (Mbp.LRA_one_sided) in
          res_of (fun () ->
              solve ~aux_depth ~config ~print:Debug.print quantifiers f)
      | LRA ->
          let open Qsat.QSAT (Mbp.LRA) in
          res_of (fun () ->
              solve ~aux_depth ~config ~print:Debug.print quantifiers f)
      | LIA ->
          let open Qsat.QSAT (Mbp.LIA) in
          res_of (fun () ->
              solve ~aux_depth ~config ~print:Debug.print quantifiers f)
      | BV ->
          let open Qsat.QSAT (Mbp.BV) in
          res_of (fun () ->
              solve ~aux_depth ~config ~print:Debug.print quantifiers f)
      | (PLRA | PLIA) as theory ->
          (* Two probabilistic solvers, and which one applies is decided by the
             *shape of the prefix*, not by running one and catching what it
             throws: a catch-all here would also swallow the timeout the alarm
             raises into whatever frame is running, turning an expired budget
             into a second, slower attempt.  The generator-based solver gives
             an exact answer but assigns one alternation level per block and
             samples at level zero, so it needs the probabilistic block to be
             innermost and to bind a single variable.  Anything else -- a
             probabilistic quantifier that is outermost or in the middle, or one
             binding several variables at once -- is answered [unknown] (the
             contract is stated at that branch). *)
          let exact_prefix =
            match List.rev quantifiers with
            | (LogicOld.Formula.Random _, [ _ ]) :: rest ->
                List.for_all rest ~f:(function
                  | LogicOld.Formula.Random _, _ -> false
                  | _ -> true)
            | _ -> false
          in
          let gaussian =
            List.exists quantifiers ~f:(function
              | LogicOld.Formula.Random (LogicOld.Rand.Gauss _), _ -> true
              | _ -> false)
          in
          if exact_prefix && gaussian then (
            (* The exact solver measures a region by its length within the
               bounds of a uniform distribution's support; a Gaussian has
               unbounded support and a density, which it cannot integrate.  It
               used to reach the bound construction and stop there with an
               uncaught [Failure], i.e. a crash where [unknown] is the answer. *)
            Out_channel.output_string Out_channel.stderr
              "note: the exact probabilistic solver handles uniform \
               distributions only, and this problem draws from a Gaussian, so \
               the answer is unknown\n";
            Out_channel.flush Out_channel.stderr;
            `Unknown)
          else if
            Stdlib.( = ) theory Qsat.PLRA
            && (match config.ssmt_engine with
               | Config.Cad_elimination -> true
               | Config.Generator_or_unknown -> false)
          then (
            (* The CAD engine reads any prefix; where it declines (a
               Gaussian, an integer or Boolean variable, a non-polynomial
               term, a root of degree > 1 under a supremum) the answer is
               [unknown] with the reason on stderr, and its exact value is
               printed on stderr when it answers. *)
            let note s =
              Out_channel.output_string Out_channel.stderr ("note: " ^ s ^ "\n");
              Out_channel.flush Out_channel.stderr
            in
            let declined reason =
              note
                ("the CAD elimination engine declines this problem (" ^ reason
               ^ "), so the answer is unknown");
              `Unknown
            in
            match config.ssmt_report with
            | Config.Value -> (
                match SsmtCad.solve_value ~report:note quantifiers f with
                | `Value v -> `Value v
                | `Declined reason -> declined reason)
            | Config.Verdict -> (
                match SsmtCad.solve ~report:note quantifiers f threshold with
                | `Sat -> `Res Qsat.SAT
                | `Unsat -> `Res Qsat.UNSAT
                | `Declined reason -> declined reason))
          else (
            (* Only the CAD elimination engine is part of this build: an
               integer draw, which it does not read, and the generator-based
               engine are answered [unknown], with the reason on stderr. *)
            Out_channel.output_string Out_channel.stderr
              (if Stdlib.( = ) theory Qsat.PLIA then
                 "note: this build answers stochastic problems over the reals \
                  only (the CAD elimination engine), and this problem draws an \
                  integer, so the answer is unknown\n"
               else
                 "note: this build has no generator-based stochastic solver; \
                  the CAD elimination engine (ssmt_engine Cad_elimination, the \
                  default) answers real problems, so the answer is unknown\n");
            Out_channel.flush Out_channel.stderr;
            `Unknown)
    in
    let solution =
      match res with
      | `Res SAT -> SMT.Problem.Sat [ (*ToDo*) ]
      | `Res UNSAT -> SMT.Problem.Unsat
      | `Unknown | `Value _ -> SMT.Problem.Unknown
    in
    (if print_sol then
       match res with
       | `Value v ->
           (* the exact probability, asked for instead of a verdict
              ([ssmt_report = Value]); there is no verdict to return *)
           print_endline ("value," ^ v)
       | _ ->
           print_endline @@ sprintf "%s" (SMT.Problem.str_of_solution solution));
    Ok solution

  (* [solve_qfl qfls]: each QFL problem's verdict by property-directed
     reachability for stochastic Horn clauses, printed one per line;
     refused unless [stochastic_horn] is set, and refused by name for a
     problem outside the fragment that procedure reads. *)
  let solve_qfl ?(print_sol = false) (qfls : QFL.Problem.t list) =
    if config.qfl_bounded_eval then
      solve_qfl_bounded ~print_sol qfls
    else if not config.stochastic_horn then
      Or_error.error_string
        "MuCyc answers -p qfl only with stochastic_horn or qfl_bounded_eval set (config \
         mucyc_stochastic_horn.json)"
    else
      let sols =
        List.map qfls ~f:(fun qfl ->
            StochasticHornSearch.solve_qfl ~stats:true
              ~cell:
                (match config.stochastic_horn_cell with
                | Config.Lazard_cell -> StochasticHornSearch.Lazard
                | Config.Full_cad_cell -> StochasticHornSearch.Full_cad)
              ~itp:
                (match config.stochastic_horn_interpolant with
                | Config.Strongest_interpolant -> StochasticHornSearch.Strongest
                | Config.Weakest_interpolant -> StochasticHornSearch.Weakest
                | Config.Strongest_dropped_interpolant ->
                    StochasticHornSearch.Strongest_dropped
                | Config.Cvc5_interpolant -> StochasticHornSearch.Cvc5
                | Config.Yices_interpolant -> StochasticHornSearch.Yices
                | Config.Farkas_interpolant -> StochasticHornSearch.Farkas
                | Config.Mathsat_interpolant -> StochasticHornSearch.Mathsat
                | Config.Portfolio_interpolant
                | Config.Portfolio_with_mathsat_interpolant ->
                    StochasticHornSearch.Strongest)
              ?portfolio_searches:
                (match config.stochastic_horn_interpolant with
                | Config.Portfolio_interpolant ->
                    Some StochasticHornSearch.[ [ Strongest ]; [ Weakest ] ]
                | Config.Portfolio_with_mathsat_interpolant ->
                    Some
                      StochasticHornSearch.
                        [ [ Strongest ]; [ Weakest ]; [ Mathsat; Strongest ] ]
                | _ -> None)
              ?portfolio_slice:config.stochastic_horn_portfolio_cpu_slice
              ~tighten:config.stochastic_horn_tighten
              ~simplify:config.stochastic_horn_simplify
              ~localise:config.stochastic_horn_localise
              ~zero_set:config.stochastic_horn_zero_set
              ~compose_calls_on:config.stochastic_horn_compose_calls
              ~strategy:config.stochastic_horn_strategy
              ~budget_strict_on:config.stochastic_horn_budget_strict
              ~budget_cap_on:config.stochastic_horn_budget_cap
              ~budget_uniform_on:config.stochastic_horn_budget_uniform
              ~budget_anchor_on:config.stochastic_horn_budget_anchor
              ~zero_step_k:config.stochastic_horn_zero_step
              ~zero_generalise_on:config.stochastic_horn_zero_generalise
              ~zero_induct_on:config.stochastic_horn_zero_induct
              ~zero_closed_on:config.stochastic_horn_zero_closed
              ~strongest_uncovered_on:config.stochastic_horn_strongest_uncovered
              ~closure_uncalled_on:config.stochastic_horn_closure_uncalled
              ~min_prefer_on:config.stochastic_horn_min_prefer
              ~cancel:config.stochastic_horn_cancel
              ~sat_attempt_work:config.stochastic_horn_sat_attempt_work
              ~nlsat_fixed_tactic:config.stochastic_horn_nlsat_fixed_tactic
              ~sat_smt_work:config.stochastic_horn_sat_smt_work
              ~budget_strict_late_on:config.stochastic_horn_budget_strict_late
              ~bracket:config.stochastic_horn_bracket
              ~nonpoly:config.stochastic_horn_nonpoly_bound
              ~nonpoly_parts:config.stochastic_horn_nonpoly_split
              ~candidates:config.stochastic_horn_lower_candidates
              ~candidates_scaled:config.stochastic_horn_candidates_allowance_scaled
              ~depth_turns:config.stochastic_horn_portfolio_depth_turns
              ~max_cells:config.stochastic_horn_reading_max_cells
              ~partial_cells_on:config.stochastic_horn_partial_cells
              ~reading_coords_on:config.stochastic_horn_reading_coords
              ~reading_coords_pairs_on:config.stochastic_horn_reading_coords_pairs
              ~cover_coords_pairs_on:config.stochastic_horn_cover_coords_pairs
              ~cover_by_models_on:config.stochastic_horn_cover_by_models
              ~cover_by_disjuncts_on:config.stochastic_horn_cover_by_disjuncts
              ~cover_coords_forms_on:config.stochastic_horn_cover_coords_forms
              ~cover_incremental_on:config.stochastic_horn_cover_incremental
              ~reading_by_models_on:config.stochastic_horn_reading_by_models
              ~reading_by_models_signs_on:config.stochastic_horn_reading_by_models_signs
              ~reading_by_models_min_polys_n:config.stochastic_horn_reading_by_models_min_polys
              ~integrate_coords_pairs_on:config.stochastic_horn_integrate_coords_pairs
              ~integrate_linear_cells_on:config.stochastic_horn_integrate_linear_cells
              ~coarsen_budget_n:config.stochastic_horn_coarsen_budget
              ~coarsen_ladder_n:config.stochastic_horn_coarsen_ladder
              ~coarsen_box_grid_n:config.stochastic_horn_coarsen_box_grid
              ~box_integrate_on:config.stochastic_horn_box_integrate
              ~query_lemma_on:config.stochastic_horn_query_lemma
              ~query_lemma_learnt_on:config.stochastic_horn_query_lemma_learnt
              ~cover_coords_pairs_skip_base_on:config.stochastic_horn_cover_coords_pairs_skip_base
              ~lower:config.stochastic_horn_lower
              ~lower_share:config.stochastic_horn_lower_share
              ?points:
                (if config.stochastic_horn_points then
                   Some
                     (StochasticHornPoints.solve
                        ~shape:config.stochastic_horn_points_shape_decline
                        ~max_points:config.stochastic_horn_points_max_points
                        ~max_updates:config.stochastic_horn_points_max_updates)
                 else None)
              ?template:
                (if config.stochastic_horn_template then
                   Some
                     (StochasticHornTemplate.generaliser
                        ~work_share:config.stochastic_horn_template_work_share
                        ~work_first:config.stochastic_horn_template_work_first
                        ~limit_ends:config.stochastic_horn_template_limit_ends
                        ~mixed:config.stochastic_horn_template_mixed
                        ~regions:config.stochastic_horn_template_regions
                        ~query_cut:config.stochastic_horn_template_query_cut
                        ~query_cut_negated:
                          config.stochastic_horn_template_query_cut_negated
                        ~query_box:config.stochastic_horn_template_query_box
                        ~sup_draws:config.stochastic_horn_template_sup_draws
                        ~region_ends:config.stochastic_horn_template_region_ends
                        ~exceed_check:config.stochastic_horn_template_check_exceed
                        ~max_pieces:config.stochastic_horn_template_max_pieces
                        ~rounds:config.stochastic_horn_template_rounds
                        ~lower:config.stochastic_horn_template_lower)
                 else None)
              ~constant_calls:config.stochastic_horn_tighten_calls
              ~callee_structure:config.stochastic_horn_tighten_callee_structure
              ~exact_requests:config.stochastic_horn_exact_requests
              ~water_level:
                (match config.stochastic_horn_budget with
                | Config.Proportional_budget -> false
                | Config.Water_level_budget -> true)
              ~weakest:
                (match config.stochastic_horn_weakest with
                | Config.Weakest_by_covering -> StochasticHornSearch.By_covering
                | Config.Weakest_by_reading -> StochasticHornSearch.By_reading
                | Config.Weakest_by_elimination ->
                    StochasticHornSearch.By_elimination)
              ~strongest:
                (match config.stochastic_horn_strongest with
                | Config.Strongest_by_covering ->
                    StochasticHornSearch.Strongest_by_covering
                | Config.Strongest_by_elimination ->
                    StochasticHornSearch.Strongest_by_elimination)
              ~linear:config.stochastic_horn_linear
              ~certificate:config.stochastic_horn_print_certificate
              ~max_depth:config.stochastic_horn_max_depth qfl)
      in
      if print_sol then
        print_endline
          (String.concat ~sep:", " (List.map sols ~f:QFL.Problem.str_of_solution));
      (* the certificates go to stderr after the verdicts are out on stdout,
         so a run stopped while one is being read keeps its answer *)
      if config.stochastic_horn_print_certificate then (
        Out_channel.flush stdout;
        StochasticHornSearch.print_certificates ());
      Ok sols

  let solve_raw = solve
  let solve_pcsp_raw = solve_pcsp
  let solve_smt_raw = solve_smt
  let solve_qfl_raw = solve_qfl

  let solve ?print_sol ?dtenv ?on_counterexample ?lemmas muclp =
    with_bv_eval_policy (fun () ->
        solve_raw ?print_sol ?dtenv ?on_counterexample ?lemmas muclp)

  let solve_pcsp ?print_sol ?lemmas pcsp =
    with_bv_eval_policy (fun () -> solve_pcsp_raw ?print_sol ?lemmas pcsp)

  let solve_smt ?print_sol ?threshold phi =
    with_bv_eval_policy (fun () -> solve_smt_raw ?print_sol ?threshold phi)

  let solve_qfl ?print_sol qfls =
    with_bv_eval_policy (fun () -> solve_qfl_raw ?print_sol qfls)

end
