(** The Houdini-style pre-pass of the PCSat validator: the candidate atoms per
    unknown ([Candidates]), the greatest fixed point of the clauses with an
    unknown in the head over them, its final check against every clause, and
    when the pre-pass runs against the CEGIS loop (before the first round, at
    a round boundary, or raced in a forked copy).

    A functor over the validator's clause checks ([V]): every question the
    fixed point asks is the validator's own, with its budgets and its guards
    against queries that may not return.  The state the two share while the
    pre-pass runs (its deadline, which kind of question is being asked, the
    countermodel judge) is [V.window], a value the validator creates and its
    checks read; this module sets and restores it around each question. *)

open Core
open Common.Ext
open Common.Util
open Common.Combinator
open PCSatCommon
open Ast
open Ast.LogicOld

(* The solver's check of a definition, installed by the PCSat solver
   ([houdini.definition_check_ms]): [check ~ms p] solves [p], a problem with
   no unknown, through the whole pipeline within [ms] milliseconds and
   returns [true] only when that solve answered [sat].  [None] outside the
   solver (the library cannot call the solver itself). *)
type definition_checker = ms:int -> PCSP.Problem.t -> bool

let definition_check_key : definition_checker option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let with_definition_check check f =
  let saved = Domain.DLS.get definition_check_key in
  Domain.DLS.set definition_check_key check;
  Exn.protect ~f ~finally:(fun () -> Domain.DLS.set definition_check_key saved)

let current_definition_check () = Domain.DLS.get definition_check_key

(* the validator's side of the pre-pass *)
module type ValidatorChecks = sig
  val window : Window.t
  (** the state shared with the clause checks while the pre-pass runs *)

  val id : int option

  module Debug : sig
    val print : ?id:int option -> string Lazy.t -> unit
  end

  val check_clause_nonparam :
    ?timeout:int option ->
    ?verdict_only:bool ->
    FunEnv.t ->
    Formula.t ->
    [ `Sat of PCSatCommon.ScalarDiversity.model
    | `Timeout
    | `Unknown of string
    | `Unsat ]
  (** whether a clause without parameters holds: [`Unsat] when its negation
      has no model, under the validator's budgets and guards *)

  val find_all_counterexamples :
    ?record:(ExClause.t -> TermSubst.t -> unit) ->
    ?stop:(unit -> bool) ->
    ?retry_undecided:
      (Formula.t ->
      [ `Sat of model | `Timeout | `Unknown of string | `Unsat ] ->
      [ `Sat of model | `Timeout | `Unknown of string | `Unsat ]) ->
    (Clause.t, 'a) Set.t ->
    FunEnv.t ->
    CandSol.t ->
    (ExClause.t * (ClauseGraph.vertex * bool) Set.Poly.t) Set.Poly.t
  (** the validator's check of a candidate against every clause *)

  val timeout_for : Formula.t -> int option
  val negation_asked : Formula.t -> Formula.t
  val cap_ms : int -> int
  val elapsed_since : Time_float.t -> float
  val binds_sequence_existentially : Formula.t -> bool
end

module Make
    (Cfg : ValidatorConfig.ConfigType)
    (APCSP : PCSP.Problem.ProblemType)
    (V : ValidatorChecks) =
struct
  open V

  (* the names the pre-pass is written in, not exported *)
  open struct
    module Config = ValidatorConfig
    module HoudiniCandidates = Candidates
    module HoudiniByModel = ByModel

    let config = Cfg.config
    let houdini_deadline = window.deadline
    let houdini_judged_drops = window.judged_drops
    let houdini_pending_judge = window.pending_judge
    let houdini_atom_model_drops = window.atom_model_drops
    let houdini_shared_body_proofs = window.shared_body_proofs
    let houdini_shared_body_refutations = window.shared_body_refutations
    let houdini_skip_weakened_once = window.skip_weakened_once
    let houdini_in_final = window.in_final
    let in_houdini_fixed_point = window.in_fixed_point
    let in_houdini_atom_question = window.in_atom_question
    let in_houdini_conjunction_question = window.in_conjunction_question
    let in_houdini_seq_instantiation = window.in_seq_instantiation
    let houdini_instr_pass = window.instr_pass
    let houdini_instr_clause = window.instr_clause
    let houdini_instr_premise = window.instr_premise
    let houdini_budget_spent () = Window.budget_spent window
    let houdini_budget_nearly_spent () = Window.budget_nearly_spent window
    let cap_timeout t = Window.cap_timeout window t
  end

  (* A Houdini-style first candidate (after Flanagan and Leino, "Houdini, an
     Annotation Assistant for ESC/Java", FME 2001) from the candidate atoms the
     input declared ([(set-info :candidates ...)]) and, with
     [houdini_extracted_qualifiers] or [houdini.candidates.defined_body_atoms], atoms the
     tool generates itself ([houdini_candidates]): each unknown starts as the
     conjunction of its candidate atoms (an unknown with none as [true]), and an
     atom is dropped while some clause, with the current conjunctions in its
     body, is not valid with that atom alone in its head.  The loop stops when a
     pass drops nothing; since every pass but the last drops an atom, it makes
     at most (atoms + 1) passes, each asking at most one question per remaining
     atom per (clause, head atom) pair.  Where the atoms come from does not
     matter to what follows: a generated atom is kept only as a declared one
     is, by the same questions.  A question the solver
     leaves undecided (budget, [unknown]) drops the atom, as a refutation would.
     With [houdini.budget_ms], this function runs under the pre-pass's one
     wall-clock budget ([with_houdini_deadline]; [houdini_outcome]'s final
     check shares it): candidate generation stops when it runs out, each
     question is given at most what is left of it, and once it is spent no
     question is asked and this function returns [None] -- every atom still
     unconfirmed would count as undecided and be dropped, which leaves nothing
     to try.

     The fixed point is inductive for the clauses with an unknown in the head;
     it is a solution only if the goal clauses hold as well, and that is not
     assumed: this function returns the fixed point unchecked, and
     [houdini_outcome] reports it as a solution only after its final check.
     That check asks every clause, or, under [houdini.final_check.goals_only]
     (the default), only the clauses with no unknown in the head: the others
     were proved for every atom held in the last pass, which changed nothing,
     unless that pass kept an undecided atom, and then every clause is asked.
     So the pre-pass cannot make an answer wrong as long as every proof the
     last pass relied on is a proof -- which is why a question proved valid
     is trusted only past the guards [check_sat] applies to its [unsat] --
     while a refutation, which only drops an atom, can cost an answer and
     never make one wrong.  What the pre-pass can do is answer early, hand the
     check's counterexamples on as ordinary examples, or cost the questions
     above and change nothing.
     [None] means there is nothing to try.

     Each question is the validator's own [check_clause_nonparam], with its
     budgets and its guards against queries that may not return.  Only problems
     whose unknowns are all of the ordinary kind are tried for a solution:
     [true] and a conjunction of atoms carry no certificate for a
     well-foundedness or a totality demand.  With [houdini.beside_other_kinds],
     a problem with unknowns of another kind is tried over its ordinary
     unknowns alone, when its clauses have the shape that field states, and
     the fixed point is kept as a strengthening of later candidates
     ([houdini_strengthening]), never reported as a solution. *)
  (* whether the pre-pass generates candidates of its own; a function,
     since a reconstruction pass run by the solver after this module is
     made can switch the reconstructed-function family on *)
  let houdini_generates () =
    Option.is_some config.houdini_extracted_qualifiers
    || config.houdini.candidates.defined_body_atoms > 0
    || config.houdini.candidates.rec_fun_apps > 0
    || PCSatCommon.RecFunReconstruct.current_qual_limit () > 0
    || config.houdini.candidates.frame_equations > 0
    || config.houdini.candidates.contract_memberships > 0
    || config.houdini.candidates.oriented_inequalities > 0
    || config.houdini.candidates.quantified_facts > 0
    || config.houdini.candidates.relation_inclusions > 0
    || config.houdini.candidates.guarded_inclusions > 0
    || config.houdini.candidates.exists_memberships > 0
    || config.houdini.candidates.exists_membership_pointwise > 0
    || config.houdini.candidates.guarded_frame_equations > 0
    || config.houdini.candidates.empty_guarded_frames > 0
    || config.houdini.candidates.length_sums > 0
    || config.houdini.candidates.last_element_equations > 0
    || config.houdini.candidates.affine_elements > 0
    || config.houdini.candidates.prefix_elements > 0
    || config.houdini.candidates.prefix_difference_elements > 0
    || config.houdini.candidates.three_term_equations > 0
    || config.houdini.candidates.guarded_orders > 0
    || config.houdini.candidates.shifted_elements > 0
    || config.houdini.candidates.affix_elements > 0
    || config.houdini.candidates.concat_equations > 0
    || config.houdini.candidates.goal_witnesses > 0
    || config.houdini.candidates.constructor_cases > 0
    || config.houdini.candidates.clause_conjuncts > 0
    || config.houdini.candidates.single_index_clauses > 0
    || config.houdini.candidates.parity_atoms > 0

  (* The atoms the pre-pass generates for each unknown, over [x1 ... xn] (the
     names every qualifier of an unknown is written over), before
     [HoudiniCandidates.merge] filters and caps them.  Computed when the
     pre-pass first asks and kept, from the problem this validator was built with and
     the process-global definitions the parser registered -- never from the
     synthesizer's state -- so it is the same whether or not the synthesizer
     has extracted its qualifiers by then (the pre-pass can run before the
     first synthesis).  A generator that raises gives no atom for that
     unknown.  [stop] is asked before each unknown, between its generators
     and inside the generators' loops; once it holds the generation is
     abandoned, [None] is returned and nothing is kept, so a later call
     starts again.  The extraction ([houdini_extracted_qualifiers]) is one
     call into the qualifier generator and is not interrupted inside.  The
     atoms are kept per class (the name of the switch that
     produced them), both polarities of each, for the census below; they live
     here and in the pre-pass's questions only, and never reach the
     synthesizer's qualifiers or the problem's declared atoms. *)
  (* whether the pre-pass runs in two rounds
     ([houdini.candidates.inclusions.second_round] with both inclusion counts positive) *)
  let houdini_two_rounds =
    (HoudiniConfig.Switch.inclusions_second_round config.houdini)
    && config.houdini.candidates.relation_inclusions > 0
    && config.houdini.quotas.inclusion > 0

  (* whether the round being run generates the inclusion family; [false] only
     inside round 1 of a two-round pre-pass, where the family is the empty
     list it is with [houdini.candidates.relation_inclusions = 0] *)
  let houdini_with_inclusions = ref true

  (* [Some (with_inclusions, m)]: the atoms generated, and whether [m] holds
     the inclusion family or has it empty *)
  let houdini_generated_cache = ref None

  (* the value of [houdini_late_tiers] the cached atoms were generated
     under: the extraction reads the input's candidate atoms (see
     [houdini_generated_atoms]), so the atoms of a run without (some of) the
     generated candidate atoms are not those of a run with them *)
  let houdini_generated_cache_late_tiers : int option ref = ref None (* global-ok: one validator instance's, as the cache *)

  (* [houdini.clause_conjuncts_run_second_pass]: whether the clause-conjunct
     run being made is its second pass, the one offered the reached-history
     atoms; and whether the generation found any such atom for an unknown
     whose own pointwise family is empty (so a second pass would differ) *)
  let houdini_cc_second_pass = ref false (* global-ok: set and reset around one run *)
  let houdini_cc_reached_available = ref false (* global-ok: one generation's finding, read by the raced copy that made it *)

  let houdini_inclusion_family ~stop args =
    HoudiniCandidates.inclusions ~stop ~limit:config.houdini.candidates.relation_inclusions
      ~skip_constructor_equations:
        (config.houdini.candidates.inclusions.skip_constructor_equations
        && config.houdini.candidates.frame_equations > 0)
      ~defs:(LogicOld.get_inlined_defs ()) args

  (* the ranges the input states for a bound integer variable
     ([HoudiniCandidates.range_guards]), read once from the input's own
     assertions and the problem's clauses; [[]] with
     [houdini.candidates.guarded_inclusions = 0], where nothing is read *)
  let houdini_range_guards =
    lazy
      (if config.houdini.candidates.guarded_inclusions <= 0 then []
       else
         HoudiniCandidates.range_guards ~limit:4
           (HoudiniCandidates.input_quantified_group ()
           @ Set.to_list (PCSP.Problem.old_formulas_of APCSP.problem)))

  let houdini_guarded_inclusion_family ~stop args =
    HoudiniCandidates.guarded_inclusions ~stop
      ~limit:config.houdini.candidates.guarded_inclusions
      ~skip_constructor_equations:
        (config.houdini.candidates.inclusions.skip_constructor_equations
        && config.houdini.candidates.frame_equations > 0)
      ~guards:(Lazy.force houdini_range_guards)
      ~defs:(LogicOld.get_inlined_defs ()) args

  (* the families generated only when the inclusions are wanted (round 2
     of a two-round pre-pass): the inclusions and the single-index clauses,
     whose hundreds of quantified atoms are hypotheses of every question
     and slowed inputs that round 1 answers from fewer candidates *)
  let is_inclusion_family name =
    String.equal name "inclusion" || String.equal name "guarded-inclusion"
    || String.equal name "single-index-clause"

  let houdini_print_family key args name atoms =
    if not (List.is_empty atoms) then
      Debug.print
      @@ lazy
           (sprintf "[houdini] %s over %s: %s (%d): %s"
              (Ident.name_of_tvar key)
              (String.concat_map_list ~sep:"," args
                 ~f:(fst >> Ident.name_of_tvar))
              name (List.length atoms)
              (String.concat_map_list ~sep:" | " atoms ~f:Formula.str_of))

  (* the parameters of [key] its loops pass on unchanged, for
     [houdini.candidates.quantified_facts_frame_only] ([[]] with the switch off) *)
  let houdini_frame_args key (args : sort_env_list) =
    if not config.houdini.candidates.quantified_facts_frame_only then []
    else
      let pos =
        HoudiniCandidates.frame_positions
          (Set.to_list (PCSP.Problem.clauses_of APCSP.problem))
          key
      in
      let frame = List.filteri args ~f:(fun i _ -> List.mem pos i ~equal:( = )) in
      Debug.print
      @@ lazy
           (sprintf "[houdini] %s: frame parameters %s" (Ident.name_of_tvar key)
              (String.concat_map_list ~sep:"," frame ~f:(fst >> Ident.name_of_tvar)));
      frame

  (* the family of pointwise existential memberships generated for the
     clause-conjunct restricted run alone
     ([houdini.clause_conjuncts_run_pointwise]) *)
  let cc_run_pointwise_family = "cc-run-pointwise"

  (* [Some k] while the pre-pass runs with only the first [k] tiers of the
     candidate atoms a caller generated from the input
     ([PCSP.Params.late_candidate_atoms], then
     [PCSP.Params.later_candidate_atoms]; [Some 0]: none of them): the runs of
     [houdini_outcome] before its last when there are some.  [None]: every
     tier *)
  let houdini_late_tiers : int option ref = ref None (* global-ok: one validator instance's, reset after its run *)

  (* whether the current run reads no generated atom at all *)
  let houdini_without_late_atoms () =
    match !houdini_late_tiers with Some 0 -> true | _ -> false

  (* the input's candidate atoms for [key] at [sorts] as the current run
     reads them: the generated ones only up to [houdini_late_tiers] *)
  let houdini_input_atoms_at params key sorts =
    PCSP.Params.candidate_atoms_upto ?upto:!houdini_late_tiers params key sorts

  (* the constants, closed datatype terms and open constructors of the
     problem's clauses, read once for the single-index clauses *)
  let houdini_single_index_vocab =
    lazy
      (HoudiniCandidates.single_index_vocabulary ~n:8
         (Set.to_list (PCSP.Problem.old_formulas_of APCSP.problem)))

  (* the single-index clauses of the unknown [key] over [args]
     ([houdini.candidates.single_index_clauses]; [[]] at [0], and [[]] for an
     unknown the input declares no candidate atom for, which is never
     offered them: see [houdini_candidates]; not building them there keeps
     its pre-pass exactly as with the family off, generation included) *)
  let houdini_single_index_family ~stop key args =
    let declared () =
      match
        houdini_input_atoms_at
          (PCSP.Problem.params_of APCSP.problem)
          key (List.map args ~f:snd)
      with
      | Some (_, _ :: _) -> true
      | _ -> false
    in
    if config.houdini.candidates.single_index_clauses <= 0 || not (declared ())
    then []
    else
      let consts, ground, open_conses =
        Lazy.force houdini_single_index_vocab
      in
      HoudiniCandidates.single_index_clauses ~stop
        ~limit:config.houdini.candidates.single_index_clauses ~consts ~ground
        ~open_conses args

  let houdini_generated_atoms ~stop =
    let want = !houdini_with_inclusions in
    if
      not
        (Option.equal Int.equal !houdini_generated_cache_late_tiers
           !houdini_late_tiers)
    then (
      houdini_generated_cache := None;
      houdini_generated_cache_late_tiers := !houdini_late_tiers);
    match !houdini_generated_cache with
    | Some (w, m) when Bool.equal w want -> Some m
    | Some (true, m) ->
        (* the inclusions held but not wanted: the family emptied *)
        Some
          (Map.Poly.map m ~f:(fun (args, fams) ->
               ( args,
                 List.map fams ~f:(fun (name, atoms) ->
                     if is_inclusion_family name then (name, [])
                     else (name, atoms)) )))
    | Some (false, m) -> (
        (* round 2 after round 1: only the inclusion family is generated, in
           its place among the families, so the atoms are those a one-round
           generation gives; a generator that raises gives no atom for that
           unknown, as it does there *)
        match
          Map.Poly.mapi m ~f:(fun ~key ~data:(args, fams) ->
              HoudiniCandidates.poll stop;
              if List.is_empty fams then (args, fams)
              else
                try
                  let inc = houdini_inclusion_family ~stop args in
                  houdini_print_family key args "inclusion" inc;
                  let ginc = houdini_guarded_inclusion_family ~stop args in
                  houdini_print_family key args "guarded-inclusion" ginc;
                  let sic = houdini_single_index_family ~stop key args in
                  if not (List.is_empty sic) then
                    Common.PhaseTime.event_here
                      "houdini-family-nonempty/single-index-clause";
                  (* an instrument, as in the one-round generation below *)
                  if not (List.is_empty ginc) then
                    Common.PhaseTime.event_here
                      "houdini-family-nonempty/guarded-inclusion";
                  ( args,
                    List.map fams ~f:(fun (name, atoms) ->
                        if String.equal name "inclusion" then (name, inc)
                        else if String.equal name "guarded-inclusion" then
                          (name, ginc)
                        else if String.equal name "single-index-clause" then
                          (name, sic)
                        else (name, atoms)) )
                with
                | HoudiniCandidates.Budget_spent as exn_ -> raise exn_
                | exn_ when not (Common.Timer.is_async exn_) ->
                    Debug.print
                    @@ lazy
                         (sprintf "[houdini] no generated atom for %s: %s"
                            (Ident.name_of_tvar key) (Exn.to_string exn_));
                    (args, []))
        with
        | m ->
            houdini_generated_cache := Some (true, m);
            Some m
        | exception HoudiniCandidates.Budget_spent ->
            Debug.print
            @@ lazy "[houdini] budget spent while generating candidates";
            None)
    | None -> (
       let poll = HoudiniCandidates.poll in
       let senv = PCSP.Problem.senv_of APCSP.problem in
       let args_of data =
         sort_env_list_of_sorts
         @@ List.map (Logic.Sort.args_of data) ~f:Logic.ExtTerm.to_old_sort
       in
       let extracted =
         match config.houdini_extracted_qualifiers with
         | None -> fun _ _ -> []
         | Some gcfg ->
             (* loaded here as well as by [instantiate_ext_files]: a validator
                config written inline ([Instance]) is not instantiated by the
                loader, so a nested [Filename] can still arrive here *)
             let gcfg =
               match
                 Or_error.(
                   Qualifier.Generator.Config.load_ext_file gcfg
                   >>= ExtFile.unwrap)
               with
               | Ok c -> c
               | Error e -> Error.raise e
             in
             (* The generator offers the input's candidate atoms as
                qualifiers, read through [PCSP.Params.candidate_atoms_at],
                which includes the atoms a caller generated from the input
                ([PCSP.Params.late_candidate_atoms] and its later tiers).
                In a run with only some tiers of those ([houdini_late_tiers])
                it is given the problem with the others removed, so that run
                is offered exactly the atoms of a problem that has only
                those tiers, as [houdini_outcome] states.
                Without this, a run "without the generated atoms" was offered
                them in both polarities through this family, and beside the
                cap on the generated atoms they displaced atoms the run makes
                with none: on a problem whose declared invariant was found in
                0.5 s with none, the first run's fixed point lost a declared
                atom, failed its final check, and went on to the second round
                (inclusions and hundreds of single-index clauses) for the
                whole budget. *)
             let module P = struct
               let problem =
                 match !houdini_late_tiers with
                 | None -> APCSP.problem
                 | Some k ->
                     let params = PCSP.Problem.params_of APCSP.problem in
                     PCSP.Problem.update_params APCSP.problem
                       {
                         params with
                         PCSP.Params.late_candidate_atoms =
                           (if k >= 1 then params.PCSP.Params.late_candidate_atoms
                            else Map.Poly.empty);
                         later_candidate_atoms =
                           List.take params.PCSP.Params.later_candidate_atoms
                             (k - 1);
                       }
             end in
             let module G =
               Qualifier.Generator.Make
                 (struct
                   let config = gcfg
                 end)
                 (P)
             in
             fun key args ->
               List.map ~f:snd @@ Set.to_list
               @@ G.generate (Ident.tvar_to_pvar key) args Set.Poly.empty
                    (Map.Poly.empty, ClauseGraph.create ())
                    0
       in
       let defined args =
         if config.houdini.candidates.defined_body_atoms <= 0 then []
         else
           Template.PredicateArrays.defined_body_quals
             ~limit:config.houdini.candidates.defined_body_atoms
             ~defs:(LogicOld.get_inlined_defs ()) args
       in
       (* the problem's clauses and the input's own assertions: a
          preprocessing step can remove a quantifier the input stated *)
       let sources =
         lazy
           [
             HoudiniCandidates.input_quantified_group ();
             Set.to_list (PCSP.Problem.old_formulas_of APCSP.problem);
           ]
       in
       (* the existentials of the input's assertions, then the problem's
          clauses (a preprocessing step may have rewritten a clause's
          existential, and the clauses may carry one the input wrote inside
          a definition) *)
       let witness_sources =
         lazy
           (HoudiniCandidates.input_existential_group ()
           @ Set.to_list (PCSP.Problem.old_formulas_of APCSP.problem))
       in
       (* the element sorts of the sequences the problem's clauses build by
          concatenation, read once *)
       let concatenated_sorts =
         lazy
           (HoudiniCandidates.concatenated_elem_sorts
              (Set.to_list (PCSP.Problem.old_formulas_of APCSP.problem)))
       in
       (* whether the problem's clauses take a remainder or a quotient by 2,
          read once: the parity family is offered only then *)
       let parity_seeded =
         lazy
           (HoudiniCandidates.mentions_parity
              (Set.to_list (PCSP.Problem.old_formulas_of APCSP.problem)))
       in
       (* one family at a time, [stop] asked before each *)
       let families key args =
         let open HoudiniCandidates in
         let quantified_split =
           lazy
             (if config.houdini.candidates.quantified_facts <= 0 then ([], [])
              else
                quantified_facts_split ~stop
                  ~alpha_dedup:
                    config.houdini.candidates.quantified_facts_alpha_dedup
                  ~closed_beside:
                    config.houdini.candidates.quantified_facts_closed_beside
                  ~limit:config.houdini.candidates.quantified_facts
                  ~frame:(houdini_frame_args key args)
                  ~sources:(Lazy.force sources) args)
         in
         List.map
           [
             ( "frame",
               fun () ->
                 frame_equations ~stop ~limit:config.houdini.candidates.frame_equations
                   args );
             ( "membership",
               fun () ->
                 memberships ~stop ~limit:config.houdini.candidates.contract_memberships
                   ~defs:(LogicOld.get_inlined_defs ()) args );
             ( "inequality",
               fun () ->
                 inequalities ~stop ~limit:config.houdini.candidates.oriented_inequalities
                   args );
             ( "quantified",
               fun () -> fst (Lazy.force quantified_split) );
             (* the closed atoms of the family and the open ones they
                displaced, offered outside its limit and every quota
                ([houdini.candidates.quantified_facts_closed_beside]); empty
                with the switch off *)
             ( "quantified-closed",
               fun () -> snd (Lazy.force quantified_split) );
             ( "inclusion",
                 fun () ->
                   if want then houdini_inclusion_family ~stop args else [] );
             ( "guarded-inclusion",
                 fun () ->
                   if want then houdini_guarded_inclusion_family ~stop args
                   else [] );
             ( "exists-membership",
               fun () ->
                 exists_memberships ~stop
                   ~array_pairs:config.houdini.candidates.array_pair_memberships
                   ~limit:config.houdini.candidates.exists_memberships args );
             ( "exists-membership-pointwise",
               fun () ->
                 exists_memberships ~stop ~pointwise_only:true
                   ~array_pairs:config.houdini.candidates.array_pair_memberships
                   ~limit:config.houdini.candidates.exists_membership_pointwise
                   args );
             (* the same facts at [houdini.clause_conjuncts_run_pointwise]'s
                limit, offered to the clause-conjunct restricted run alone
                ([houdini_candidates] removes the family everywhere else);
                empty with the switch off *)
             ( cc_run_pointwise_family,
               fun () ->
                 if
                   config.houdini.clause_conjuncts_run_frame_families
                   && config.houdini.clause_conjuncts_run_pointwise > 0
                 then (
                   let gen reached_history =
                     exists_memberships ~stop ~pointwise_only:true
                       ~reached_history
                       ~array_pairs:
                         config.houdini.candidates.array_pair_memberships
                       ~limit:config.houdini.clause_conjuncts_run_pointwise args
                   in
                   let atoms = gen false in
                   (* [houdini.clause_conjuncts_run_reached_history]: only
                      for an unknown the family gives nothing, so an unknown
                      it already serves is offered exactly what it was; with
                      [houdini.clause_conjuncts_run_second_pass] only in the
                      run's second pass, the first noting whether there is
                      any such atom *)
                   if
                     List.is_empty atoms
                     && config.houdini.clause_conjuncts_run_reached_history
                   then
                     if
                       config.houdini.clause_conjuncts_run_second_pass
                       && not !houdini_cc_second_pass
                     then (
                       if not (List.is_empty (gen true)) then
                         houdini_cc_reached_available := true;
                       [])
                     else
                       let atoms = gen true in
                       (* an instrument for the firing census *)
                       if not (List.is_empty atoms) then
                         Common.PhaseTime.event_here
                           "houdini-cc-run-reached-history-fired";
                       atoms
                   else atoms)
                 else [] );
             ( "guarded-frame",
               fun () ->
                 guarded_frame_equations ~stop
                   ~limit:config.houdini.candidates.guarded_frame_equations args );
             ( "empty-guarded-frame",
               fun () ->
                 empty_guarded_frames ~stop
                   ~limit:config.houdini.candidates.empty_guarded_frames args );
             ( "length_sum",
               fun () ->
                 length_sums ~stop ~limit:config.houdini.candidates.length_sums args );
             ( "last-element",
               fun () ->
                 last_element_equations ~stop
                   ~limit:config.houdini.candidates.last_element_equations args );
             ( "affine_element",
               fun () ->
                 affine_elements ~stop ~limit:config.houdini.candidates.affine_elements
                   args );
             ( "prefix-element",
               fun () ->
                 if config.houdini.candidates.prefix_elements <= 0 then []
                 else
                   prefix_elements ~stop ~limit:config.houdini.candidates.prefix_elements
                     ~consts:
                       (input_int_literals ~n:4)
                     args );
             ( "prefix-difference-element",
               fun () ->
                 if config.houdini.candidates.prefix_difference_elements <= 0
                 then []
                 else
                   prefix_difference_elements ~stop
                     ~limit:config.houdini.candidates.prefix_difference_elements
                     ~consts:(input_int_literals ~n:4) args );
             ( "three_term",
               fun () ->
                 three_term_equations ~stop
                   ~limit:config.houdini.candidates.three_term_equations args );
             ( "guarded_order",
               fun () ->
                 guarded_orders ~stop ~limit:config.houdini.candidates.guarded_orders args
             );
             (* the problem's own clauses decide the element sorts: only a
                sequence some clause builds by concatenation can be one
                sequence followed by another *)
             ( "shifted-element",
               fun () ->
                 if config.houdini.candidates.shifted_elements <= 0 then []
                 else
                   shifted_elements ~stop
                     ~limit:config.houdini.candidates.shifted_elements
                     ~elem_sorts:(Lazy.force concatenated_sorts) args );
             (* prefix and suffix relations between two reached sequences *)
             ( "affix-element",
               fun () ->
                 affix_elements ~stop
                   ~limit:config.houdini.candidates.affix_elements args );
             ( "concat-equation",
               fun () ->
                 if config.houdini.candidates.concat_equations <= 0 then []
                 else
                   concat_equations ~stop
                     ~limit:config.houdini.candidates.concat_equations
                     ~elem_sorts:(Lazy.force concatenated_sorts) args );
             (* the conjuncts of the existentials the input and the
                clauses state, at the unknown's reached terms *)
             ( "goal-witness",
               fun () ->
                 if config.houdini.candidates.goal_witnesses <= 0 then []
                 else
                   goal_witnesses ~stop
                     ~limit:config.houdini.candidates.goal_witnesses
                     ~sources:(Lazy.force witness_sources) args );
             (* inside the cases of a multi-constructor datatype, which the
                families above do not reach: the same scalar families over
                each opened view, at their own limits *)
             ( "constructor-case",
               fun () ->
                 let c = config.houdini.candidates in
                 (* [COAR_HOUDINI_CC_CENSUS] set (an instrument): with the
                    family off, its atoms are still built at the limit 24 and
                    the event [houdini-constructor-cases-would-offer] is
                    counted when there are any, so that a run under any
                    configuration says whether the family could act on its
                    input; nothing is offered *)
                 let census =
                   c.constructor_cases <= 0
                   && Option.is_some (Sys.getenv "COAR_HOUDINI_CC_CENSUS")
                 in
                 let atoms =
                   constructor_cases ~stop
                     ~limit:(if census then 24 else c.constructor_cases)
                     ~families:(fun view ->
                       [
                         frame_equations ~stop ~limit:c.frame_equations view;
                         inequalities ~stop ~limit:c.oriented_inequalities view;
                         length_sums ~stop ~limit:c.length_sums view;
                         affine_elements ~stop ~limit:c.affine_elements view;
                         three_term_equations ~stop ~limit:c.three_term_equations
                           view;
                         guarded_orders ~stop ~limit:c.guarded_orders view;
                         empty_guarded_frames ~stop ~limit:c.empty_guarded_frames
                           view;
                       ])
                     args
                 in
                 if census then (
                   if not (List.is_empty atoms) then
                     Common.PhaseTime.event_here
                       "houdini-constructor-cases-would-offer";
                   [])
                 else atoms );
             (* the quantified facts a clause states whole, at the clause's
                own application of the unknown where it has one *)
             ( "clause-conjunct",
               fun () ->
                 if config.houdini.candidates.clause_conjuncts <= 0 then []
                 else
                   match PCSP.Problem.clauses_of_opt APCSP.problem with
                   | None -> []
                   | Some clauses ->
                       clause_conjuncts ~stop
                         ~quantifier_free:config.houdini.clause_conjuncts_first
                         ~limit:config.houdini.candidates.clause_conjuncts
                         ~exi_senv:senv ~clauses:(Set.to_list clauses) key args
                       @
                       (* [candidates.head_premises]: the quantifier-free
                          premises of the clauses that derive the unknown *)
                       let hp =
                         head_premises ~stop
                           ~limit:config.houdini.candidates.head_premises
                           ~exi_senv:senv ~clauses:(Set.to_list clauses) key args
                       in
                       if not (List.is_empty hp) then
                         Common.PhaseTime.event_here
                           (sprintf "houdini-head-premises/offered-%d"
                              (List.length hp));
                       hp
             );
             (* clauses over the cells at one fresh index and the scalars,
                in the vocabulary of the problem's clauses *)
             ( "single-index-clause",
               fun () ->
                 if want then houdini_single_index_family ~stop key args else [] );
             ( "parity",
               fun () ->
                 if config.houdini.candidates.parity_atoms <= 0 then []
                 else
                   parity_atoms ~stop
                     ~limit:config.houdini.candidates.parity_atoms
                     ~seeded:(Lazy.force parity_seeded) args );
           ( "rec_fun_app",
               fun () ->
                 Template.PredicateArrays.rec_fun_app_quals
                   ~limit:config.houdini.candidates.rec_fun_apps
                   ~fenv:(LogicOld.get_fenv ()) args );
             (* the functions a reconstruction pass added (the solver's
                [recursive_functions.reconstruction]), as in the template *)
             ( "reconstructed_fun_app",
               fun () ->
                 let names =
                   Set.union
                     (Atomic.get PCSP.Problem.reconstructed_functions)
                     (Atomic.get PCSP.Problem.reconstruction_aliases)
                 in
                 if Set.is_empty names then []
                 else
                   Template.PredicateArrays.rec_fun_app_quals
                     ~bool_equalities:true
                     ~limit:
                       (PCSatCommon.RecFunReconstruct.current_qual_limit ())
                     ~fenv:
                       (Map.Poly.filter_keys (LogicOld.get_fenv ())
                          ~f:(Set.mem names))
                     args );
           ]
           ~f:(fun (name, gen) ->
             poll stop;
             let atoms = Common.PhaseTime.with_phase name gen in
             (* an instrument, deciding nothing: with the phase account on,
                one event per unknown a family builds at least one atom for,
                counted in the row [houdini-family-nonempty/<family>] (or
                printed at once in a forked copy, where the pre-pass usually
                runs), so a run says whether a family acted on its input at
                all *)
             if not (List.is_empty atoms) then
               Common.PhaseTime.event_here ("houdini-family-nonempty/" ^ name);
             (name, atoms))
       in
       match
       Map.Poly.mapi senv ~f:(fun ~key ~data ->
           poll stop;
           let args = args_of data in
           let atoms =
             try
               let ex =
                 Common.PhaseTime.with_phase "extracted" (fun () ->
                     extracted key args)
               in
               poll stop;
               let de =
                 Common.PhaseTime.with_phase "defined" (fun () -> defined args)
               in
               let fam = families key args in
               Debug.print
               @@ lazy
                    (sprintf
                       "[houdini] %s over %s: extracted (%d): %s; defined (%d): %s"
                       (Ident.name_of_tvar key)
                       (String.concat_map_list ~sep:"," args ~f:(fst >> Ident.name_of_tvar))
                       (List.length ex)
                       (String.concat_map_list ~sep:" | " ex ~f:Formula.str_of)
                       (List.length de)
                       (String.concat_map_list ~sep:" | " de ~f:Formula.str_of));
               List.iter fam ~f:(fun (name, atoms) ->
                   houdini_print_family key args name atoms);
               (* the generated families are offered as they are: each already
                  holds the orientations that matter (both orders of a
                  pair), and the negation of an equation or of a membership
                  is rarely an invariant, while every candidate costs its
                  questions *)
               ("extracted", HoudiniCandidates.both_polarities ex)
               :: ("defined", HoudiniCandidates.both_polarities de)
               :: fam
             with
             | HoudiniCandidates.Budget_spent as exn_ -> raise exn_
             | exn_ when not (Common.Timer.is_async exn_) ->
               Debug.print
               @@ lazy
                    (sprintf "[houdini] no generated atom for %s: %s"
                       (Ident.name_of_tvar key) (Exn.to_string exn_));
               []
           in
           (args, atoms))
       with
       | m ->
           houdini_generated_cache := Some (want, m);
           Some m
       | exception HoudiniCandidates.Budget_spent ->
           Debug.print
           @@ lazy "[houdini] budget spent while generating candidates";
           None)

  (* the datatypes the problem's own clauses use, which a generated atom must
     agree with; empty (no check) if the clauses themselves do not agree *)
  let houdini_problem_dtenv =
    lazy
      (try
         DTEnv.of_formula @@ Formula.and_of @@ Set.to_list
         @@ PCSP.Problem.old_formulas_of APCSP.problem
       with exn_ when not (Common.Timer.is_async exn_) -> Map.Poly.empty)

  (* the candidate atoms of each unknown: the declared ones, and with
     generation on, the generated ones renamed onto the declared parameters
     (onto [x1 ... xn] when nothing is declared) and merged with them; none at
     all when [stop] ended the generation *)
  (* With COAR_HOUDINI_FAMILY_LOG set in the environment, the pre-pass says
     on stderr, per candidate atom, which generating family offered it and
     how it left the fixed point (or that it stayed), one line each:
       houdini-family: <event> <unknown> <family> pass=<i> clause=<j> rank=<k> pid=<p>
     where <event> is [offered], [model-drop] (a countermodel of a
     conjunction question judged it false; <k> is that countermodel's rank
     among those of the same unknown and clause in the pass, 1 the first;
     <p> is the process, which tells a raced copy's run from another's),
     [atom-refuted], [atom-undecided], [unasked] (budget spent or clause
     stalled) or [kept].  An instrument: it decides nothing.  The family is
     looked up by the atom's printed form after the renaming onto the
     declared parameters; an atom the merge rewrote is [unknown].  With the
     variable set to [atoms], each line also ends with [atom=<printed
     atom>], and in the first pass each clause is introduced by one line
       houdini-clause: clause=<j> head=<unknowns> body=<unknowns>
     naming the unknowns of its head and of its body, so that the clause an
     atom was refuted at can be read off. *)
  let houdini_family_log =
    Stdlib.(Sys.getenv_opt "COAR_HOUDINI_FAMILY_LOG" <> None)

  let houdini_family_log_atoms =
    Stdlib.(Sys.getenv_opt "COAR_HOUDINI_FAMILY_LOG" = Some "atoms")

  let houdini_family_of : (string, string) Hashtbl.t = Hashtbl.create (module String)

  let houdini_family_key p a = Ident.name_of_tvar p ^ "|" ^ Formula.str_of a

  let houdini_family_event ?(pass = 0) ?(clause = 0) ?(rank = 0) event p a =
    if houdini_family_log then (
      let fam =
        Option.value ~default:"unknown"
          (Hashtbl.find houdini_family_of (houdini_family_key p a))
      in
      Out_channel.output_string stderr
        (sprintf "houdini-family: %s %s %s pass=%d clause=%d rank=%d pid=%d%s\n"
           event (Ident.name_of_tvar p) fam pass clause rank
           (Common.ForkGuard.self_pid ())
           (if houdini_family_log_atoms then " atom=" ^ Formula.str_of a
            else ""));
      Out_channel.flush stderr)

  (* set while the pre-pass runs over the declared atoms alone
     ([houdini.declared_first]) *)
  let houdini_declared_only = ref false

  (* set while the pre-pass runs over the declared atoms and the
     clause-conjunct family alone ([houdini.clause_conjuncts_first]) *)
  let houdini_clause_conjuncts_only = ref false (* global-ok: one validator instance's, reset after its run *)

  (* set while the pre-pass runs over the goal-witness instances and the
     declared atoms alone ([houdini.goal_witnesses_first]) *)
  let houdini_goal_witness_only = ref false (* global-ok: one validator instance's, reset after its run *)

  (* set while the pre-pass runs over the declared atoms and the frame,
     membership and pointwise-membership families alone
     ([houdini.loop_history_first]) *)
  let houdini_loop_history_only = ref false (* global-ok: one validator instance's, reset after its run *)

  (* with [houdini.loop_history_one_at_a_time]: the position of the one
     pointwise atom a loop-history run keeps, and the largest number of such
     atoms an unknown had in the last run (how many runs there are to make) *)
  let houdini_pointwise_index : int option ref = ref None (* global-ok: one validator instance's, reset after its runs *)
  let houdini_pointwise_count = ref 0 (* global-ok: one validator instance's, reset before its runs *)

  (* set by the per-atom loop, for the atom question being asked, when
     [houdini.restricted_keep_undecided_forall_exists] would keep that atom
     undecided: the goal-witness restricted run is going on and the atom has
     an existential under a universal *)
  let houdini_keep_atom_undecided = ref false (* global-ok: one validator instance's, set and reset around each atom question *)

  (* set by an atom question that [houdini_keep_atom_undecided] kept
     although it was undecided, and read right after it *)
  let houdini_kept_undecided_last = ref false (* global-ok: one validator instance's, reset before each atom question *)

  (* the atoms the current fixed point computation kept undecided through
     [houdini.restricted_keep_undecided_forall_exists], by physical identity
     (an atom stays the same value from pass to pass); and, when the fixed
     point holds some of them, that fixed point without them, which the
     definition check tries first *)
  let houdini_kept_undecided_atoms : (Ident.tvar * Formula.t) list ref = ref [] (* global-ok: one validator instance's, reset at each fixed point computation *)

  let houdini_reduced_candidate : CandSol.t option ref = ref None (* global-ok: one validator instance's, reset at each fixed point computation *)

  (* set when a question of the current pass of the fixed point was left
     undecided and answered "holds" all the same, because the run keeps
     undecided atoms ([houdini.restricted_keep_undecided] in the
     clause-conjunct run, [restricted_keep_undecided_forall_exists] /
     [_exists] in the goal-witness run); reset at the start of every pass,
     so after the fixed point it says whether the pass that changed nothing
     held an atom it never proved.  [houdini.final_check.goals_only] is sound
     only when it is false: the goals-only final check skips every clause
     with an unknown in its head on the ground that the last pass proved each
     of its head questions *)
  let houdini_pass_kept_undecided = ref false (* global-ok: one validator instance's, reset at each pass of a fixed point computation *)

  (* [houdini.final_check.redo_dropping_kept]: set while a round computes its
     fixed point again after the kept one failed its checks; no atom is then
     kept undecided (plain Houdini), and the clause-conjunct run's questions
     are not capped by [clause_conjuncts_question_ms], whose refutation-only
     window serves only a run that keeps what it cannot refute *)
  let houdini_redo_dropping = ref false (* global-ok: one validator instance's, set and reset around one fixed point computation *)

  (* the number of existentially bound variables under a universal in
     [phi], read through negations without flipping them: a shape, not a
     polarity-aware count *)
  let exists_under_forall phi =
    let rec go under phi =
      match phi with
      | Formula.Bind (Formula.Forall, _, body, _) -> go true body
      | Formula.Bind (Formula.Exists, bs, body, _) ->
          (if under then List.length bs else 0) + go under body
      | Formula.Bind (_, _, body, _) -> go under body
      | Formula.UnaryOp (_, phi, _) -> go under phi
      | Formula.BinaryOp (_, p1, p2, _) -> go under p1 + go under p2
      | Formula.LetFormula (_, _, _, phi, _) -> go under phi
      | _ -> 0
    in
    go false phi

  (* whether [phi] binds a variable existentially anywhere, read through
     negations without flipping them: a shape, as [exists_under_forall] *)
  let has_exists phi =
    let rec go phi =
      match phi with
      | Formula.Bind (Formula.Exists, _, _, _) -> true
      | Formula.Bind (_, _, body, _) -> go body
      | Formula.UnaryOp (_, phi, _) -> go phi
      | Formula.BinaryOp (_, p1, p2, _) -> go p1 || go p2
      | Formula.LetFormula (_, _, _, phi, _) -> go phi
      | _ -> false
    in
    go phi

  (* whether a restricted run (goal witnesses, clause conjuncts or the loop
     history) is going on *)
  let houdini_restricted () =
    !houdini_goal_witness_only || !houdini_clause_conjuncts_only
    || !houdini_loop_history_only

  (* which run of the pre-pass this process is in: [cc] the clause-conjunct
     run ([cc2] its second pass), [gw] the goal-witness run, [lh] the
     loop-history run, [full] the pre-pass proper; for instruments, since
     the raced runs are forked copies whose lines share one stream *)
  let houdini_run_label () =
    if !houdini_clause_conjuncts_only then
      if !houdini_cc_second_pass then "cc2" else "cc"
    else if !houdini_goal_witness_only then "gw"
    else if !houdini_loop_history_only then "lh"
    else "full"

  let houdini_candidates ?(stop = fun () -> false) senv params =
    let generates = houdini_generates () && not !houdini_declared_only in
    match
      if generates then houdini_generated_atoms ~stop
      else Some Map.Poly.empty
    with
    | None -> Map.Poly.empty
    | Some generated_atoms ->
    Map.Poly.filter_mapi senv ~f:(fun ~key ~data ->
        let sorts =
          List.map (Logic.Sort.args_of data) ~f:Logic.ExtTerm.to_old_sort
        in
        let declared = houdini_input_atoms_at params key sorts in
        (* a declared atom over an argument a reducer erased (or under a
           signature nothing recorded) is not read: said here rather than
           dropped silently *)
        (match PCSP.Params.candidate_atoms_unread_at params key sorts with
        | [] -> ()
        | unread ->
            Debug.print
            @@ lazy
                 (sprintf "[houdini] %s: %d declared atom(s) not readable: %s"
                    (Ident.name_of_tvar key) (List.length unread)
                    (String.concat_map_list ~sep:" | " unread ~f:Formula.str_of)));
        if not generates then declared
        else
          let args, generated =
            Map.Poly.find_exn generated_atoms key
          in
          let xs, decl =
            match declared with Some e -> e | None -> (args, [])
          in
          (* the single-index clauses strengthen a declared invariant: an
             unknown the input declares no atom for is not offered them, so
             the pre-pass of an undeclared unknown asks exactly what it asks
             with the family off. Without this gate the family's round ran in
             process beside MuVal's domains on false invariance controls,
             where the pre-pass cannot succeed, for the whole run and took a
             refutation CEGIS gave in 2 s *)
          let generated =
            if List.is_empty decl then
              List.filter generated
                ~f:(fst >> String.equal "single-index-clause" >> not)
            else generated
          in
          let sub =
            Map.Poly.of_alist_exn
            @@ List.map2_exn args xs ~f:(fun (y, _) (x, s) ->
                (y, Term.mk_var x s))
          in
          let generated =
            if !houdini_clause_conjuncts_only then (
              (* [houdini.clause_conjuncts_run_frame_families]: the frame
                 atoms and one pointwise family are admitted beside the
                 clause conjuncts, as a declared atom of the same text would
                 be *)
              let cc = config.houdini.clause_conjuncts_run_frame_families in
              let pointwise =
                if config.houdini.clause_conjuncts_run_pointwise > 0 then
                  cc_run_pointwise_family
                else "exists-membership-pointwise"
              in
              let generated =
                List.filter generated ~f:(fun (name, _) ->
                    String.equal name "clause-conjunct"
                    || cc
                       && (String.equal name "frame"
                          || String.equal name pointwise))
              in
              (if cc then
                 let n =
                   List.sum (module Int) generated ~f:(fun (name, atoms) ->
                       if String.equal name "clause-conjunct" then 0
                       else List.length atoms)
                 in
                 (* an instrument: with the switch on, the run says whether
                    it took any such atom, so that a run cut before this
                    point is told from one where the switch had nothing to
                    offer *)
                 Common.PhaseTime.event_here
                   (if n > 0 then "houdini-cc-run-frame-families-offered"
                    else "houdini-cc-run-frame-families-none"));
              generated)
            else
              (* the run's own pointwise family is offered nowhere else *)
              let generated =
                List.filter generated
                  ~f:(fst >> String.equal cc_run_pointwise_family >> not)
              in
              if config.houdini.clause_conjuncts_restricted_only then
                (* [houdini.clause_conjuncts_restricted_only]: outside the
                   restricted run the family offers nothing *)
                List.filter generated
                  ~f:(fst >> String.equal "clause-conjunct" >> not)
              else generated
          in
          let generated =
            Common.PhaseTime.with_phase "rename" @@ fun () ->
            List.map generated ~f:(fun (name, atoms) ->
                (name, List.map atoms ~f:(Formula.subst sub)))
          in
          let generated =
            if !houdini_goal_witness_only then
              List.filter generated ~f:(fun (name, _) ->
                  String.equal name "goal-witness"
                  || config.houdini.goal_witness_run_frame_families
                     && List.mem
                          [ "frame"; "membership"; "exists-membership";
                            "exists-membership-pointwise" ]
                          name ~equal:String.equal)
            else if !houdini_loop_history_only then
              List.filter_map generated ~f:(fun (name, atoms) ->
                  match !houdini_pointwise_index with
                  | Some i when String.equal name "exists-membership-pointwise" ->
                      houdini_pointwise_count :=
                        Int.max !houdini_pointwise_count (List.length atoms);
                      Some (name, Option.to_list (List.nth atoms i))
                  | Some _
                    when List.mem [ "frame"; "membership"; "goal-witness" ] name
                           ~equal:String.equal ->
                      Some (name, atoms)
                  | None
                    when List.mem
                           [ "frame"; "membership"; "exists-membership-pointwise" ]
                           name ~equal:String.equal ->
                      Some (name, atoms)
                  | _ -> None)
            else generated
          in
          let atoms =
            Common.PhaseTime.with_phase "merge" @@ fun () ->
            let exists_mems, generated' =
              List.partition_tf generated
                ~f:(fst >> String.equal "exists-membership")
            in
            let guarded_frames, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "guarded-frame")
            in
            let empty_guarded, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "empty-guarded-frame")
            in
            let prefix_elems, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "prefix-element")
            in
            let last_elems, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "last-element")
            in
            let shifted_elems, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "shifted-element")
            in
            let affix_elems, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "affix-element")
            in
            let concat_eqs, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "concat-equation")
            in
            let goal_wits, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "goal-witness")
            in
            let prefix_diff_elems, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "prefix-difference-element")
            in
            let constructor_cases, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "constructor-case")
            in
            let guarded_incls, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "guarded-inclusion")
            in
            let closed_quantified, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "quantified-closed")
            in
            let clause_conjs, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "clause-conjunct")
            in
            let single_index, generated' =
              List.partition_tf generated'
                ~f:(fst >> String.equal "single-index-clause")
            in
            let parity, generated' =
              List.partition_tf generated' ~f:(fst >> String.equal "parity")
            in
            let own_memberships, generated' =
              if config.houdini.quotas.membership > 0 then
                List.partition_tf generated'
                  ~f:(fst >> String.equal "membership")
              else ([], generated')
            in
            (* the inclusion and the affine element families go to their
               own quotas when they have one *)
            let inclusions, others =
              if config.houdini.quotas.inclusion > 0 then
                List.partition_tf generated' ~f:(fst >> String.equal "inclusion")
              else ([], generated')
            in
            let affine, others =
              if config.houdini.quotas.affine > 0 then
                List.partition_tf others
                  ~f:(fst >> String.equal "affine_element")
              else ([], others)
            in
            let counting, others =
              if config.houdini.quotas.counting > 0 then
                List.partition_tf others ~f:(fun (name, _) ->
                    List.mem [ "length_sum"; "three_term"; "guarded_order" ]
                      name ~equal:String.equal)
              else ([], others)
            in
            HoudiniCandidates.merge ~dtenv:(Lazy.force houdini_problem_dtenv)
              ~quota:config.houdini.quotas.quantified
              ~inclusion_quota:config.houdini.quotas.inclusion
              ~inclusions:(List.concat_map inclusions ~f:snd)
              ~own_quotas:
                [
                  ( List.concat_map exists_mems ~f:snd,
                    config.houdini.candidates.exists_memberships );
                  ( List.concat_map guarded_frames ~f:snd,
                    config.houdini.candidates.guarded_frame_equations );
                  ( List.concat_map empty_guarded ~f:snd,
                    config.houdini.candidates.empty_guarded_frames );
                  ( List.concat_map prefix_elems ~f:snd,
                    config.houdini.candidates.prefix_elements );
                  ( List.concat_map last_elems ~f:snd,
                    config.houdini.candidates.last_element_equations );
                  ( List.concat_map own_memberships ~f:snd,
                    config.houdini.quotas.membership );
                  ( List.concat_map shifted_elems ~f:snd,
                    config.houdini.candidates.shifted_elements );
                  ( List.concat_map guarded_incls ~f:snd,
                    config.houdini.candidates.guarded_inclusions );
                  ( List.concat_map constructor_cases ~f:snd,
                    Int.max_value );
                  (* last of the switched families, so that every atom the
                     families before them keep is kept with them off *)
                  ( List.concat_map affix_elems ~f:snd,
                    config.houdini.candidates.affix_elements );
                  ( List.concat_map concat_eqs ~f:snd,
                    config.houdini.candidates.concat_equations );
                  ( List.concat_map goal_wits ~f:snd,
                    config.houdini.candidates.goal_witnesses );
                  ( List.concat_map prefix_diff_elems ~f:snd,
                    config.houdini.candidates.prefix_difference_elements );
                  (* every one of them, last: they are the atoms the
                     quantified family's limit and quota would have kept or
                     cut in their place, so the list holds every atom it
                     held without the switch.  That needs the families on
                     own quotas before this one to build no closed atom
                     (their deduplication no longer sees the closed ones):
                     each builds its atoms over the terms the unknown
                     reaches, which mention a parameter *)
                  ( List.concat_map closed_quantified ~f:snd,
                    Int.max_value );
                  (* after every other family, so that each atom they keep
                     is kept with this one off *)
                  ( List.concat_map clause_conjs ~f:snd,
                    config.houdini.candidates.clause_conjuncts );
                  (* after the clause conjuncts, for the same reason *)
                  ( List.concat_map single_index ~f:snd,
                    config.houdini.candidates.single_index_clauses );
                  (* after the single-index clauses, for the same reason *)
                  ( List.concat_map parity ~f:snd,
                    config.houdini.candidates.parity_atoms );
                ]
              ~affine_quota:config.houdini.quotas.affine
              ~affine:(List.concat_map affine ~f:snd)
              ~counting_quota:config.houdini.quotas.counting
              ~counting:(List.concat_map counting ~f:snd)
              ~cap:config.houdini.quotas.candidates
              ~params:xs ~declared:decl
              ~generated:(List.concat_map others ~f:snd) ()
          in
          if houdini_family_log then (
            List.iter decl ~f:(fun a ->
                Hashtbl.set houdini_family_of ~key:(houdini_family_key key a)
                  ~data:"declared");
            List.iter generated ~f:(fun (name, fatoms) ->
                List.iter fatoms ~f:(fun a ->
                    ignore
                      (Hashtbl.add houdini_family_of
                         ~key:(houdini_family_key key a) ~data:name
                        : [ `Ok | `Duplicate ])));
            List.iter atoms ~f:(fun a -> houdini_family_event "offered" key a));
          (* [houdini.candidates.drop_premise_atoms]: a generated atom every clause
             applying the unknown already has as a premise is left out.
             Leaving one in is never wrong (dropping is only a saving), so a
             problem that is not in clausal form, whose clauses cannot be
             read, keeps every atom *)
          let atoms =
            match PCSP.Problem.clauses_of_opt APCSP.problem with
            | Some clauses when config.houdini.candidates.drop_premise_atoms ->
              let redundant =
                HoudiniCandidates.premise_redundant (Set.to_list clauses) key xs
              in
              let kept, dropped =
                List.partition_tf atoms ~f:(fun a ->
                    List.mem decl a ~equal:phys_equal || not (redundant a))
              in
              Debug.print
              @@ lazy
                   (sprintf "[houdini] %s: %d atom(s) already premises: %s"
                      (Ident.name_of_tvar key) (List.length dropped)
                      (String.concat_map_list ~sep:" | " dropped
                         ~f:Formula.str_of));
              kept
            | _ -> atoms
          in
          (* the census: for each declared atom, which classes generate it
             too (compared in normal form, an equation either way round) *)
          Debug.print
          @@ lazy
               (let keys =
                  List.map generated ~f:(fun (name, atoms) ->
                      ( name,
                        Set.Poly.of_list
                        @@ List.concat_map atoms
                             ~f:HoudiniCandidates.census_keys ))
                in
                String.concat_map_list ~sep:"\n" decl ~f:(fun d ->
                    let dk = HoudiniCandidates.census_keys d in
                    sprintf "[houdini census] %s: %s <- %s"
                      (Ident.name_of_tvar key) (Formula.str_of d)
                      (match
                         List.filter_map keys ~f:(fun (name, ks) ->
                             if List.exists dk ~f:(Set.mem ks) then Some name
                             else None)
                       with
                      | [] -> "none"
                      | ns -> String.concat ~sep:"," ns)));
          Debug.print
          @@ lazy
               (sprintf "[houdini] %s: %d declared, %d of %d generated kept"
                  (Ident.name_of_tvar key) (List.length decl)
                  (List.length atoms - List.length decl)
                  (List.sum (module Int) generated ~f:(snd >> List.length)));
          if List.is_empty atoms then None else Some (xs, atoms))

  (* how many questions the last pre-pass asked, and whether its budget ran
     out; read by the tests *)
  let houdini_last_questions = ref 0
  let houdini_last_spent = ref false

  (* whether the last fixed point ran inside a pre-pass window
     ([houdini_deadline] set), read by the tests *)
  let houdini_last_windowed = ref false

  (* how many atoms the last pre-pass dropped without asking, after a question
     about the same clause ran out of its budget in the same pass
     ([houdini.questions.skip_clause_after_timeout]); read by the tests *)
  let houdini_last_skipped = ref 0
  (* every question the pre-pass asks, newest first, as (unknown, candidate
     atom); never cleared here, read and cleared by the tests *)
  let houdini_question_log : (Ident.tvar * Formula.t) list ref = ref []

  (* how many rounds the last pre-pass ran; read by the tests *)
  let houdini_last_rounds = ref 0

  (* [houdini.beside_other_kinds]: set by [houdini_fixed_point] when the
     current computation runs over the ordinary unknowns of a problem that
     also has unknowns of another kind; its fixed point is then a
     strengthening, never a solution, and [houdini_round] skips the final
     check *)
  let houdini_partial_run = ref false (* global-ok: one validator instance's, set at each fixed point computation *)

  (* the strengthening found so far: for each ordinary unknown, a closed
     lambda [I_p] such that [body[I] => head[I]] holds for every clause with
     an ordinary head (a conjunction of such fixed points is one too, so a
     later one is conjoined with an earlier one).  Every candidate validated
     after it is set is conjoined with it ([strengthen_candidate]) *)
  let houdini_strengthening : (Ident.tvar, Logic.term) Map.Poly.t ref =
    ref Map.Poly.empty (* global-ok: one validator instance's, set once per solve by the pre-pass *)

  (* [cand] with each ordinary unknown's definition conjoined with its
     strengthening: [p := \xs. s_p(xs) /\ I_p(xs)] for every [p] that has one,
     the other bindings unchanged.  [I_p] is closed; [s_p] may mention the
     candidate's parameters, so the names [xs] are chosen outside them (a
     prime added to the prefix until no [x<i>] is a parameter), and both
     lambdas are applied to them by capture-avoiding beta reduction.  No
     fresh-name counter is drawn, so the run's other names are unchanged. *)
  let strengthen_candidate ((params, binds) : CandSol.t) : CandSol.t =
    if Map.Poly.is_empty !houdini_strengthening then (params, binds)
    else
      ( params,
        Set.Poly.map binds ~f:(fun (((p, sort), term) as b) ->
            match Map.Poly.find !houdini_strengthening p with
            | None -> b
            | Some inv ->
                let args = Logic.Sort.args_of sort in
                let rec prefix pre =
                  if
                    List.existsi args ~f:(fun i _ ->
                        Map.Poly.mem params
                          (Ident.Tvar (sprintf "%s%d" pre (i + 1))))
                  then prefix (pre ^ "'")
                  else pre
                in
                let pre = prefix "x" in
                let xs =
                  List.mapi args ~f:(fun i s ->
                      (Ident.Tvar (sprintf "%s%d" pre (i + 1)), s))
                in
                let app t =
                  Logic.Term.beta_reduction
                    (Logic.Term.mk_apps t
                       (List.map xs ~f:(fst >> Logic.Term.mk_var)))
                in
                ( (p, sort),
                  Logic.Term.mk_lambda xs
                    (Logic.BoolTerm.and_of [ app term; app inv ]) )) )

  (* [f ()] with the pre-pass's deadline set to [houdini.budget_ms] from now
     and restored afterwards, on a raise too; an enclosing call's deadline is
     kept, so the fixed point run by [houdini_outcome] shares its budget *)
  let with_houdini_deadline ?(budget_ms = config.houdini.budget_ms) f =
    match (budget_ms, !houdini_deadline) with
    | None, _ | Some _, Some _ -> f ()
    | Some ms, None ->
        houdini_deadline :=
          Some (Time_ns.add (Common.Clock.now_ns ()) (Time_ns.Span.of_int_ms ms));
        Exn.protect ~f ~finally:(fun () -> houdini_deadline := None)

  (* [budget_ms] is the caller's budget, passed on rather than re-read from
     [houdini.budget_ms]: [with_houdini_deadline] sets no deadline for
     [None], so a fixed point reached through an unbounded caller (the raced
     copy under [houdini.schedule.budget]) must not fall back to the
     sequential default here -- doing so cut that copy at 30 s while it
     reported itself unbounded. *)
  (* [houdini.restricted_question_ms]: inside the restricted run of
     [houdini.goal_witnesses_first], [f ()] -- one question of the fixed
     point -- with the pre-pass's deadline narrowed to at most this many
     milliseconds from now and restored afterwards (on a raise too), so
     every solver call on the question's routes (the weakened question, the
     killed copy, the sequence-axiom fallback) is given at most what is left
     of that window, as each is given what is left of the pre-pass's budget.
     A question cut short is undecided and its atom dropped, as one that ran
     out of the budget is; the fixed point is still checked before it is
     reported, so the narrowing can lose an answer and never make one wrong.
     Without a deadline (none set for the pre-pass) [f ()] as it is. *)
  let within_restricted_question_ms f =
    match (config.houdini.restricted_question_ms, !houdini_deadline) with
    | Some ms, Some saved when !houdini_goal_witness_only ->
        let mine =
          Time_ns.add (Common.Clock.now_ns ()) (Time_ns.Span.of_int_ms ms)
        in
        houdini_deadline :=
          Some (if Time_ns.( < ) saved mine then saved else mine);
        Exn.protect ~f ~finally:(fun () -> houdini_deadline := Some saved)
    | _ -> (
        (* [houdini.clause_conjuncts_question_ms]: in the clause-conjunct run
           that keeps undecided atoms, the question's deadline narrowed to the
           cap (set for it when the run has none), and the window told that
           only a refutation is read ([Window.refutation_only]); both
           restored after the question *)
        match config.houdini.clause_conjuncts_question_ms with
        | Some ms
          when !houdini_clause_conjuncts_only
               && config.houdini.restricted_keep_undecided
               && not !houdini_redo_dropping ->
            let saved = !houdini_deadline in
            let saved_only = !(window.refutation_only) in
            let mine =
              Time_ns.add (Common.Clock.now_ns ()) (Time_ns.Span.of_int_ms ms)
            in
            houdini_deadline :=
              Some
                (match saved with
                | Some d when Time_ns.( < ) d mine -> d
                | _ -> mine);
            window.refutation_only := true;
            Common.PhaseTime.event_here
              (sprintf "houdini-cc-question-capped/%s"
                 (if !(window.in_atom_question) then "atom"
                  else if !(window.in_conjunction_question) then "conjunction"
                  else "other"));
            Exn.protect ~f ~finally:(fun () ->
                houdini_deadline := saved;
                window.refutation_only := saved_only)
        | _ -> f ())

  let houdini_fixed_point ?(budget_ms = config.houdini.budget_ms) fenv clauses
      : CandSol.t option =
    with_houdini_deadline ~budget_ms @@ fun () ->
    let saved_in_fixed_point = !in_houdini_fixed_point in
    in_houdini_fixed_point := true;
    (fun f ->
      Exn.protect ~f ~finally:(fun () ->
          in_houdini_fixed_point := saved_in_fixed_point))
    @@ fun () ->
    let started = Common.Clock.now_ns () in
    let spent = ref false in
    let out_of_budget () =
      if houdini_budget_spent () then spent := true;
      !spent
    in
    houdini_kept_undecided_atoms := [];
    houdini_pass_kept_undecided := false;
    houdini_reduced_candidate := None;
    houdini_last_questions := 0;
    houdini_last_spent := false;
    houdini_last_windowed := Option.is_some !houdini_deadline;
    houdini_last_skipped := 0;
    let problem = APCSP.problem in
    let senv = PCSP.Problem.senv_of problem in
    let params = PCSP.Problem.params_of problem in
    let kind_map = PCSP.Problem.kind_map_of problem in
    let is_ordinary key =
      match Map.Poly.find kind_map key with
      | Some Kind.Ord | None -> true
      | Some _ -> false
    in
    let all_ordinary = Map.Poly.for_alli senv ~f:(fun ~key ~data:_ -> is_ordinary key) in
    (* [houdini.beside_other_kinds]: the shape under which a fixed point over
       the ordinary unknowns alone strengthens every solution (see that
       field): at most one head atom per clause, and no unknown of another
       kind in a body.  Decided from the clauses before any question. *)
    let partial =
      (not all_ordinary) && config.houdini.beside_other_kinds
      && Set.for_all clauses ~f:(fun ((_, ps, ns, _) : Clause.t) ->
             Set.length ps <= 1
             && Set.for_all ns ~f:(fun a ->
                    is_ordinary (Logic.Term.pvar_of_atom a)))
    in
    houdini_partial_run := partial;
    if (not all_ordinary) && config.houdini.beside_other_kinds then
      Common.PhaseTime.event
        (if partial then "houdini-beside-other-kinds/run"
         else "houdini-beside-other-kinds/shape-refused");
    let ordinary = all_ordinary || partial in
    let declared =
      if ordinary then
        Common.PhaseTime.with_phase "gen" (fun () ->
            houdini_candidates ~stop:out_of_budget
              (Map.Poly.filter_keys senv ~f:is_ordinary)
              params)
      else Map.Poly.empty
    in
    if out_of_budget () then (
      houdini_last_spent := true;
      Debug.print @@ lazy "[houdini] budget spent before the first question";
      None)
    else if (not ordinary) || Map.Poly.for_all declared ~f:(snd >> List.is_empty)
    then None
    else
      let lam p atoms =
        let xs, _ = Map.Poly.find_exn declared p in
        Logic.Term.mk_lambda (Logic.of_old_sort_env_list xs)
        @@ Logic.ExtTerm.of_old_formula (Formula.and_of atoms)
      in
      let cand_map cur : Logic.cand_map =
        Map.Poly.mapi senv ~f:(fun ~key ~data ->
            match Map.Poly.find cur key with
            | Some atoms -> (data, lam key atoms)
            | None ->
                let xs =
                  List.mapi (Logic.Sort.args_of data) ~f:(fun i s ->
                      (Ident.Tvar (sprintf "x%d" (i + 1)), s))
                in
                (data, Logic.Term.mk_lambda xs (Logic.BoolTerm.mk_bool true)))
      in
      (* whether the last question [valid] asked ran out of its budget, for
         [houdini.questions.skip_clause_after_timeout] *)
      let last_timed_out = ref false in
      (* the countermodel of the last refuted question, for
         [houdini.questions.drop_by_model] *)
      let last_model = ref None in
      (* [houdini.questions.memo.before_simplify]: the decided answers of this fixed
         point by a digest of the printed unsimplified question together with
         the sorts of its free term variables (see [valid_old]'s key).  It lives
         as long as the fixed point, which for Houdini's raced copy is the whole
         run, so it holds a key of about 20 bytes per decided question rather than the
         text itself: on one input the printed keys averaged about 470 KB and
         the memo held about 1 GiB at 2,241 entries *)
      let raw_memo = Hashtbl.create (module String) in
      (* [houdini.questions.simplify_shared_once]: the simplified disjuncts of the
         current clause's shared leaves, by physical identity of the leaf *)
      let leaf_lookup = ref (fun (_ : Formula.t) -> None) in
      (* the simplifier's memo of the current (clause, head atom) pair, whose
         questions share their parts physically
         ([Evaluator.simplify_in_memo]): made afresh for every pair, so it
         spans no change of the environments or the simplifier's switches,
         and dropped with the fixed point *)
      let simplify_memo = ref None in
      let skipped = ref 0 in
      (* [houdini.questions.atom_countermodel_drops]: the judge of the atoms still to be
         asked, set by the per-atom loop for the next question only *)
      let atom_judge_next : (model -> int list) option ref = ref None in
      (* the same judge for a model certified only on its background part
         ([houdini.questions.shared_body_definitions]): it judges no atom
         whose instance mentions a defined symbol *)
      let atom_judge_background_next : (model -> int list) option ref =
        ref None
      in
      (* [houdini.questions.shared_body_session]: one solver of a context of this fixed
         point's own, holding the body of one clause at a time; [base_owner]
         names the clause and atom position whose body it holds *)
      let body_session =
        lazy
          (Z3Smt.Z3interface.base_session_create
             ~definitions:config.houdini.questions.shared_body_definitions ~id
             ())
      in
      (* whether [body_session]'s answers are certified on [fenv] and its
         models are background models ([Z3interface.session_certifies]) *)
      let session_certifies =
        config.houdini.questions.shared_body_definitions
        && not (Map.Poly.is_empty fenv)
      in
      (* whether a certifying session asks [phi] (a conjunct of the body it
         would hold, or a head's negation): only a quantifier-free formula
         that applies no recursive function of [fenv]; any other goes to the
         ordinary route, which asks it as it would with this switch off.
         Decided from the formula alone, before any solver call, and it
         decides only where a question is asked, never how an answer is
         read.  Why: such a question is answered in the session by Z3's
         incremental core after the body was asserted, while the ordinary
         route asks it as a question of its own (or its weakened part, set
         aside conjuncts checked under the model); on inputs whose clause
         bodies are quantified, every session question was quantified, the
         session's checks took about 0.45 s each where the ordinary route's
         took about 0.17 s, and a fixed point answered within 80 s took
         130-145 s.  A recursive definition applied in a question is a
         universal axiom Z3 instantiates lazily, so such a question counts
         as quantified, as it does for the question's budget.  A session
         with an empty [fenv] does not certify and is not gated here. *)
      let session_asks phi =
        (not session_certifies)
        || Formula.is_quantifier_free phi
           && not (Z3Smt.Z3interface.applies_recursive_function fenv phi)
      in
      let base_owner = ref (-1) and base_owners = ref 0 in
      houdini_skip_weakened_once := false;
      (* [raw_memo]'s key must determine the question, since a [`Valid] it
         returns is trusted as a proof: the final check asks only the goal
         clauses ([houdini.final_check.goals_only]) on the ground that every
         head question of the last pass was proved.  [Formula.str_of] prints a
         free variable without its sort and [=]/[!=] alike at every sort
         (three pairwise distinct variables are unsatisfiable over 1-bit
         vectors and satisfiable over the integers), so the printed question
         is a sound key only while no two questions of one fixed point share a
         free variable name at two sorts.  That is assumed of the clause set,
         not checked here: a question's free variables are its clause's, and
         the clauses reaching this pre-pass carry their own variable names. *)
      let valid_old phi =
        (* The memo key determines the question up to meaning: two questions
           with one key are the same formula over the same sorts. This is
           required because a memoised "valid" is trusted as a proof, and the
           final check re-asks only the clauses with no unknown in the head.
           [Formula.str_of] alone does not determine it: it prints a free
           variable without its sort and [=]/[!=] alike at every sort, so
           [a = b \/ a = c \/ b = c] is one text whether it is valid (1-bit
           vectors) or not (integers). Bound variables are printed with their
           sorts in their binders, so the free term variables' sort
           environment is appended, in element order ([Set.to_list] does not
           depend on the tree's shape).

           The table keeps not that text but its 128-bit BLAKE2b digest
           followed by the text's length in bytes, and the text is dropped once
           digested.  So two questions share a key when their texts are equal,
           as before, or when two different texts collide in the digest and
           have the same length; a collision would return one question's answer
           for the other, and a [`Valid] so returned would be trusted as a
           proof.  That collisions do not occur is an ASSUMPTION, not a proof:
           for n distinct texts of one length the chance of any collision is
           about n^2 / 2^129 for a digest that behaves as a random function,
           below 2^-80 for n up to 2^24 (the memo held 2,241 entries in the
           largest run measured).  BLAKE2b is used rather than MD5 because no
           practical collision is known for it, so the assumption does not
           rest on the questions being non-adversarial; the length is a free
           second check that confines a collision to texts of equal length.
           Keeping the whole text would make the key exact, at the cost of
           the text's size for every decided question for the copy's whole
           life.  The text is built only for this key; it is not replaced by a
           digest of the formula's structure because structural equality is
           finer than equality of the printed text (it sees the [info]
           annotations the printer omits), so it would lose some of the hits
           the text gives. *)
        let raw_key =
          if config.houdini.questions.memo.before_simplify then
            Some
              (Common.PhaseTime.with_phase "raw-key" (fun () ->
                   let text =
                     Formula.str_of phi ^ " :: "
                     ^ str_of_sort_env_list Term.str_of_sort
                         (Set.to_list (Formula.term_sort_env_of phi))
                   in
                   Stdlib.Digest.BLAKE128.string text
                   ^ Int.to_string (String.length text)))
          else None
        in
        match Option.bind raw_key ~f:(Hashtbl.find raw_memo) with
        | Some (`Valid) ->
            last_model := None;
            last_timed_out := false;
            Debug.print @@ lazy "[houdini] question answered as before";
            true
        | Some (`Refuted m) ->
            last_model := m;
            last_timed_out := false;
            Debug.print @@ lazy "[houdini] question answered as before";
            false
        | None ->
        let phi =
          Common.PhaseTime.with_phase "simplify" (fun () ->
              if config.houdini.questions.simplify_shared_once then
                Evaluator.simplify_with_leaf_cache ~lookup:!leaf_lookup phi
              else
                match !simplify_memo with
                | Some memo -> Evaluator.simplify_in_memo memo phi
                | None -> Evaluator.simplify phi)
        in
        (* With COAR_DUMP_HOUDINI_QUESTIONS=<file> set, every question is
           appended to <file>, one per line, as it is asked, after the
           seconds since the epoch and a tab: an instrument for comparing the
           questions of two runs and the time taken to reach each *)
        (match Sys.getenv "COAR_DUMP_HOUDINI_QUESTIONS" with
        | None | Some "" -> ()
        | Some file ->
            Out_channel.with_file file ~append:true ~f:(fun oc ->
                Out_channel.output_string oc
                  (sprintf "%.3f\t%s\n"
                     (Time_float.to_span_since_epoch (Time_float.now ())
                     |> Time_float.Span.to_sec)
                     (Formula.str_of phi))));
        if Option.is_some SeqInstantiation.instr_file then (
          SeqInstantiation.instr_tag :=
            sprintf "p%d\tc%d\tq-" !houdini_instr_pass !houdini_instr_clause;
          SeqInstantiation.instr_line
            (sprintf "asked\tseq_exists=%b\tsize=%d"
               (binds_sequence_existentially phi) (Formula.ast_size phi)));
        let qlog_started = Common.Clock.now_s () in
        (* one question [q] asked of the solver, with the judge of the atoms
           still to be asked bound to [q] itself *)
        let ask q =
          (* each question gets at most what is left of the budget *)
          let timeout = cap_timeout (timeout_for q) in
          last_model := None;
          houdini_judged_drops := None;
          houdini_pending_judge :=
            Option.map !atom_judge_next ~f:(fun judge -> (q, judge));
          match
            Exn.protect
              ~f:(fun () ->
                Common.PhaseTime.with_phase "check" (fun () ->
                    within_restricted_question_ms (fun () ->
                        check_clause_nonparam ~timeout
                          ~verdict_only:
                            config.houdini.questions.fixed_point_verdict_only
                          fenv q)))
              ~finally:(fun () -> houdini_pending_judge := None)
          with
          | `Unsat -> `Valid
          | `Sat model ->
              last_model := Some model;
              `Refuted
          | `Timeout -> `Undecided "timeout"
          | `Unknown r -> `Undecided r
          | exception exn_ when not (Common.Timer.is_async exn_) ->
              `Undecided (Exn.to_string exn_)
        in
        (* [houdini.questions.index_pin]: an atom's own question whose
           counterexample question carries, as a top-level conjunct, the law
           pinning an index relation [r] to a function [f] is equivalent to
           its pinned form, every [r(a, b)] read as [b = f(a)]
           ([Houdini.IndexPin.pinned], which states when it applies): its
           proof is a proof and its countermodel, which says nothing of [r],
           extends to one of the question with [r] the pinned relation, so
           its judge reads an atom mentioning [r] as undecided.  Why: such a
           question over a free index relation is a model search over nested
           arrays the solver often did not finish within its budget, where
           the pinned form mostly decided in under a second *)
        let pinned_question () =
          if not !in_houdini_atom_question then None
          else
            Common.PhaseTime.with_phase "index-pin" (fun () ->
                let implies b g =
                  try
                    Z3Smt.Z3interface.is_valid ~id ~timeout:(Some 2000) fenv
                      (Formula.mk_imply b g)
                  with exn_ when not (Common.Timer.is_async exn_) -> false
                in
                match IndexPin.pinned ~implies (negation_asked phi) with
                | Some (n', _) -> Some (Formula.mk_neg n')
                | None ->
                    Common.PhaseTime.event_here "houdini-index-pin/no-pin";
                    None)
        in
        let ask_pinned q =
          Common.PhaseTime.event_here "houdini-index-pin/asked";
          let r = ask q in
          Common.PhaseTime.event_here
            (match r with
            | `Valid -> "houdini-index-pin/proved"
            | `Refuted -> "houdini-index-pin/refuted"
            | `Undecided _ -> "houdini-index-pin/undecided");
          r
        in
        let res =
          match config.houdini.questions.index_pin with
          | HoudiniConfig.No_index_pin -> ask phi
          | HoudiniConfig.Pin_first -> (
              match pinned_question () with
              | Some q -> ask_pinned q
              | None -> ask phi)
          | HoudiniConfig.Pin_after_undecided -> (
              match ask phi with
              | `Undecided _ as r -> (
                  match pinned_question () with
                  | Some q -> (
                      match ask_pinned q with
                      | `Undecided _ -> r
                      | r' -> r')
                  | None -> r)
              | r -> r)
        in
        (* [houdini.restricted_cvc5_retry_ms]: in a restricted run, an
           undecided atom question asked of cvc5; only a proof is read *)
        let res =
          match (res, config.houdini.restricted_cvc5_retry_ms) with
          | `Undecided _, Some ms when ms > 0 && houdini_restricted () ->
              Common.PhaseTime.event_here "houdini-restricted-cvc5/asked";
              if
                (try
                   PCSatCommon.ValidityAsk.proved_by_cvc5
                     {
                       ms = cap_ms ms;
                       rlimit = None;
                       site = "houdini";
                       phase = "restricted-cvc5";
                     }
                     ~id fenv phi
                 with exn_ when not (Common.Timer.is_async exn_) -> false)
              then (
                Common.PhaseTime.event_here "houdini-restricted-cvc5/proved";
                Debug.print
                @@ lazy "[houdini] undecided natively; proved valid by cvc5";
                `Valid)
              else res
          | _ -> res
        in
        (match res with
        | `Valid -> ()
        | `Refuted -> Debug.print @@ lazy "[houdini] refuted"
        | `Undecided r -> Debug.print @@ lazy ("[houdini] undecided: " ^ r));
        (* With COAR_HOUDINI_QLOG=<file>: one line per question asked of a
           solver, after its answer: the process, the run, the pass and
           clause, the answer, its seconds, the question's size and a digest
           of its text (equal digests: the same question asked again); an
           instrument, nothing read from it *)
        (match Sys.getenv "COAR_HOUDINI_QLOG" with
        | None | Some "" -> ()
        | Some file -> (
            try
              Out_channel.with_file file ~append:true ~f:(fun oc ->
                  Out_channel.output_string oc
                    (sprintf "%d\t%s\tp%d\tc%d\t%s\t%.3f\t%d\t%s\n"
                       (Common.ForkGuard.self_pid ())
                       (houdini_run_label ()) !houdini_instr_pass
                       !houdini_instr_clause
                       (match res with
                       | `Valid -> "valid"
                       | `Refuted -> "refuted"
                       | `Undecided r ->
                           "undecided:"
                           ^ String.prefix
                               (String.map r ~f:(function
                                 | '\t' | '\n' -> ' '
                                 | c -> c))
                               40)
                       (Common.Clock.now_s () -. qlog_started)
                       (Formula.ast_size phi)
                       (Stdlib.Digest.to_hex
                          (Stdlib.Digest.string (Formula.str_of phi)))))
            with exn_ when not (Common.Timer.is_async exn_) -> ()));
        last_timed_out := Stdlib.(res = `Undecided "timeout");
        Option.iter raw_key ~f:(fun key ->
            match res with
            | `Valid -> Hashtbl.set raw_memo ~key ~data:`Valid
            | `Refuted -> Hashtbl.set raw_memo ~key ~data:(`Refuted !last_model)
            | `Undecided _ -> ());
        (* [houdini.restricted_keep_undecided]: in the clause-conjunct
           restricted run an undecided atom stays, provisionally; the fixed
           point is reported only through the final check or the definition
           check.  Not in the goal-witness restricted run: kept there, the
           undecided atoms cost a goal-witness answer at 300 s that the run
           gives without them *)
        (* [houdini.restricted_keep_undecided_forall_exists]: in the
           goal-witness restricted run, an undecided atom with an existential
           under a universal stays, provisionally, as above *)
        let keep_undecided =
          (not !houdini_redo_dropping)
          && (config.houdini.restricted_keep_undecided
              && !houdini_clause_conjuncts_only
             || !houdini_keep_atom_undecided)
        in
        (match res with
        | `Undecided _ when keep_undecided ->
            Common.PhaseTime.event_here "houdini-restricted-kept-undecided";
            if !houdini_keep_atom_undecided then (
              Common.PhaseTime.event_here "houdini-gw-kept-undecided-forall-exists";
              houdini_kept_undecided_last := true)
        | _ -> ());
        let kept =
          keep_undecided && match res with `Undecided _ -> true | _ -> false
        in
        if kept then houdini_pass_kept_undecided := true;
        Stdlib.(res = `Valid) || kept
      in
      let valid uni_senv term =
        valid_old
        @@ Common.PhaseTime.with_phase "build" (fun () ->
               Logic.ExtTerm.to_old_fml Map.Poly.empty uni_senv term)
      in
      let questions = ref 0 in
      (* the clauses with the fewest unknowns in the body first: a fact
         clause refutes most generated atoms, and an atom it drops is not
         asked again in the same pass.  The order changes which questions are
         asked, not the fixed point, which is the largest inductive subset
         whatever the order when every question is decided *)
      let clauses =
        List.stable_sort (Set.to_list clauses)
          ~compare:(fun ((_, _, ns1, _) : Clause.t) (_, _, ns2, _) ->
            Int.compare (Set.length ns1) (Set.length ns2))
      in
      (* Whether a pass re-reads the unknowns' current atoms once its fact
         clauses (no unknown in the body; they come first in [clauses]) are
         done, so that its later clauses assume only the atoms those facts
         kept rather than every atom the pass started with.

         Set only for the run with the generated candidate atoms
         ([PCSP.Params.late_candidate_atoms], the second run of
         [houdini_outcome]), and only when every clause has at most one head
         atom; decided from the problem's parameters and the clauses' shape
         before any question, and asking no question of its own: the fact
         clauses' questions are the ones the pass asks anyway.

         Exact.  Assumes: every clause has at most one head atom (Horn), and
         a dropped atom's question was not proved.  Let G be the largest
         subset of the candidate atoms that is inductive (each clause holds
         with every unknown read as the conjunction of its atoms in G; for
         Horn clauses the union of inductive subsets is inductive, so G
         exists).  (1) The set the loop holds contains G, as long as every
         question about an atom of G is decided: a question about a head atom
         [b] asks that the clause's pure part, or a body unknown's atoms read
         false, or [b] holds; with the body read from any held set that
         contains G, the body is at least as strong as under G, so for [b]
         in G the question is valid and [b] is kept.  Re-reading the body
         from the current set mid-pass reads it from such a set, as the pass
         start does.  (2) A fact clause's question about [b] mentions no
         other atom, so it is the same question whatever is held: an atom it
         refutes -- one not implied by the initial states the fact describes
         for its unknown -- is outside G and would be dropped at the first
         fact clause of the first pass with or without the re-reading, and
         the re-reading only stops the later clauses of that pass from
         assuming it.  An unknown with no fact clause, or whose atoms the
         facts all keep, gets the same body as before.  An atom mentioning a
         variable that is not one of its unknown's parameters is read in
         every question as before (the question is closed universally), so
         nothing here depends on which variables an atom mentions.  (3) A
         pass that drops nothing drops nothing at its facts either, so its
         body was the held set throughout: the set is inductive and, by (1),
         equal to G.  So the fixed point is unchanged; what changes is which
         questions the first pass asks.  With more than one head atom, a
         head other than the asked one is read as a disjunct from the held
         set, where a smaller set reads weaker; the argument above does not
         cover that, so such a problem keeps the pass-start reading.

         Why: on a problem whose unknown carried six declared atoms and 256
         generated quantified ones, the first pass had not ended after 300 s,
         and each of its transition questions assumed all 262 atoms, those
         the fact clause had just refuted included. *)
      let reread_after_facts =
        PCSP.Params.has_late_candidate_atoms params
        && (not (houdini_without_late_atoms ()))
        && List.for_all clauses ~f:(fun ((_, ps, _, _) : Clause.t) ->
               Set.length ps <= 1)
      in
      (* [houdini.questions.reread_after_drops]: decided from the clauses'
         shape before any question, as [reread_after_facts] is.  Exact by the
         argument written there: (1) holds for a body read from any held set
         that contains G, whichever atoms have been dropped since the pass
         began, so long as no atom of G has been dropped, which holds while
         every question about an atom of G decides; a countermodel of a
         question whose body is read from such a set is a model of that body,
         which is at least as strong as the body read from G, so an atom it
         makes false is outside G; and (3) a pass that drops nothing reads
         the same set at every clause and every question.  Horn only, for the
         reason given there. *)
      (* [houdini.questions.reread_after_drops_geometric] turns the same
         re-reading on, and makes each re-reading wait until it halves what
         the body holds.  Exact by the same argument: the set last read from
         is a held set of an earlier moment of this pass, a superset of every
         later held set, so it contains G whenever they do *)
      let reread_geometric =
        config.houdini.questions.reread_after_drops_geometric
      in
      let reread_after_drops =
        (config.houdini.questions.reread_after_drops || reread_geometric)
        && List.for_all clauses ~f:(fun ((_, ps, _, _) : Clause.t) ->
               Set.length ps <= 1)
      in
      let held_of m p =
        match Map.Poly.find m p with None -> 0 | Some l -> List.length l
      in
      let held_count m =
        Map.Poly.fold m ~init:0 ~f:(fun ~key:_ ~data n -> n + List.length data)
      in
      let fam_pass = ref 0 and fam_clause = ref 0 in
      let rec fix cur =
        Int.incr fam_pass;
        houdini_pass_kept_undecided := false;
        fam_clause := 0;
        houdini_instr_pass := !fam_pass;
        let subst_of cur =
          let sub = CandSol.to_subst (CandSol.make (cand_map cur)) in
          let subst_linear =
            let f = lazy (Logic.Term.subst_rename_on_capture sub) in
            fun t -> (Lazy.force f) t
          in
          (sub, subst_linear)
        in
        let pass_subst =
          ref
            (Common.PhaseTime.with_phase "pass-setup" (fun () -> subst_of cur))
        in
        (* the number of atoms held when [pass_subst] was read: every set it
           is read from is the held set of that moment, and the held sets of
           one pass only shrink, so a smaller count is a different set *)
        let pass_subst_held = ref (held_count cur) in
        (* the held set [pass_subst] was read from, for the geometric
           re-reading's per-unknown counts *)
        let pass_subst_from = ref cur in
        (* whether this pass has yet to reach its first clause with an
           unknown in the body ([reread_after_facts]) *)
        let in_facts = ref reread_after_facts in
        let start = cur in
        let cur' =
          List.fold clauses ~init:cur
            ~f:(fun cur ((uni_senv, ps, ns, phi) : Clause.t) ->
              (if !in_facts && not (Set.is_empty ns) then
                 let held m =
                   Map.Poly.fold m ~init:0 ~f:(fun ~key:_ ~data n ->
                       n + List.length data)
                 in
                 let before = held start and after = held cur in
                 in_facts := false;
                 if after < before then (
                   Common.PhaseTime.event "houdini-reread-after-facts/reread";
                   pass_subst :=
                     Common.PhaseTime.with_phase "pass-setup" (fun () ->
                         subst_of cur);
                   pass_subst_held := after;
                   pass_subst_from := cur;
                   Debug.print
                   @@ lazy
                        (sprintf
                           "[houdini] pass %d: the fact clauses kept %d of %d \
                            atom(s); the later clauses assume those"
                           !fam_pass after before);
                   if houdini_family_log then (
                     Out_channel.output_string stderr
                       (sprintf
                          "houdini-reread-after-facts: pid=%d pass=%d kept=%d \
                           of=%d\n"
                          (Common.ForkGuard.self_pid ()) !fam_pass after before);
                     Out_channel.flush stderr))
                 else
                   Common.PhaseTime.event
                     "houdini-reread-after-facts/none-dropped");
              (* [houdini.questions.reread_after_drops]: the clause reads its
                 body from the atoms held when it starts; with
                 [reread_after_drops_geometric], only once some unknown of its
                 body holds at most half of its atoms in the set last read *)
              let reread_clause =
                reread_after_drops
                &&
                if reread_geometric then
                  Set.exists ns ~f:(fun n ->
                      let q = Logic.Term.pvar_of_atom n in
                      let before = held_of !pass_subst_from q in
                      before > 0 && 2 * held_of cur q <= before)
                else held_count cur < !pass_subst_held
              in
              if reread_clause then (
                Common.PhaseTime.event "houdini-reread-after-drops/clause";
                pass_subst :=
                  Common.PhaseTime.with_phase "pass-setup" (fun () ->
                      subst_of cur);
                pass_subst_held := held_count cur;
                pass_subst_from := cur);
              let sub, subst_linear = !pass_subst in
              (* set once a question about this clause ran out of its budget in
                 this pass ([houdini.questions.skip_clause_after_timeout]) *)
              let stalled = ref false in
              Int.incr fam_clause;
              houdini_instr_clause := !fam_clause;
              if houdini_family_log_atoms && !fam_pass = 1 then (
                let names atoms =
                  String.concat ~sep:","
                  @@ List.map (Set.to_list atoms) ~f:(fun a ->
                         try Ident.name_of_tvar (Logic.Term.pvar_of_atom a)
                         with exn_ when not (Common.Timer.is_async exn_) ->
                           "?")
                in
                Out_channel.output_string stderr
                  (sprintf "houdini-clause: clause=%d head=%s body=%s pid=%d\n"
                     !fam_clause (names ps) (names ns)
                     (Common.ForkGuard.self_pid ()));
                Out_channel.flush stderr);
              Set.fold ps ~init:cur ~f:(fun cur papp ->
                  let p = Logic.Term.pvar_of_atom papp in
                  match Map.Poly.find cur p with
                  | None | Some [] -> cur
                  | Some atoms ->
                      (* [houdini.questions.existentials_first] *)
                      let atoms =
                        if not config.houdini.questions.existentials_first then
                          atoms
                        else
                          let ex, other = List.partition_tf atoms ~f:has_exists in
                          ex @ other
                      in
                      let rest =
                        Set.to_list (Set.remove ps papp)
                        @ List.map (Set.to_list ns) ~f:Logic.BoolTerm.neg_of
                      in
                      (* [houdini.questions.reread_after_drops] acts here only
                         when the clause's one head unknown also occurs in its
                         body: then a drop of one of its atoms weakens the body
                         the clause's later questions read.  [body_subst] is
                         the substitution the body is read with: [sub] until
                         the first such re-reading, when [body_subst],
                         [shared], [shared_old], the leaves, [head_old]'s
                         memo and the shared-body owner are all made again
                         from the atoms then held *)
                      let reread_here =
                        reread_after_drops && Set.length ps = 1
                        && Set.exists ns ~f:(fun n ->
                               Ident.tvar_equal (Logic.Term.pvar_of_atom n) p)
                      in
                      let body_subst = ref (sub, subst_linear) in
                      (* [phi] and [rest] are the same for every atom asked
                         here, and [sub] is fixed for the clause, so with
                         [houdini.questions.linear_subst] they are substituted once;
                         [Logic.BoolTerm.or_of_parts] then gives each
                         question the disjunction [or_of] would have built,
                         since the substitution sends a constant to itself
                         and distributes over [Or] *)
                      let mk_shared () =
                        let _, subst_linear = !body_subst in
                        lazy
                          (List.map (phi :: rest) ~f:(fun t ->
                               (t, subst_linear t)))
                      in
                      let shared = ref (mk_shared ()) in
                      simplify_memo := Some (Evaluator.simplify_memo_create ());
                      (* the shared parts converted once, for
                         [houdini.questions.shared_conversion] *)
                      let mk_shared_old shared =
                        lazy
                          (List.map (Lazy.force shared) ~f:(fun (t, t') ->
                               ( t,
                                 Logic.ExtTerm.to_old_fml Map.Poly.empty
                                   uni_senv t' )))
                      in
                      let shared_old = ref (mk_shared_old !shared) in
                      let install_leaves () =
                      let shared_old = !shared_old in
                      if config.houdini.questions.simplify_shared_once then (
                        let leaves =
                          lazy
                            (List.concat_map (Lazy.force shared_old)
                               ~f:(fun (_, part) ->
                                 List.map (Evaluator.disj_leaves [] part)
                                   ~f:(fun leaf ->
                                     ( leaf,
                                       lazy
                                         (Formula.disjuncts_of
                                            (Evaluator.simplify leaf)) ))))
                        in
                        leaf_lookup :=
                          fun leaf ->
                            if not (Lazy.is_val shared_old) then None
                            else
                              List.find_map (Lazy.force leaves)
                                ~f:(fun (l, d) ->
                                  if phys_equal l leaf then Some (Lazy.force d)
                                  else None))
                      in
                      install_leaves ();
                      let to_old = Logic.ExtTerm.to_old_fml Map.Poly.empty uni_senv in
                      (* [to_old (subst_linear head)], which a question
                         needs twice -- for the shared-body solver and for
                         the question asked after it -- computed once for the
                         last head met (by physical identity) when computing
                         it drew no fresh name, and otherwise computed again
                         as before: a conversion and a substitution that draw
                         no name are functions of their input and of the
                         environments, which asking a question does not
                         change, so the reused value is the one recomputing
                         gives and every later draw is unchanged *)
                      let head_old_last = ref None in
                      let head_old =
                        let last = head_old_last in
                        fun head ->
                          match !last with
                          | Some (h, r) when phys_equal h head -> r
                          | _ ->
                              let stamp = Ident.fresh_stamp () in
                              let r = to_old ((snd !body_subst) head) in
                              last :=
                                if Ident.fresh_stamp () = stamp then
                                  Some (head, r)
                                else None;
                              r
                      in
                      if Option.is_some SeqInstantiation.instr_file then
                        houdini_instr_premise :=
                          Some
                            (lazy
                              (to_old
                                 (subst_linear
                                    (Logic.BoolTerm.or_of (phi :: rest)))));
                      (* [houdini.questions.shared_body_session]: [head]'s question
                         decided against the body held in the fixed point's
                         solver, whose body of this clause and atom position
                         is set there at the first head asked: [`Proved] when
                         the body's other conjuncts and the head's negation
                         are unsatisfiable; [`Refuted] with a model of them
                         that every conjunct set aside holds under
                         ([WeakenedQuery.model_extends]), which is then a
                         countermodel of the whole question.  Under a
                         nonempty [fenv] the session answers only past
                         [check_sat]'s certificate, and its model is the
                         background one (no value for a defined symbol),
                         which is what the set-aside check and the atom judge
                         read: values the solver gave to the definitions it
                         was told are not a solution of all of [fenv], so an
                         atom judged on them would be dropped on a model of
                         part of the definitions only.  [`Ask]
                         otherwise, when the question is asked as before --
                         and, when the solver found such a model that does
                         not extend, without the weakened question in front
                         of the forked one, which would ask the same thing
                         again *)
                      let owner = ref (Int.incr base_owners; !base_owners) in
                      let base = ref [] and refused = ref [] in
                      let shared_body_decides head =
                        if
                          (not config.houdini.questions.shared_body_session)
                          || out_of_budget ()
                        then `Ask
                        else
                        Common.PhaseTime.with_phase "shared-body" @@ fun () ->
                        let neg_head =
                          negation_asked (head_old head)
                        in
                        if Z3Smt.Z3interface.may_not_return neg_head then `Ask
                        else if not (session_asks neg_head) then (
                          Common.PhaseTime.event_here
                            "shared-body-quantified-head";
                          `Ask)
                        else
                          let session = Lazy.force body_session in
                          if !base_owner <> !owner then (
                            base_owner := !owner;
                            Common.PhaseTime.with_phase "set" (fun () ->
                                let body =
                                  Formula.or_of
                                    (List.map (Lazy.force !shared_old) ~f:snd)
                                in
                                let r, rest =
                                  List.partition_tf
                                    (Formula.conjuncts_list_of
                                       (negation_asked body))
                                    ~f:Z3Smt.Z3interface.may_not_return
                                in
                                refused := r;
                                base :=
                                  if
                                    (not (List.is_empty rest))
                                    && (List.for_all rest ~f:session_asks
                                       || (Common.PhaseTime.event_here
                                             "shared-body-quantified-base";
                                           false))
                                    && Z3Smt.Z3interface.base_session_set ~id
                                         session fenv rest
                                  then rest
                                  else []));
                          if List.is_empty !base then `Ask
                          else
                            let timeout =
                              cap_timeout
                                (timeout_for
                                   (Formula.and_of (neg_head :: !base)))
                            in
                            match
                              Common.PhaseTime.with_phase "ask" (fun () ->
                                  Z3Smt.Z3interface.base_session_check ~id
                                    session ~timeout fenv neg_head)
                            with
                            | `Unsat ->
                                Int.incr houdini_shared_body_proofs;
                                Common.PhaseTime.event_here "shared-body-proof";
                                last_model := None;
                                last_timed_out := false;
                                houdini_judged_drops := None;
                                `Proved
                            | `Sat model
                              when Common.PhaseTime.with_phase "extend"
                                     (fun () ->
                                       PCSatCommon.WeakenedQuery.model_extends
                                         ~id
                                         ~ms:(cap_ms
                                                (Option.value timeout
                                                   ~default:10000))
                                         fenv !refused model) ->
                                Int.incr houdini_shared_body_refutations;
                                Common.PhaseTime.event_here
                                  "shared-body-refutation";
                                last_model := Some model;
                                last_timed_out := false;
                                houdini_judged_drops :=
                                  Option.map
                                    (if session_certifies then
                                       !atom_judge_background_next
                                     else !atom_judge_next)
                                    ~f:(fun judge -> judge model);
                                `Refuted
                            | `Sat _ ->
                                houdini_skip_weakened_once := true;
                                `Ask
                            | `Unknown -> `Ask
                      in
                      let rec ask head =
                        match shared_body_decides head with
                        | `Proved -> true
                        | `Refuted -> false
                        | `Ask ->
                        Exn.protect
                          ~finally:(fun () ->
                            houdini_skip_weakened_once := false)
                          ~f:(fun () ->
                        if
                          config.houdini.questions.linear_subst
                          && config.houdini.questions.shared_conversion
                        then
                          match
                            Common.PhaseTime.with_phase "build" (fun () ->
                                Lazy.force !shared_old)
                          with
                          | phi_part :: rest_parts ->
                              valid_old
                              @@ Common.PhaseTime.with_phase "build"
                              @@ fun () ->
                              Logic.BoolTerm.fold_or_of_parts
                                   ~bool:(fun b ->
                                     to_old (Logic.BoolTerm.mk_bool b))
                                   ~or_:(Formula.mk_binop Formula.Or)
                                   (phi_part
                                   :: (head, head_old head)
                                   :: rest_parts)
                          | [] -> assert false
                        else
                          valid uni_senv
                            (Common.PhaseTime.with_phase "build" (fun () ->
                                 question head)))
                      and question head =
                        if config.houdini.questions.linear_subst then
                          match Lazy.force !shared with
                          | phi_part :: rest_parts ->
                              Logic.BoolTerm.or_of_parts
                                (phi_part :: (head, (snd !body_subst) head)
                               :: rest_parts)
                          | [] -> assert false
                        else
                          Logic.Term.subst (fst !body_subst)
                          @@ Logic.BoolTerm.or_of (phi :: head :: rest)
                      in
                      (* [houdini.questions.drop_by_model]: the held atoms asked as one
                         conjunction ([HoudiniByModel.run]) *)
                      let fam_rank = ref 0 in
                      let fam ?rank event a =
                        houdini_family_event ~pass:!fam_pass ~clause:!fam_clause
                          ?rank event p a
                      in
                      (* with COAR_HOUDINI_FAMILY_LOG set, one line per
                         conjunction question and per clause: an instrument for
                         reading where a fixed point's questions go *)
                      let trace_line line =
                        if houdini_family_log then (
                          Out_channel.output_string stderr
                            (sprintf "%s pass=%d clause=%d pid=%d\n" line
                               !fam_pass !fam_clause
                               (Common.ForkGuard.self_pid ()));
                          Out_channel.flush stderr)
                      in
                      (* [houdini.questions.reread_after_drops]: the positions
                         in [atoms] of the atoms of [p] dropped so far at this
                         head, and how many of them the body was last read
                         with.  [reread_if_dropped ()], called before each
                         question, reads the body again from the atoms still
                         held when one has been dropped since, and makes the
                         rest of the pass read them too *)
                      let gone = Hash_set.create (module Int) in
                      let read_gone = ref 0 in
                      let mark_gone a =
                        if reread_here then
                          match List.findi atoms ~f:(fun _ b -> phys_equal a b) with
                          | Some (i, _) -> Hash_set.add gone i
                          | None -> ()
                      in
                      let reread_if_dropped () =
                        if
                          reread_here
                          && Hash_set.length gone > !read_gone
                          && ((not reread_geometric)
                             || 2 * (List.length atoms - Hash_set.length gone)
                                <= held_of !pass_subst_from p)
                        then (
                          read_gone := Hash_set.length gone;
                          let held_p =
                            List.filteri atoms ~f:(fun i _ ->
                                not (Hash_set.mem gone i))
                          in
                          let cur' = Map.Poly.set cur ~key:p ~data:held_p in
                          Common.PhaseTime.event_here
                            "houdini-reread-after-drops/question";
                          let s =
                            Common.PhaseTime.with_phase "pass-setup" (fun () ->
                                subst_of cur')
                          in
                          pass_subst := s;
                          pass_subst_held := held_count cur';
                          pass_subst_from := cur';
                          body_subst := s;
                          shared := mk_shared ();
                          shared_old := mk_shared_old !shared;
                          install_leaves ();
                          head_old_last := None;
                          owner := (Int.incr base_owners; !base_owners);
                          if houdini_family_log then (
                            Out_channel.output_string stderr
                              (sprintf
                                 "houdini-reread-after-drops: pid=%d pass=%d \
                                  clause=%d held=%d of=%d\n"
                                 (Common.ForkGuard.self_pid ()) !fam_pass
                                 !fam_clause (List.length held_p)
                                 (List.length atoms));
                            Out_channel.flush stderr))
                      in
                      let clause_started = Common.Clock.now_s () in
                      let judged = [| 0; 0; 0 |] in
                      let by_model atoms =
                        let instance a =
                          to_old
                          @@ Logic.Term.subst
                               (Map.Poly.singleton p (lam p [ a ]))
                               papp
                        in
                        let held, aside =
                          if (HoudiniConfig.Switch.drop_by_model_quantified_aside config.houdini) then
                            List.partition_tf atoms ~f:Formula.is_quantifier_free
                          else (atoms, [])
                        in
                        (* [houdini.questions.drop_by_model.batch_ms]: the verdicts
                           one forked copy gave, for the current countermodel,
                           on the atoms the substitution left undecided *)
                        let batch = ref [] in
                        let prejudge model atoms =
                          batch := [];
                          match (HoudiniConfig.Switch.drop_by_model_batch_ms config.houdini) with
                          | Some ms when not (out_of_budget ()) ->
                              Common.PhaseTime.with_phase "model-batch"
                                (fun () ->
                                  let open_ =
                                    List.filter atoms ~f:(fun a ->
                                        Stdlib.(
                                          HoudiniByModel.judge model (instance a)
                                          = `Undecided))
                                  in
                                  if not (List.is_empty open_) then
                                    let ms = cap_ms ms in
                                    let per = Int.min ms 500 in
                                    match
                                      PCSatCommon.ForkedQuery.run ~ms (fun () ->
                                          List.map open_ ~f:(fun a ->
                                              HoudiniByModel.judge_by_solver
                                                ~sat:(fun phi ->
                                                  match
                                                    Z3Smt.Z3interface.check_sat
                                                      ~id ~timeout:(Some per)
                                                      fenv [ phi ]
                                                  with
                                                  | `Unsat -> `Unsat
                                                  | `Sat _ -> `Sat
                                                  | _ -> `Unknown)
                                                model (instance a)))
                                    with
                                    | Some vs -> batch := List.zip_exn open_ vs
                                    | None -> ())
                          | _ -> ()
                        in
                        HoudiniByModel.run ~aside ~prejudge
                          ~bisect:
                            config.houdini.questions
                              .bisect_undecided_conjunction
                          ~stop:(fun () -> out_of_budget () || !stalled)
                          ~judge:(fun model a ->
                            (fun v ->
                              (match v with
                              | `True -> judged.(0) <- judged.(0) + 1
                              | `False -> judged.(1) <- judged.(1) + 1
                              | `Undecided -> judged.(2) <- judged.(2) + 1);
                              if Stdlib.(v = `False) then (
                                fam ~rank:!fam_rank "model-drop" a;
                                mark_gone a);
                              v)
                            @@ Common.PhaseTime.with_phase "model-drop" (fun () ->
                                match (HoudiniConfig.Switch.drop_by_model_solver_ms config.houdini) with
                                | None -> (
                                    match HoudiniByModel.judge model (instance a) with
                                    | `Undecided -> (
                                        match
                                          List.find !batch ~f:(fun (b, _) ->
                                              phys_equal a b)
                                        with
                                        | Some (_, v) -> v
                                        | None -> `Undecided)
                                    | v -> v)
                                | Some ms ->
                                    HoudiniByModel.judge_by_solver
                                      ~sat:(fun phi ->
                                        if out_of_budget () then `Unknown
                                        else
                                          let ms = cap_ms ms in
                                          match
                                            PCSatCommon.ForkedQuery.run ~ms
                                              (fun () ->
                                                match
                                                  Z3Smt.Z3interface.check_sat
                                                    ~id ~timeout:(Some ms) fenv
                                                    [ phi ]
                                                with
                                                | `Unsat -> `Unsat
                                                | `Sat _ -> `Sat
                                                | _ -> `Unknown)
                                          with
                                          | Some r -> r
                                          | None -> `Unknown)
                                      model (instance a)))
                          ~ask:(fun held ->
                            reread_if_dropped ();
                            Int.incr questions;
                            Debug.print
                            @@ lazy
                                 (sprintf "[houdini] %s: conjunction of %d atoms"
                                    (Ident.name_of_tvar p) (List.length held));
                            (* [houdini.questions.merge_universal_heads]:
                               the universals of [held] over one bound sort
                               list asked as one universal, an equivalent
                               conjunction ([HoudiniByModel.merge_universals]);
                               a countermodel is still judged against the
                               atoms of [held] *)
                            let conj =
                              if
                                config.houdini.questions
                                  .merge_universal_heads
                              then HoudiniByModel.merge_universals held
                              else held
                            in
                            let head =
                              Common.PhaseTime.with_phase "head" (fun () ->
                                  Logic.Term.subst
                                    (Map.Poly.singleton p (lam p conj))
                                    papp)
                            in
                            let t0 = Common.Clock.now_s () in
                            let sbp = !houdini_shared_body_proofs
                            and sbr = !houdini_shared_body_refutations in
                            let proved =
                              in_houdini_conjunction_question := true;
                              Exn.protect
                                ~f:(fun () -> ask head)
                                ~finally:(fun () ->
                                  in_houdini_conjunction_question := false)
                            in
                            trace_line
                              (sprintf
                                 "houdini-conj: held=%d conjuncts=%d \
                                  result=%s s=%.3f shared-body=%s"
                                 (List.length held) (List.length conj)
                                 (if proved then "proved"
                                  else if Option.is_some !last_model then
                                    "refuted"
                                  else "undecided")
                                 (Common.Clock.now_s () -. t0)
                                 (if !houdini_shared_body_proofs > sbp then
                                    "proof"
                                  else if
                                    !houdini_shared_body_refutations > sbr
                                  then "refutation"
                                  else "asked"));
                            if
                              config.houdini.questions.skip_clause_after_timeout
                              && !last_timed_out
                            then stalled := true;
                            if proved then `Proved
                            else
                              match !last_model with
                              | Some model ->
                                  Int.incr fam_rank;
                                  `Refuted model
                              | None -> `Undecided)
                          held
                      in
                      let proved, refuted =
                        if (HoudiniConfig.Switch.drop_by_model config.houdini) then by_model atoms
                        else ([], [])
                      in
                      trace_line
                        (sprintf
                           "houdini-bymodel: atoms=%d proved=%d dropped=%d \
                            judged-true=%d judged-false=%d judged-undecided=%d \
                            s=%.3f"
                           (List.length atoms) (List.length proved)
                           (List.length refuted) judged.(0) judged.(1)
                           judged.(2)
                           (Common.Clock.now_s () -. clause_started));
                      (* [houdini.questions.atom_countermodel_drops]: the positions of
                         [atoms] a countermodel of an earlier atom's question
                         in this pass made false, and each atom's ground
                         instance, built once per clause and pass *)
                      let model_dropped = Hash_set.create (module Int) in
                      let instances =
                        lazy
                          (Array.of_list
                             (List.map atoms ~f:(fun a ->
                                  to_old
                                  @@ Logic.Term.subst
                                       (Map.Poly.singleton p (lam p [ a ]))
                                       papp)))
                      in
                      (* [~background:true]: [model] is certified on its
                         background part only, so an instance mentioning a
                         defined symbol is not judged -- the model says
                         nothing about the defined symbols' values in the
                         countermodel it extends to *)
                      let judge_after ?(background = false) i model =
                        let insts = Lazy.force instances in
                        List.filter
                          (List.range (i + 1) (Array.length insts))
                          ~f:(fun j ->
                            (not (Hash_set.mem model_dropped j))
                            && (not
                                  (background
                                  && Z3Smt.Z3interface
                                     .query_uses_known_functions fenv
                                       [ insts.(j) ]))
                            && Stdlib.(
                                 HoudiniByModel.judge model insts.(j) = `False))
                      in
                      let kept =
                        List.filteri atoms ~f:(fun i a ->
                            let k =
                            List.mem proved a ~equal:phys_equal
                            || (not (List.mem refuted a ~equal:phys_equal))
                               && (not
                                     (Hash_set.mem model_dropped i
                                     && (fam "atom-model-drop" a;
                                         Int.incr houdini_atom_model_drops;
                                         Common.PhaseTime.event_here
                                           "atom-model-drop";
                                         true)))
                               &&
                            (* a spent budget answers every question left as
                               undecided without asking it, which drops the
                               atom as a question the solver left undecided
                               would; so does a stalled clause
                               ([houdini.questions.skip_clause_after_timeout]), and each
                               atom dropped that way, with budget left, is
                               counted in [skipped].  The count is taken in
                               the conjunct that decides the drop, since any
                               earlier conjunct testing [!stalled] would
                               short-circuit it and leave [skipped] at 0. *)
                            (let go =
                               (not (out_of_budget ()))
                               && not
                                    (!stalled
                                    && (Int.incr skipped;
                                        true))
                             in
                             if not go then fam "unasked" a;
                             go)
                            &&
                            (reread_if_dropped ();
                            Int.incr questions;
                            houdini_question_log :=
                              (p, a) :: !houdini_question_log;
                            Debug.print
                            @@ lazy
                                 (sprintf "[houdini] %s: %s"
                                    (Ident.name_of_tvar p) (Formula.str_of a));
                            let head =
                              Common.PhaseTime.with_phase "head" (fun () ->
                                  Logic.Term.subst
                                    (Map.Poly.singleton p (lam p [ a ]))
                                    papp)
                            in
                            if config.houdini.questions.atom_countermodel_drops then (
                              ignore (Lazy.force instances : Formula.t array);
                              atom_judge_next := Some (judge_after i);
                              atom_judge_background_next :=
                                Some (judge_after ~background:true i));
                            let r =
                              in_houdini_atom_question := true;
                              houdini_keep_atom_undecided :=
                                !houdini_goal_witness_only
                                && (config.houdini.restricted_keep_undecided_forall_exists
                                    && exists_under_forall a > 0
                                   || config.houdini.restricted_keep_undecided_exists
                                      && has_exists a);
                              houdini_kept_undecided_last := false;
                              Exn.protect
                                ~f:(fun () -> ask head)
                                ~finally:(fun () ->
                                  in_houdini_atom_question := false;
                                  houdini_keep_atom_undecided := false;
                                  atom_judge_next := None;
                                  atom_judge_background_next := None)
                            in
                            (* [houdini.questions.retry_existential_alone]:
                               an undecided existential atom asked once more
                               with the other existential atoms out of the
                               body (single-head clauses only, where the body
                               is negative, so the weaker body makes a
                               stronger question and its proof is a proof of
                               the original); anything but a proof leaves the
                               outcome of the first question, with no
                               countermodel *)
                            let r =
                              if
                                r
                                || (not
                                      config.houdini.questions
                                        .retry_existential_alone)
                                || Option.is_some !last_model
                                || (not (has_exists a))
                                || Set.length ps <> 1
                                || out_of_budget ()
                              then r
                              else
                                let others_out =
                                  Map.Poly.map cur ~f:(fun atoms ->
                                      List.filter atoms ~f:(fun b ->
                                          phys_equal b a || not (has_exists b)))
                                in
                                if
                                  Map.Poly.for_alli cur ~f:(fun ~key ~data ->
                                      List.length data
                                      = List.length
                                          (Map.Poly.find_exn others_out key))
                                then r
                                else (
                                  Common.PhaseTime.event_here
                                    "houdini-exists-alone-retry";
                                  let timed_out = !last_timed_out in
                                  let sub' =
                                    CandSol.to_subst
                                      (CandSol.make (cand_map others_out))
                                  in
                                  let r' =
                                    valid uni_senv
                                      (Logic.Term.subst_rename_on_capture sub'
                                         (Logic.BoolTerm.or_of
                                            (phi :: head :: rest)))
                                  in
                                  if r' then (
                                    Common.PhaseTime.event_here
                                      "houdini-exists-alone-proved";
                                    true)
                                  else (
                                    last_model := None;
                                    last_timed_out := timed_out;
                                    houdini_judged_drops := None;
                                    false))
                            in
                            if
                              !houdini_kept_undecided_last
                              && not
                                   (List.exists !houdini_kept_undecided_atoms
                                      ~f:(fun (p', a') ->
                                        Ident.tvar_equal p p'
                                        && phys_equal a a'))
                            then
                              houdini_kept_undecided_atoms :=
                                (p, a) :: !houdini_kept_undecided_atoms;
                            houdini_kept_undecided_last := false;
                            (* only a refutation's countermodel is read *)
                            (if
                               config.houdini.questions.atom_countermodel_drops
                               && (not r) && Option.is_some !last_model
                             then
                               match !houdini_judged_drops with
                               | Some drops ->
                                   List.iter drops ~f:(Hash_set.add model_dropped);
                                   if reread_here then
                                     List.iter drops ~f:(Hash_set.add gone);
                                   if not (List.is_empty drops) then
                                     Debug.print
                                     @@ lazy
                                          (sprintf
                                             "[houdini] the countermodel also \
                                              refutes %d atom(s) still to be \
                                              asked"
                                             (List.length drops))
                               | None -> ());
                            houdini_judged_drops := None;
                            if not r then
                              fam
                                (if Option.is_none !last_model then "atom-undecided"
                                 else "atom-refuted")
                                a;
                            if
                              config.houdini.questions.skip_clause_after_timeout
                              && !last_timed_out
                            then stalled := true;
                            r)
                            in
                            if not k then Hash_set.add gone i;
                            k)
                      in
                      trace_line
                        (sprintf "houdini-clausesum: atoms=%d kept=%d s=%.3f"
                           (List.length atoms) (List.length kept)
                           (Common.Clock.now_s () -. clause_started));
                      Map.Poly.set cur ~key:p ~data:kept))
        in
        if
          Map.Poly.equal (fun a b -> List.length a = List.length b) cur cur'
        then cur
        else fix cur'
      in
      let cur =
        Common.PhaseTime.with_phase "fix" (fun () ->
            fix (Map.Poly.map declared ~f:snd))
      in
      Map.Poly.iteri cur ~f:(fun ~key ~data ->
          List.iter data ~f:(fun a -> houdini_family_event "kept" key a));
      houdini_last_questions := !questions;
      houdini_last_spent := !spent;
      houdini_last_skipped := !skipped;
      if !skipped > 0 then
        Debug.print
        @@ lazy
             (sprintf
                "[houdini] %d atom(s) dropped unasked after a clause's question \
                 ran out of its budget"
                !skipped);
      Debug.print
      @@ lazy
           (String.concat_map_list ~sep:"\n" (Map.Poly.to_alist cur)
              ~f:(fun (p, atoms) ->
                String.concat_map_list ~sep:"\n" atoms ~f:(fun a ->
                    sprintf "[houdini census-kept] %s: %s"
                      (Ident.name_of_tvar p) (Formula.str_of a))));
      Debug.print
      @@ lazy
           (sprintf "[houdini] %d questions in %.1f s; kept %s" !questions
              (Time_ns.Span.to_sec (Time_ns.diff (Common.Clock.now_ns ()) started))
              (String.concat_map_list ~sep:"; " (Map.Poly.to_alist cur)
                 ~f:(fun (p, atoms) ->
                   sprintf "%s: %s" (Ident.name_of_tvar p)
                     (Formula.str_of (Formula.and_of atoms)))));
      if houdini_family_log then (
        Out_channel.output_string stderr
          (sprintf
             "houdini-fixpoint: pid=%d run=%s restricted=%b gw=%b spent=%b \
              questions=%d atoms=%d\n"
             (Common.ForkGuard.self_pid ()) (houdini_run_label ())
             (houdini_restricted ())
             !houdini_goal_witness_only !spent !questions
             (Map.Poly.fold cur ~init:0 ~f:(fun ~key:_ ~data acc ->
                  acc + List.length data)));
        Out_channel.flush stderr);
      if !spent then (
        (* every atom the spent budget left unconfirmed was dropped, so there
           is nothing left to try *)
        Debug.print
        @@ lazy
             (sprintf "[houdini] budget spent after %d questions" !questions);
        None)
      else (
        (* [houdini.restricted_keep_undecided_forall_exists]: the fixed
           point without the atoms kept undecided, for the definition check *)
        if not (List.is_empty !houdini_kept_undecided_atoms) then (
          let reduced =
            Map.Poly.mapi cur ~f:(fun ~key ~data ->
                List.filter data ~f:(fun a ->
                    not
                      (List.exists !houdini_kept_undecided_atoms
                         ~f:(fun (p', a') ->
                           Ident.tvar_equal key p' && phys_equal a a'))))
          in
          if
            not
              (Map.Poly.equal
                 (fun a b -> List.length a = List.length b)
                 reduced cur)
          then houdini_reduced_candidate := Some (CandSol.make (cand_map reduced)));
        Some (CandSol.make (cand_map cur)))

  (* One round of the pre-pass, and its outcome: [`Solution] when its fixed
     point passes the ordinary check against every clause,
     [`Counterexamples cexs] with exactly that check's counterexamples
     otherwise (never empty), and
     [`Not_applicable] when there is nothing to try (no declared atom, or an
     unknown of another kind than the ordinary one, or a budget that ran
     out).  [record] is given each counterexample's derivation, as an
     ordinary validation counterexample's is, only when the outcome is
     [`Counterexamples].

     With a budget ([budget_ms], which [houdini_outcome] passes as
     [houdini.budget_ms] or, for a second round, the round's own), one
     wall-clock budget covers the whole of this
     function: candidate generation, the fixed point and the final check.  Each
     solver question gets at most what is left of it, a clause the final check
     has not reached when it runs out is not asked, and a question it cut short
     comes back undecided.  When it has run out by the end of the check (to
     within 100 ms), the outcome is [`Not_applicable] -- nothing is
     reported and nothing is learnt, and the loop goes on as it would have
     without the pre-pass; a fixed point every clause was shown to hold for is
     still reported as a solution.  Only the parts outside a solver call
     (building, normalising, substituting and simplifying formulas, and one
     call into the qualifier generator) are not cut short, so the budget can be
     overrun by the longest of those.

     With [houdini.budget_ms], the pre-pass ([houdini_outcome]) is also not
     run at all inside a nested solve bounded by a deadline (the finite instantiation of a
     quantified sort): such a solve reports only a refutation, which the
     pre-pass cannot produce -- its solution would be discarded and its
     counterexamples are what the solve's first validation finds anyway --
     while its questions spend the deadline.  An input the loop refutes in
     2 s inside such a solve lost that answer to a pre-pass that used the
     whole of the solve's 10 s. *)
  (* With [houdini.final_check.retry_ms = Some ms], the final check's
     [retry_undecided]: a clause whose question timed out is asked once more,
     its [negation_asked] in a forked copy killed after [ms] with no solver
     timer, and [`Unsat] (the clause holds) is returned only when the copy
     answered so; every other answer, the copy's refutation included (its
     model does not survive the trip back), returns [res] unchanged.  Counted
     in [houdini_final_retries] (asked, proved), read by the tests. *)
  let houdini_final_retries = (ref 0, ref 0)

  (* With [houdini.final_check.by_pieces], an undecided clause [phi] of the
     final check asked by its pieces: [`Unsat] (the clause holds) when it has
     more than one piece and each piece's question is [`Unsat]; [res]
     unchanged otherwise, at the first piece that is not proved or once the
     pre-pass's budget is spent.  Counted in [houdini_final_pieces] (clauses
     split, clauses proved by their pieces), read by the tests. *)
  let houdini_final_pieces = (ref 0, ref 0)

  (* With [COAR_DUMP_HOUDINI_PIECES=dir] in the environment, each piece the
     final check asks is kept as [dir/qN-PID_native.smt2] (its validity
     question as SMT-LIB, written before it is asked, so that a piece cut
     short by the process's end can still be replayed in a process of its
     own; with [COAR_DUMP_VARIANTS] also its exact rewrites) and
     [dir/qN-PID_k.smt2] (the solver checks it makes), and one line per
     piece answered is appended to [dir/index.tsv].  A diagnostic; nothing is
     written and the answer is unchanged without the variable. *)
  let houdini_piece_dump_count = Atomic.make 0

  let check_piece_dumped ~timeout fenv p =
    Z3Smt.Z3interface.with_validity_dump ~native:false
      ~var:"COAR_DUMP_HOUDINI_PIECES" ~counter:houdini_piece_dump_count ~id
      ~timeout:(Option.value timeout ~default:0)
      ~outcome:(function
        | `Unsat -> "valid" | `Sat _ -> "invalid" | _ -> "undecided")
      fenv p
    @@ fun () ->
    Z3Smt.Z3interface.dump_native_question ~id fenv p;
    check_clause_nonparam ~timeout fenv p

  (* [houdini.final_check.cvc5_arrays_exp_ms]: a piece the native question
     left undecided, asked of cvc5 with [--arrays-exp]; [true] only on cvc5's
     [unsat] of its negation, so it can only turn an undecided piece into a
     proved one (events [houdini-final-cvc5-arrays/proved|not-proved]) *)
  let piece_proved_by_cvc5_arrays fenv p =
    match config.houdini.final_check.cvc5_arrays_exp_ms with
    | Some ms when ms > 0 ->
        let proved =
          Common.PhaseTime.with_phase "final-cvc5-arrays" (fun () ->
              PCSatCommon.Cvc5Proof.valid_within ~site:"houdini-final"
                ~extra_options:[ "--arrays-exp" ] ~ms:(cap_ms ms) ~id fenv p)
        in
        Common.PhaseTime.event_here
          (if proved then "houdini-final-cvc5-arrays/proved"
           else "houdini-final-cvc5-arrays/not-proved");
        proved
    | _ -> false

  let houdini_final_by_pieces fenv phi res =
    match res with
    | (`Timeout | `Unknown _) when config.houdini.final_check.by_pieces -> (
        match ClausePieces.of_clause phi with
        | [] | [ _ ] -> res
        | ps ->
            incr (fst houdini_final_pieces);
            let n = List.length ps in
            let rec go k = function
              | [] ->
                  incr (snd houdini_final_pieces);
                  Debug.print
                  @@ lazy
                       (sprintf "[houdini] final check: valid by its %d pieces"
                          n);
                  `Unsat
              | p :: rest -> (
                  if houdini_budget_spent () then res
                  else
                    let cvc5_first =
                      config.houdini.final_check.cvc5_arrays_exp_first
                    in
                    if cvc5_first && piece_proved_by_cvc5_arrays fenv p then
                      go (k + 1) rest
                    else
                    match check_piece_dumped ~timeout:(timeout_for p) fenv p
                    with
                    | `Unsat -> go (k + 1) rest
                    | _ when (not cvc5_first) && piece_proved_by_cvc5_arrays fenv p ->
                        go (k + 1) rest
                    | _ ->
                        Debug.print
                        @@ lazy
                             (sprintf
                                "[houdini] final check: piece %d of %d not \
                                 proved: %s"
                                k n (Formula.str_of p));
                        res)
            in
            go 1 ps)
    | _ -> res

  (* [houdini.final_check.seq_head_witnesses]: the instances of [phi] at
     sequence witnesses, in the order to be asked, at most [limit]
     ([SeqHeadInstances.of_clause], whose contract is that each instance
     implies [phi]) *)
  let seq_head_instances ?limit phi = SeqHeadInstances.of_clause ?limit phi

  (* with COAR_DUMP_SEQ_HEAD=<file>: one record per final-check clause
     left undecided, written to [<file>.<pid>] (one file per process, since
     the raced copies run at once), headed by the run and the answer; an
     instrument *)
  let dump_seq_head tag phi =
    match Sys.getenv "COAR_DUMP_SEQ_HEAD" with
    | None | Some "" -> ()
    | Some file ->
        Out_channel.with_file
          (sprintf "%s.%d" file (Common.ForkGuard.self_pid ()))
          ~append:true
          ~f:(fun oc ->
            Out_channel.output_string oc
              (sprintf "%s\trun=%s\tpid=%d\t%s\n" tag (houdini_run_label ())
                 (Common.ForkGuard.self_pid ()) (Formula.str_of phi)))

  let houdini_final_seq_head fenv phi res =
    (match res with
    | `Timeout | `Unknown _ ->
        dump_seq_head
          (match res with `Timeout -> "UNDECIDED-timeout" | _ -> "UNDECIDED-unknown")
          phi
    | _ -> ());
    (* only a clause the solver gave up on ([`Unknown], an incomplete
       instantiation, the case the instances supply a witness for); a clause
       whose question ran out of time is not instantiated: each instance is
       a question of about the same size, and on a file where such a clause
       was instantiated two instances took the remaining 150 s of the run
       without a proof, while the copy answered without them *)
    match res with
    | `Unknown _ when config.houdini.final_check.seq_head_witnesses -> (
        match seq_head_instances phi with
        | [] -> res
        | insts ->
            Common.PhaseTime.event_here
              ("houdini-final-seq-head-asked/" ^ houdini_run_label ());
            (* the instances one at a time, each a question of its own (one
               question holding the disjunction of them all was left
               undecided), each also by its pieces; the first proof ends it,
               and the pre-pass's budget bounds the whole *)
            let rec ask = function
              | [] -> res
              | _ when houdini_budget_spent () -> res
              | inst :: rest -> (
                  dump_seq_head "INSTANCE" inst;
                  let r =
                    check_clause_nonparam ~timeout:(timeout_for inst) fenv inst
                  in
                  match houdini_final_by_pieces fenv inst r with
                  | `Unsat ->
                      Common.PhaseTime.event_here
                        ("houdini-final-seq-head-proved/" ^ houdini_run_label ());
                      `Unsat
                  | _ -> ask rest)
            in
            ask insts)
    | _ -> res

  let houdini_final_retry fenv phi res =
    let res = houdini_final_seq_head fenv phi res in
    let res = houdini_final_by_pieces fenv phi res in
    match (config.houdini.final_check.retry_ms, res) with
    | Some ms, `Timeout -> (
        incr (fst houdini_final_retries);
        let neg_phi = negation_asked phi in
        let started = Common.Clock.now_float () in
        let r =
          PCSatCommon.ForkedQuery.valid_within ~ms (fun () ->
              match
                Z3Smt.Z3interface.check_sat ~id ~timeout:None fenv [ neg_phi ]
              with
              | `Unsat -> `Valid
              | `Sat _ -> `Invalid ()
              | `Timeout -> `Timeout
              | `Unknown r -> `Unknown r)
        in
        Debug.print
        @@ lazy
             (sprintf "[houdini] final check: a timed-out clause asked again: %s in %.3f s (budget %d ms)"
                (match r with
                | `Valid -> "valid"
                | `Timeout -> "killed or timeout"
                | `Unknown r -> "undecided, " ^ r)
                (elapsed_since started) ms);
        match r with
        | `Valid ->
            incr (snd houdini_final_retries);
            `Unsat
        | _ -> res)
    | _ -> res

  let houdini_round ~record ~budget_ms fenv clauses =
    let saved = !in_houdini_seq_instantiation in
    in_houdini_seq_instantiation := config.houdini.questions.seq_instantiation;
    (fun f ->
      Exn.protect ~f ~finally:(fun () -> in_houdini_seq_instantiation := saved))
    @@ fun () ->
    with_houdini_deadline ~budget_ms @@ fun () ->
    (* [attempt] runs once, or twice under
       [houdini.final_check.redo_dropping_kept]: the second time with
       [houdini_redo_dropping] set, inside the round's deadline (a nested
       [with_houdini_deadline] keeps the earlier deadline) *)
    let rec attempt () =
    match houdini_fixed_point ~budget_ms fenv clauses with
    | None -> `Not_applicable
    | Some cand when !houdini_partial_run ->
        (* [houdini.beside_other_kinds]: the fixed point over the ordinary
           unknowns is a strengthening, not a solution (the other unknowns
           stand at [true], which is no certificate for their kind), so it is
           not checked as one; it is kept only when the last pass proved every
           atom it holds -- an atom kept undecided would make [I] unproved,
           and a candidate conjoined with it could then be refuted where the
           synthesizer's own candidate is not, which teaches the synthesizer
           nothing *)
        let proved =
          (not !houdini_pass_kept_undecided)
          && List.is_empty !houdini_kept_undecided_atoms
        in
        let kinds = PCSP.Problem.kind_map_of APCSP.problem in
        let ordinary =
          Map.Poly.filter_keys (CandSol.to_subst cand) ~f:(fun p ->
              match Map.Poly.find kinds p with
              | Some Kind.Ord | None -> true
              | Some _ -> false)
        in
        let nontrivial =
          Map.Poly.filter ordinary ~f:(fun t ->
              let _, body = Logic.Term.let_lam t in
              not (Logic.BoolTerm.is_true body))
        in
        if proved && not (Map.Poly.is_empty nontrivial) then (
          houdini_strengthening :=
            Map.Poly.merge !houdini_strengthening nontrivial
              ~f:(fun ~key:_ -> function
              | `Left t | `Right t -> Some t
              | `Both (a, b) ->
                  let xs, a' = Logic.Term.let_lam a in
                  let ys, b' = Logic.Term.let_lam b in
                  if List.length xs = List.length ys then
                    let sub =
                      Map.Poly.of_alist_exn
                        (List.map2_exn ys xs ~f:(fun (y, _) (x, _) ->
                             (y, Logic.Term.mk_var x)))
                    in
                    Some
                      (Logic.Term.mk_lambda xs
                         (Logic.BoolTerm.and_of
                            [ a'; Logic.Term.subst sub b' ]))
                  else Some a);
          Common.PhaseTime.event "houdini-beside-other-kinds/strengthening";
          Debug.print
          @@ lazy
               (sprintf
                  "[houdini] beside unknowns of another kind: the fixed point \
                   over the ordinary unknowns strengthens every later \
                   candidate:\n%s"
                  (CandSol.str_of
                     ( Map.Poly.empty,
                       Set.filter (snd cand) ~f:(fun ((p, _), _) ->
                           Map.Poly.mem nontrivial p) ))))
        else (
          Common.PhaseTime.event
            (if proved then "houdini-beside-other-kinds/trivial"
             else "houdini-beside-other-kinds/unproved");
          Debug.print
          @@ lazy
               (sprintf
                  "[houdini] beside unknowns of another kind: no \
                   strengthening (%s)"
                  (if proved then "every ordinary unknown at true"
                   else "an atom was kept undecided")));
        `Not_applicable
    | Some cand ->
        (* whether the pass that changed nothing kept an atom it never proved:
           read before the final check, which asks no fixed point question *)
        let kept_last = !houdini_pass_kept_undecided in
        let recorded = ref [] in
        let cexs =
          Common.PhaseTime.with_phase "final" @@ fun () ->
          houdini_in_final := true;
          Exn.protect
            ~finally:(fun () -> houdini_in_final := false)
            ~f:(fun () ->
              (* with COAR_HOUDINI_FAMILY_LOG set: a final check that ends
                 by an exception says so, since a raced copy swallows it;
                 the exception goes on unchanged *)
              (fun f ->
                try f ()
                with e ->
                  if houdini_family_log then (
                    Out_channel.output_string stderr
                      (sprintf
                         "houdini-final-raised: pid=%d run=%s exn=%s bt=%s\n"
                         (Common.ForkGuard.self_pid ()) (houdini_run_label ())
                         (String.prefix (Exn.to_string e) 300)
                         (String.prefix
                            (String.tr ~target:'\n' ~replacement:'|'
                               (Printexc.get_backtrace ()))
                            1500));
                    Out_channel.flush stderr);
                  raise e)
              @@ fun () ->
              find_all_counterexamples
                ~record:(fun ex sub -> recorded := (ex, sub) :: !recorded)
                ~stop:houdini_budget_spent
                ~retry_undecided:(houdini_final_retry fenv)
                (* the goals only when the last pass proved every head
                   question; a pass that kept an undecided atom proved
                   nothing about the clauses whose heads hold it, so they
                   are checked here like the goals (a goals-only check after
                   such a pass reported a fixed point whose kept atoms were
                   not inductive, and so answered an unsatisfiable problem
                   [sat]) *)
                (if
                   config.houdini.final_check.goals_only
                   && not !houdini_pass_kept_undecided
                 then
                   Set.filter clauses ~f:(fun ((_, ps, _, _) : Clause.t) ->
                       Set.is_empty ps)
                 else (
                   if config.houdini.final_check.goals_only then
                     Common.PhaseTime.event_here
                       "houdini-final-all-clauses-after-kept-undecided";
                   clauses))
                fenv cand)
        in
        let cut_short = houdini_budget_nearly_spent () in
        (* with COAR_HOUDINI_FAMILY_LOG set: one line per final check, naming
           the process, the run (restricted or not), the fixed point's size
           and how many counterexamples the check left; an instrument *)
        if houdini_family_log then (
          Out_channel.output_string stderr
            (sprintf
               "houdini-final: pid=%d run=%s restricted=%b gw=%b cexs=%d \
                cut_short=%b\n"
               (Common.ForkGuard.self_pid ()) (houdini_run_label ())
               (houdini_restricted ())
               !houdini_goal_witness_only (Set.length cexs) cut_short);
          Out_channel.flush stderr);
        (* [houdini.definition_check_ms]: in the restricted run, a final
           check that refuted nothing but left a clause undecided (each of its
           counterexamples the validator's vacuous one, sourced at the dummy
           vertex) hands the fixed point to the solver's check of a
           definition; only its proof is read *)
        let vacuous_only =
          (not (Set.is_empty cexs))
          && Set.for_all cexs ~f:(fun (_, srcs) ->
                 Set.exists srcs ~f:(function
                   | ClauseGraph.Dummy, _ -> true
                   | _ -> false))
        in
        let definition_proved cand =
          match
            (config.houdini.definition_check_ms, current_definition_check ())
          with
          | Some ms, Some check
            when houdini_restricted () && vacuous_only ->
              let sub = CandSol.to_subst cand in
              let p = PCSP.Problem.subst sub APCSP.problem in
              if not (Map.Poly.is_empty (PCSP.Problem.senv_of p)) then false
              else (
                Common.PhaseTime.event "houdini-definition-check/asked";
                let proved =
                  Common.PhaseTime.with_phase "houdini-definition-check"
                  @@ fun () ->
                  try check ~ms p
                  with exn_ when not (Common.Timer.is_async exn_) -> false
                in
                if proved then
                  Common.PhaseTime.event "houdini-definition-check/proved";
                proved)
          | _ -> false
        in
        (* [houdini.restricted_keep_undecided_forall_exists]: the fixed point
           without the atoms it kept undecided is checked first.  Either
           candidate answers only through the check's proof, so trying the
           smaller one first changes which solution is reported, never
           whether a reported one is a solution.  Why first: atoms kept
           undecided are conjuncts the solver could not decide, and a
           definition holding them can be beyond the check where the same
           definition without them is proved in seconds *)
        let reduced_proved () =
          match !houdini_reduced_candidate with
          | Some reduced ->
              Common.PhaseTime.event "houdini-definition-check/reduced";
              if definition_proved reduced then Some reduced else None
          | _ -> None
        in
        if Set.is_empty cexs then (
          Debug.print
          @@ lazy "[houdini] the fixed point satisfies every clause";
          `Solution cand)
        else
          match reduced_proved () with
          | Some reduced ->
              Debug.print
              @@ lazy
                   "[houdini] the fixed point without its atoms kept \
                    undecided, substituted and solved as a definition, is a \
                    solution";
              `Solution reduced
          | None ->
        if definition_proved cand then (
          Debug.print
          @@ lazy
               "[houdini] the fixed point, substituted and solved as a \
                definition, is a solution";
          `Solution cand)
        else if cut_short then (
          Debug.print
          @@ lazy
               "[houdini] budget spent in the final check of the fixed point; \
                nothing is reported";
          `Not_applicable)
        else if
          kept_last && config.houdini.final_check.redo_dropping_kept
          && not !houdini_redo_dropping
        then (
          (* the kept fixed point's counterexamples are not recorded: the
             round's outcome is the second fixed point's *)
          Debug.print
          @@ lazy
               "[houdini] the fixed point kept undecided atoms and is not a \
                solution; computing it again with them dropped";
          Common.PhaseTime.event_here "houdini-final-redo-dropping-kept";
          houdini_redo_dropping := true;
          let outcome =
            Exn.protect ~f:attempt ~finally:(fun () ->
                houdini_redo_dropping := false)
          in
          (match outcome with
          | `Solution _ ->
              Common.PhaseTime.event_here
                "houdini-final-redo-dropping-kept/solution"
          | _ -> ());
          outcome)
        else (
          List.iter (List.rev !recorded) ~f:(fun (ex, sub) -> record ex sub);
          Debug.print
          @@ lazy
               (sprintf
                  "[houdini] the fixed point is not a solution (%d \
                   counterexamples); going on"
                  (Set.length cexs));
          `Counterexamples cexs)
    in
    attempt ()

  (* One round, or two under [houdini.candidates.inclusions.second_round]
     ([HoudiniCandidates.rounds] states which run): round 1 generates no
     inclusion and records no derivation, since its counterexamples are
     dropped whenever they arise (round 2 then runs); each round has its own
     budget, a fresh deadline set by [houdini_round]. *)
  (* [unbounded]: no budget, and yet a pre-pass window.  Whether a question is
     asked inside the pre-pass is read off [houdini_deadline] being set: the
     killed copy for a question that may not return, the memo of decided
     questions, the axiom-first final check's window.  With no deadline at all
     those are silently the outside-the-pre-pass forms, and on a Rust-derived
     [try_fold] the raced copy then asked every quantified question in process
     under a solver timer that does not hold over sequences (one question took
     79 s, the fixed point 165 s).  So an unbounded pre-pass runs under a
     deadline this far away instead -- about eleven days, past any run, and
     within a solver's millisecond budget -- which caps nothing and keeps the
     window. *)
  let houdini_unbounded_window_ms = 1_000_000_000

  let houdini_outcome_once ?(record = fun _ _ -> ()) ?(unbounded = false)
      ?(budget_ms = config.houdini.budget_ms) fenv clauses =
    houdini_last_rounds := 0;
    if Option.is_some budget_ms && PCSatCommon.SolveDeadline.active ()
    then (
      Debug.print
      @@ lazy "[houdini] not run inside a nested solve bounded by a deadline";
      `Not_applicable)
    else
      let budget_ms =
        match budget_ms with
        | None when unbounded -> Some houdini_unbounded_window_ms
        | b -> b
      in
      HoudiniCandidates.rounds ~second_round:houdini_two_rounds
        ~budget_ms
        ~round_budget_ms:(HoudiniConfig.Switch.inclusion_round_budget_ms config.houdini)
        ~round:(fun ~inclusions ~budget_ms ->
          Int.incr houdini_last_rounds;
          if houdini_two_rounds then
            Debug.print
            @@ lazy
                 (sprintf "[houdini] round %d (%s the inclusions)"
                    !houdini_last_rounds
                    (if inclusions then "with" else "without"));
          houdini_with_inclusions := inclusions;
          Exn.protect
            ~finally:(fun () -> houdini_with_inclusions := true)
            ~f:(fun () ->
              houdini_round
                ~record:
                  (if houdini_two_rounds && not inclusions then fun _ _ -> ()
                   else record)
                ~budget_ms fenv clauses))

  (* The pre-pass, preceded by up to two runs over a restricted candidate
     set ([houdini.declared_first]: the declared atoms alone;
     [houdini.goal_witnesses_first]: the goal-witness instances with the
     declared atoms), each answering only with a fixed point that passed the
     ordinary final check.  A restricted run that does not answer leaves
     nothing behind (no counterexample is recorded from it), so the run
     after it is the one it would have been without the switch. *)
  let houdini_outcome_runs ?(record = fun _ _ -> ()) ?(unbounded = false)
      ?(budget_ms = config.houdini.budget_ms) fenv clauses =
    let restricted flag phase found next =
      let first =
        flag := true;
        Exn.protect
          ~finally:(fun () -> flag := false)
          ~f:(fun () ->
            Common.PhaseTime.with_phase phase @@ fun () ->
            houdini_outcome_once ~unbounded ~budget_ms fenv clauses)
      in
      match first with
      | `Solution _ as sol ->
          Debug.print @@ lazy ("[houdini] " ^ found);
          sol
      | `Counterexamples _ | `Not_applicable -> next ()
    in
    let full () =
      houdini_outcome_once ~record ~unbounded ~budget_ms fenv clauses
    in
    let restricted_first () =
      restricted houdini_goal_witness_only "houdini-goal-witnesses-first"
        "the goal-witness instances with the declared atoms are a solution"
        full
    in
    (* [houdini.goal_witnesses_race]: the restricted run raced in a forked
       copy ([PCSatCommon.ParallelRace]) against the full pre-pass, which this
       process runs at once.  Exactly one of them answers: a solution of the
       copy is handed the run (the copy returns it here and goes on as this
       process would have); this process's solution kills the copy; when the
       full pre-pass gives none, the copy is waited for until it has said
       what it found, so its solution is still taken, and the full pre-pass's
       outcome is returned only after it found none.  A copy that cannot be
       started (memory, a domain) leaves the sequential order.  A copy whose
       run raised is no solution either, but is reported, not read as a run
       that found none ([race-copy-raised/houdini-goal-witnesses-race]); the
       process skips nothing for it, the full pre-pass offering the
       goal-witness atoms too. *)
    let raced () =
      match
        PCSatCommon.ParallelRace.start ~site:"houdini-goal-witnesses-race"
          ~final:(function `Solution _ -> true | _ -> false)
          (fun () ->
            houdini_goal_witness_only := true;
            Common.PhaseTime.with_phase "houdini-goal-witnesses-race"
            @@ fun () ->
            match houdini_outcome_once ~unbounded ~budget_ms fenv clauses with
            | `Solution _ as sol ->
                Debug.print
                @@ lazy
                     "[houdini] the goal-witness instances with the declared \
                      atoms are a solution (raced copy)";
                Some sol
            | `Counterexamples _ | `Not_applicable -> None)
      with
      | `Won sol -> sol
      | `Not_started -> restricted_first ()
      | `Racing t -> (
          match full () with
          | `Solution _ as sol ->
              PCSatCommon.ParallelRace.finish t;
              sol
          | other ->
              PCSatCommon.ParallelRace.wait_settled t ~ms:(1 lsl 30);
              PCSatCommon.ParallelRace.finish t;
              other
          | exception e ->
              PCSatCommon.ParallelRace.finish t;
              raise e)
    in
    let after_declared () =
      if
        config.houdini.goal_witnesses_first
        && config.houdini.candidates.goal_witnesses > 0
        && houdini_generates ()
      then
        if config.houdini.goal_witnesses_race then
          (* under [houdini.schedule = Parallel _] this runs inside the
             pre-pass's own raced copy, and a race started in a copy cannot
             hand its winner on (the inherited race's watcher thread does not
             survive the fork); the coordinator races the restricted run
             there as a sibling copy instead ([houdini_restricted_prepass]) *)
          if
            HoudiniConfig.Switch.in_parallel config.houdini
            && HoudiniConfig.Switch.before_synthesis config.houdini
          then full ()
          else raced ()
        else restricted_first ()
      else full ()
    in
    let declared () =
      if config.houdini.declared_first && houdini_generates () then
        restricted houdini_declared_only "houdini-declared-first"
          "the declared atoms alone are a solution" after_declared
      else after_declared ()
    in
    (* [houdini.clause_conjuncts_first] (with the clause-conjunct family on):
       a run over the declared atoms and that family's atoms alone, before
       everything above; contract as the other restricted runs *)
    let found = "the clause conjuncts with the declared atoms are a solution" in
    let rest () =
    if
      config.houdini.clause_conjuncts_first
      && config.houdini.candidates.clause_conjuncts > 0
      && not
           (config.houdini.clause_conjuncts_raced
           && HoudiniConfig.Switch.in_parallel config.houdini
           && HoudiniConfig.Switch.before_synthesis config.houdini)
    then
      if not config.houdini.clause_conjuncts_last then
        restricted houdini_clause_conjuncts_only
          "houdini-clause-conjuncts-first" found declared
      else
        (* [houdini.clause_conjuncts_last]: the same run after everything
           above, only when that did not answer; its outcome replaces the
           earlier one only when it is a solution *)
        match declared () with
        | `Solution _ as sol -> sol
        | other ->
            restricted houdini_clause_conjuncts_only
              "houdini-clause-conjuncts-last" found (fun () -> other)
    else declared ()
    in
    (* [houdini.loop_history_first]: before everything above, a run over the
       declared atoms and the frame, membership and pointwise-membership
       families alone; contract as the other restricted runs *)
    if config.houdini.loop_history_first && houdini_generates () then
      if config.houdini.loop_history_one_at_a_time then (
        (* [houdini.loop_history_one_at_a_time]: one run per pointwise atom;
           the count is learnt from the first run's generation *)
        houdini_pointwise_count := 0;
        let rec one i =
          houdini_pointwise_index := Some i;
          Exn.protect
            ~finally:(fun () -> houdini_pointwise_index := None)
            ~f:(fun () ->
              restricted houdini_loop_history_only
                (sprintf "houdini-loop-history-one-%d" i)
                (sprintf "pointwise atom %d with the frame, the memberships and the goal witnesses is a solution" i)
                (fun () -> `Not_applicable))
          |> function
          | `Solution _ as sol -> sol
          | _ when i + 1 < !houdini_pointwise_count -> one (i + 1)
          | _ -> rest ()
        in
        one 0)
      else
      restricted houdini_loop_history_only "houdini-loop-history-first"
        "the frame, the memberships and the pointwise histories are a solution"
        rest
    else rest ()

  (* The pre-pass ([houdini_outcome_runs]), run first without the candidate
     atoms a caller generated from the input ([PCSP.Params.late_candidate_atoms]:
     MuVal's split disjunctions and universal clauses), then, while no run has
     given a solution, with the generated tiers added one at a time
     ([PCSP.Params.later_candidate_atoms]: clauses of more literals), the last
     run with every tier.  A tier no unknown has an atom in is not given a run
     of its own (it would repeat the run before it).

     Assumes: nothing of [houdini_outcome_runs] but its candidate atoms and
     [houdini_fixed_point]'s re-reading after the fact clauses (which leaves
     the fixed point unchanged) reads [houdini_late_tiers].
     Guarantees: a solution of any run is a fixed point that passed the same
     final check as any other, so it is a solution of the clauses whatever
     atoms it was built from (a Houdini fixed point over a subset of the
     candidates is still inductive); the runs before the last record no
     counterexample, so when they give none the last run is the pre-pass as
     it was without this order -- save that each of its passes re-reads the
     held atoms after the fact clauses, which changes the questions and not
     the fixed point -- and its outcome is returned.  Without generated
     atoms only that one run is made, so a problem with none is untouched;
     with one generated tier the runs are the two made before the tiers
     existed.  The tiers are exact as a search order: the greatest inductive
     subset of a smaller family is contained in that of a larger one, so
     reading a tier later never loses a fixed point the larger family has.
     No budget is introduced: each run gets the budget the pre-pass gets.
     Why: a few declared atoms can make an invariant whose fixed point is
     reached in seconds, while hundreds of generated ones beside them make
     every round of the same fixed point ask about all of them -- a pre-pass
     over six declared atoms that ended in 35 s did not end in 300 s beside
     256 generated ones; and a problem answered by clauses of two literals
     should not pay for the far more numerous clauses of three. *)
  let houdini_outcome ?(record = fun _ _ -> ()) ?(unbounded = false)
      ?(budget_ms = config.houdini.budget_ms) fenv clauses =
    let params = PCSP.Problem.params_of APCSP.problem in
    let tiers = PCSP.Params.generated_tier_count params in
    if tiers = 0 then houdini_outcome_runs ~record ~unbounded ~budget_ms fenv clauses
    else
      let nonempty k =
        not
          (Map.Poly.is_empty
             (List.nth_exn (PCSP.Params.generated_tiers params) (k - 1)))
      in
      (* [k]: the number of generated tiers the run reads, [tiers] the last *)
      let rec run k =
        if k >= tiers then houdini_outcome_runs ~record ~unbounded ~budget_ms fenv clauses
        else if k > 0 && not (nonempty k) then run (k + 1)
        else
          let phase =
            if k = 0 then "houdini-input-atoms-first"
            else sprintf "houdini-generated-tier-%d" k
          in
          let outcome =
            houdini_late_tiers := Some k;
            Exn.protect
              ~finally:(fun () -> houdini_late_tiers := None)
              ~f:(fun () ->
                Common.PhaseTime.with_phase phase @@ fun () ->
                houdini_outcome_runs ~unbounded ~budget_ms fenv clauses)
          in
          match outcome with
          | `Solution _ as sol ->
              Common.PhaseTime.event (phase ^ "/solved");
              Debug.print
              @@ lazy
                   (if k = 0 then
                      "[houdini] the atoms without the generated ones are a solution"
                    else
                      sprintf
                        "[houdini] the atoms with the first %d generated tier(s) \
                         are a solution"
                        k);
              sol
          | `Counterexamples _ | `Not_applicable ->
              Common.PhaseTime.event (phase ^ "/unsolved");
              run (k + 1)
      in
      run 0

  let houdini_candidate fenv clauses : CandSol.t option =
    match houdini_outcome fenv clauses with
    | `Solution cand -> Some cand
    | `Counterexamples _ | `Not_applicable -> None

  (* the recorder every validation counterexample goes through *)
  let record_in vs ex sub =
    VersionSpace.record_derivation vs ex ~rule:"instance" ~subst:(Some sub)

  (* A counterexample as it enters the example set: normalised, with its
     derivation copied onto the normal form, exactly as the counterexamples
     of a rejected sampled candidate are *)
  let normalize_counterexamples vs cexs =
    let unknowns = Map.key_set @@ PCSP.Problem.senv_of APCSP.problem in
    Set.Poly.map cexs ~f:(fun (ex, srcs) ->
        let ex' = ExClause.normalize_params unknowns @@ ExClause.normalize ex in
        VersionSpace.copy_derivation vs ~from:ex ~to_:ex';
        (ex', srcs))

  (* the pre-pass runs at most once per solve, before the first synthesis or
     inside the first validation *)
  let houdini_done = ref false

  (* Asked by the coordinator once, before the first synthesis.  [None]: the
     loop starts as it would have (the switch is off, the pre-pass has run, the
     state is not a continuing one, there is nothing to try, or the fixed point
     is not a solution and no feedback is asked for).  [Some (Sat sol)]: the
     fixed point is a solution.  [Some (Continue ...)]: the version space with
     the fixed point's counterexamples added as examples, which the phases
     following validation are to process before the first synthesis. *)
  (* What the pre-pass's outcome makes of the version space [vs] before the
     first synthesis: the answer for a solution; with
     [houdini.feedback_counterexamples], [vs] with exactly the outcome's
     counterexamples added (normalised as a validation round's are) and nothing
     else; otherwise [None], leaving [vs] untouched. *)
  let state_of_houdini_outcome vs = function
    | `Solution sol ->
        Debug.print
        @@ lazy "*** a genuine solution is found (houdini, before synthesis): ";
        Debug.print @@ lazy (CandSol.str_of sol);
        Some (State.Sat sol)
    | `Counterexamples cexs when config.houdini.feedback_counterexamples ->
        let examples = normalize_counterexamples vs cexs in
        Debug.print
        @@ lazy
             (sprintf
                "[houdini] %d counterexamples of the fixed point added before \
                 the first synthesis"
                (Set.length examples));
        Some (State.of_examples vs examples)
    | `Counterexamples _ | `Not_applicable -> None

  let run_houdini_prepass (e : State.u) : State.u option =
    if (not (HoudiniConfig.Switch.before_synthesis config.houdini)) || !houdini_done then None
    else
      match e with
      | State.Continue (vs, ()) -> (
          houdini_done := true;
          let clauses =
            Set.union (PCSP.Problem.clauses_of APCSP.problem)
            @@ Set.Poly.of_list
            @@ Hash_set.to_list vs.learned_clauses
          in
          state_of_houdini_outcome vs
          @@ houdini_outcome ~record:(record_in vs) vs.fenv clauses)
      | _ -> None

  let houdini_in_parallel =
    (HoudiniConfig.Switch.in_parallel config.houdini) && (HoudiniConfig.Switch.before_synthesis config.houdini)

  (* Run in the forked copy of [houdini.schedule = Parallel _] (the process never calls
     it; it only skips the sequential forms).  Contract: [Some (Sat sol)] for
     a fixed point the ordinary check showed every clause to hold for -- the
     outcome the sequential pre-pass reports as [Sat]; [Some st] with [st] the
     state [state_of_houdini_outcome] makes of a failed fixed point's
     counterexamples, only with [houdini.feedback_counterexamples] and only
     when the outcome came within [houdini.budget_ms] of the pre-pass's start
     (the sequential budget; always, when that is [None]); [None] otherwise.
     So every non-[None] result is a state the sequential pre-pass under
     [houdini.budget_ms] could have returned, or a solution found later, and
     the copy that goes on with it runs what the sequential mode runs.  A
     late failed fixed point gives [None]: taking over then would discard the
     loop's progress for examples the sequential mode would not have had. *)
  let parallel_prepass ~in_process (e : State.u) : State.u option =
    if !houdini_done then None
    else (
      houdini_done := true;
      match e with
      | State.Continue (vs, ()) ->
          let clauses =
            Set.union (PCSP.Problem.clauses_of APCSP.problem)
            @@ Set.Poly.of_list
            @@ Hash_set.to_list vs.learned_clauses
          in
          let in_process_ms =
            if in_process then config.houdini.in_process_budget_ms else None
          in
          let unbounded =
            Option.is_none in_process_ms
            && HoudiniConfig.Switch.parallel_unbounded config.houdini
          in
          let budget_ms =
            match in_process_ms with
            | Some _ as b -> b
            | None -> (
                if unbounded then None
                else
                  match HoudiniConfig.Switch.parallel_budget_ms config.houdini with
                  | Some _ as b -> b
                  | None -> config.houdini.budget_ms)
          in
          if in_process then
            Common.PhaseTime.event
              (if Option.is_some in_process_ms then "houdini-in-process/budgeted"
               else "houdini-in-process/copy-budget");
          let started = Common.Clock.now_ns () in
          let outcome =
            houdini_outcome ~record:(record_in vs) ~unbounded ~budget_ms vs.fenv
              clauses
          in
          let in_sequential_budget =
            match config.houdini.budget_ms with
            | None -> true
            | Some ms ->
                Time_ns.Span.(
                  Time_ns.diff (Common.Clock.now_ns ()) started <= of_int_ms ms)
          in
          (match outcome with
          | `Counterexamples _ when not in_sequential_budget ->
              Debug.print
              @@ lazy
                   "[houdini] in parallel: the fixed point is not a solution \
                    and came after the sequential budget; nothing fed back"
          | _ -> ());
          (match outcome with
          | `Solution sol ->
              Debug.print
              @@ lazy "*** a genuine solution is found (houdini, in parallel): ";
              Debug.print @@ lazy (CandSol.str_of sol)
          | _ -> ());
          (match outcome with
          | `Not_applicable
            when (not in_process)
                 && not (Map.Poly.is_empty !houdini_strengthening) ->
              (* [houdini.beside_other_kinds]: the strengthening lives in
                 this copy only (a term does not survive [Marshal]), so the
                 copy takes the run over with the version space it was
                 forked with, and every candidate it validates from here on
                 is conjoined with it; the loop's progress in the process
                 meanwhile is discarded, whenever the fixed point came *)
              Common.PhaseTime.event "houdini-beside-other-kinds/copy-takes-over";
              Some e
          | _ ->
          if in_sequential_budget then state_of_houdini_outcome vs outcome
          else (
            match outcome with
            | `Solution sol -> Some (State.Sat sol)
            | `Counterexamples _ | `Not_applicable -> None))
      | _ -> None)

  let houdini_parallel_prepass e = parallel_prepass ~in_process:false e

  (* the same pre-pass run in the process because its copy was not started:
     under [houdini.in_process_budget_ms] when that is set, otherwise exactly
     [houdini_parallel_prepass] *)
  let houdini_parallel_prepass_in_process e =
    parallel_prepass ~in_process:true e

  (* [houdini.goal_witnesses_race] under [houdini.schedule = Parallel _]:
     whether the coordinator races the restricted run in a copy of its own,
     beside the pre-pass's copy *)
  let houdini_restricted_race =
    houdini_in_parallel && config.houdini.goal_witnesses_first
    && config.houdini.goal_witnesses_race
    && config.houdini.candidates.goal_witnesses > 0

  (* Run in that copy (the process never calls it).  Contract: [Some (Sat
     sol)] only for a fixed point of the restricted run (the goal-witness
     instances with the declared atoms) that passed the ordinary final check
     or [houdini.definition_check_ms]'s solve as a definition -- the solutions
     the pre-pass itself reports -- and [None] otherwise; no counterexample
     is fed back. *)
  let houdini_restricted_prepass (e : State.u) : State.u option =
    match e with
    | State.Continue (vs, ()) -> (
        let clauses =
          Set.union (PCSP.Problem.clauses_of APCSP.problem)
          @@ Set.Poly.of_list
          @@ Hash_set.to_list vs.learned_clauses
        in
        let budget_ms =
          if HoudiniConfig.Switch.parallel_unbounded config.houdini then None
          else
            match HoudiniConfig.Switch.parallel_budget_ms config.houdini with
            | Some _ as b -> b
            | None -> config.houdini.budget_ms
        in
        houdini_done := true;
        houdini_goal_witness_only := true;
        match
          Common.PhaseTime.with_phase "houdini-goal-witnesses-race" @@ fun () ->
          houdini_outcome_once
            ~unbounded:(HoudiniConfig.Switch.parallel_unbounded config.houdini)
            ~budget_ms vs.fenv clauses
        with
        | `Solution sol ->
            Debug.print
            @@ lazy
                 "*** a genuine solution is found (houdini, goal-witness \
                  instances, raced): ";
            Debug.print @@ lazy (CandSol.str_of sol);
            Some (State.Sat sol)
        | `Counterexamples _ | `Not_applicable -> None)
    | _ -> None
  (* [houdini.clause_conjuncts_raced] (with [clause_conjuncts_first], the
     clause-conjunct family on and the [Parallel] schedule): the restricted
     run over the declared atoms and the clause conjuncts, as the coordinator
     races it in a forked copy of its own beside the pre-pass copy.  [Some
     (Sat sol)] only for a fixed point that passed the final check (or the
     definition check); [None] otherwise, so the copy then ends without
     touching the loop.  [None] (no such copy) when not configured.  The
     copy's pre-pass is unbounded as the pre-pass copy's is under
     [Parallel Unbounded], and bounded by that schedule's budget otherwise. *)
  let houdini_restricted_raced_prepass : (State.u -> State.u option) option =
    if
      config.houdini.clause_conjuncts_raced
      && config.houdini.clause_conjuncts_first
      && config.houdini.candidates.clause_conjuncts > 0
      && houdini_in_parallel
    then
      Some
        (fun (e : State.u) ->
          match e with
          | State.Continue (vs, ()) -> (
              let clauses =
                Set.union (PCSP.Problem.clauses_of APCSP.problem)
                @@ Set.Poly.of_list
                @@ Hash_set.to_list vs.learned_clauses
              in
              let budget_ms =
                if HoudiniConfig.Switch.parallel_unbounded config.houdini then
                  None
                else
                  match HoudiniConfig.Switch.parallel_budget_ms config.houdini with
                  | Some _ as b -> b
                  | None -> config.houdini.budget_ms
              in
              let run () =
                houdini_clause_conjuncts_only := true;
                Exn.protect
                  ~finally:(fun () -> houdini_clause_conjuncts_only := false)
                  ~f:(fun () ->
                    Common.PhaseTime.with_phase "houdini-clause-conjuncts-raced"
                    @@ fun () ->
                    houdini_outcome_once
                      ~unbounded:
                        (HoudiniConfig.Switch.parallel_unbounded config.houdini)
                      ~budget_ms vs.fenv clauses)
              in
              let solved = function
                | `Solution sol ->
                    Common.PhaseTime.event_here
                      "houdini-clause-conjuncts-raced-solution";
                    Some (State.Sat sol)
                | `Counterexamples _ | `Not_applicable -> None
              in
              match solved (run ()) with
              | Some _ as sol -> sol
              | None
                when config.houdini.clause_conjuncts_run_second_pass
                     && config.houdini.clause_conjuncts_run_reached_history
                     && !houdini_cc_reached_available ->
                  (* [houdini.clause_conjuncts_run_second_pass]: the run
                     failed without the reached-history atoms, and some
                     unknown has some; the generation is redone with them
                     and the run made once more, in this copy *)
                  Common.PhaseTime.event_here "houdini-cc-run-second-pass";
                  houdini_cc_second_pass := true;
                  houdini_generated_cache := None;
                  Exn.protect
                    ~finally:(fun () -> houdini_cc_second_pass := false)
                    ~f:(fun () -> solved (run ()))
              | None -> None)
          | _ -> None)
    else None

  (* The eager form: before the first round, unless the pre-pass is lazy. *)
  let houdini_before_synthesis (e : State.u) : State.u option =
    if houdini_in_parallel then None
    else
    match HoudiniConfig.Switch.after_ms config.houdini with
    | Some _ -> None
    | None -> run_houdini_prepass e

  (* The lazy form: at a later round boundary, once [t] milliseconds have passed.
     [run_houdini_prepass] sets [houdini_done], so it runs at most once, and
     not at all once the pre-pass inside the first validation has run. *)
  let houdini_at_round_boundary ~elapsed_s (e : State.u) : State.u option =
    match HoudiniConfig.Switch.after_ms config.houdini with
    | Some _ when houdini_in_parallel -> None
    (* [t] is in milliseconds; [of_int t / 1000.] is exact for every [t] a
       whole number of seconds, so the old seconds-valued test is unchanged *)
    | Some t when Float.(elapsed_s >= of_int t / 1000.) ->
        Debug.print
        @@ lazy
             (sprintf "[houdini] lazy pre-pass at a round boundary, %.1f s in"
                elapsed_s);
        run_houdini_prepass e
    | _ -> None

  (* whether the clause-conjunct family is offered only in the restricted run
     ([houdini.clause_conjuncts_restricted_only]): with
     [houdini_restricted_raced_prepass], the copy that runs it is then the
     only place the family is searched *)
  let houdini_restricted_only =
    config.houdini.clause_conjuncts_restricted_only
    && Option.is_some houdini_restricted_raced_prepass

  let houdini_seq_instantiation = config.houdini.questions.seq_instantiation
end
