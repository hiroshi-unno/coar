(* MuVal: validity checking for muCLP, fixpoint logic over first-order theories,
   by reduction to predicate constraint solving.  The problem is simplified,
   existential quantifiers are Skolemised, and the result is reduced to a pfwCSP
   whose well-founded predicates stand for the least fixpoints (or, with the
   parity-progress-measure reduction, for the alternation) and handed to a
   constraint solver: a solution proves the query valid and a refutation proves
   it invalid.  The dual problem (the negated query) is solved the same way and
   its verdict flipped.  The [task] chooses proving, disproving, both in
   parallel domains, or both with learned partial solutions exchanged between
   the primal and the dual run, the method of Hiroshi Unno, Tachio Terauchi, Yu
   Gu and Eric Koskinen, "Modular Primal-Dual Fixpoint Logic Solving for
   Temporal Verification", POPL 2023.  [solve_pcsp] reads a CHC problem as a
   muCLP query and solves that; it refuses every predicate kind but the ordinary
   one, since a fixpoint problem cannot carry it, and its [sat] carries no
   solution.  [solve_qfl] is the quantitative solver. *)
open Core
open Common
open Common.Ext
open Common.Util
open Common.Combinator
open Ast
open Ast.LogicOld
open Preprocessing

(* Exchange counts belong to one public solve.  The coordinator and any work
   it starts share the same table, while sibling solves install independent
   tables. *)
module SendRecords = struct
  type t = {
    lock : Stdlib.Mutex.t;
    counts : (int option, int) Hashtbl.Poly.t;
  }

  let create () =
    { lock = Stdlib.Mutex.create (); counts = Hashtbl.Poly.create () }

  let key : t Domain.DLS.key =
    Domain.DLS.new_key ~split_from_parent:Fn.id create

  let reset () = Domain.DLS.set key (create ())

  let set id n =
    let t = Domain.DLS.get key in
    Stdlib.Mutex.protect t.lock (fun () ->
        Hashtbl.Poly.set t.counts ~key:id ~data:n)

  let incr id =
    let t = Domain.DLS.get key in
    Stdlib.Mutex.protect t.lock (fun () ->
        Hashtbl.Poly.update t.counts id ~f:(function
          | None -> 1
          | Some n -> n + 1))

  let find id =
    let t = Domain.DLS.get key in
    Stdlib.Mutex.protect t.lock (fun () -> Hashtbl.Poly.find t.counts id)
end

module Make (Cfg : Config.ConfigType) = struct
  let config = Cfg.config

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  (** validity checking for muCLP *)

  (* [use_dwf = false] is MuVal's method, not a choice a configuration makes,
     which is why it is fixed here rather than read from [config]: each least
     fixpoint becomes a [WF] unknown over the copied arguments of a recursive
     call, solved by PCSat's well-founded template, whose every instance is a
     ranking function and so well-founded by construction.  MuStrat builds
     the same reducer with [true] because its strategy refinement reads the
     rank unknowns back as [DWF] keys and disjoins pieces onto them.  The
     parity-progress-measure reduction does not read the flag. *)
  module Reducer = MuCLP.Reducer.Make (
    struct
      let config =
        MuCLP.Reducer.Config.
          {
            verbose = config.verbose;
            use_dwf = false;
            reduction = config.fixpoint_reduction;
          }
    end :
      MuCLP.Reducer.Config.ConfigType)

  (* [ad_primal_reduction]: the reduction of the second primal of
     [alternation_depth_primal], or [None] when that primal is not to run.  It
     is the configured reduction with the loop-hierarchy priorities carried as
     a switch ([First_shape_failure]): every family is then generated with
     alternation depth's priorities, exactly as with [loop_levels] off, and a
     family whose two priority functions differ is marked by its switch, which
     [pfwcsp_of] removes before the search and reads as "this primal differs
     from the loop-level one". *)
  let ad_primal_reduction =
    match (config.task, config.fixpoint_reduction) with
    | ( Config.ParallelExc,
        MuCLP.Reducer.Config.Parity_progress_measure
          ({ alternation_depth = true; loop_levels = true; _ } as ppm) )
      when config.alternation_depth_primal ->
        Some
          (MuCLP.Reducer.Config.Parity_progress_measure
             {
               ppm with
               loop_levels_from = MuCLP.Reducer.Config.First_shape_failure;
             })
    | _ -> None

  module ReducerAD = MuCLP.Reducer.Make (
    struct
      let config =
        MuCLP.Reducer.Config.
          {
            verbose = config.verbose;
            use_dwf = false;
            reduction =
              Option.value ad_primal_reduction
                ~default:config.fixpoint_reduction;
          }
    end :
      MuCLP.Reducer.Config.ConfigType)

  module Qelim = MuCLP.Qelim.Make (struct
    let config = config.qelim
  end)

  (* The Skolemising elimination, exact for every sort: what [check] uses
     when [config.qelim] asks for a stepping one ([Mu], [Mu'], [Mus], [Nu])
     that cannot state the problem's existentials. *)
  module Qelim_skolem = MuCLP.Qelim.Make (struct
    let config = { config.qelim with elimination = MuCLP.Qelim.SkolemPred }
  end)

  (* [stepping_elim_applies muclp]: whether every existential binder of
     [muclp]'s query and bodies, read in negation normal form (where the
     eliminator reads them), has a sort the stepping eliminations can walk:
     an integer, or a bit-vector, which they read over the integers.  They
     search for a witness by adding and subtracting the integer one, so a
     real or Boolean binder gives an ill-sorted problem: [exists r : real.
     r + r = 1 /\ P r] stopped MuVal with an uncaught failure of the
     polynomial normaliser under a [Nu] elimination. *)
  let stepping_elim_applies muclp =
    let rec ok = function
      | Formula.Bind (Formula.Exists, senv, body, _) ->
          List.for_all senv ~f:(fun (_, sort) ->
              match sort with T_int.SInt | T_bv.SBV _ -> true | _ -> false)
          && ok body
      | Formula.Bind (_, _, body, _)
      | Formula.UnaryOp (_, body, _)
      | Formula.LetFormula (_, _, _, body, _)
      | Formula.LetRec (_, body, _) ->
          ok body
      | Formula.BinaryOp (_, phi1, phi2, _) -> ok phi1 && ok phi2
      | Formula.Atom _ -> true
    in
    List.for_all
      (muclp.MuCLP.Problem.query
      :: List.map muclp.preds ~f:(fun (pred : MuCLP.Pred.t) -> pred.body))
      ~f:(Formula.nnf_of >> ok)

  (* whether the side that answers keeps what the certificate is written from *)
  let want_certificate =
    match config.print_certificates with
    | Config.No_certificates -> false
    | Unchecked_certificates | Checked_certificates -> true

  (* The primal's constraint solver; when a certificate is wanted, a PCSat
     one records a definition for every predicate its preprocessor resolves
     away ([witness.sat]).  Without it such a predicate has no entry of its
     own in the solution, and the certificate's invariant for it would be
     missing or wrong: a function called with a constant argument (an
     assertion helper applied to [0] and [1]) is resolved into its callers,
     and the post-fixpoint check of the whole assignment then fails on it,
     withholding every invariant.  The definitions are built only when the
     answer is assembled, so the verdict and the search are those of the
     configuration as written. *)
  let pcsp_solver ~primal =
    let open Or_error in
    ExtFile.unwrap
      (if primal then config.pcsp_solver_primal else config.pcsp_solver_dual)
    >>= fun cfg ->
    let cfg =
      match cfg with
      | PCSPSolver.Config.PCSat c when primal && want_certificate ->
          PCSPSolver.Config.PCSat
            { c with witness = { c.witness with sat = true } }
      | cfg -> cfg
    in
    PCSPSolver.Solver.(
      Ok
        (module Make (struct
          let config = cfg
        end) : SolverType))

  let optimizer_cfg = ExtFile.unwrap config.optimizer

  (* [branch_conjunctive ~side muclp]: with [branch_conjunctive], [muclp]
     with its branches written as disjunctions rewritten as conjunctions
     ([MuCLP.Util.branch_conjunctive_problem], an equivalence), under a phase
     of its own and with one stderr line counting them; without it, [muclp]
     itself, and with [COAR_ACT_CENSUS] set an act census of whether the
     rewrite would have changed anything *)
  let branch_conjunctive ~side muclp =
    if config.branch_conjunctive then (
      let muclp, rewritten =
        Common.PhaseTime.with_phase "branch-conjunctive" @@ fun () ->
        MuCLP.Util.branch_conjunctive_problem muclp
      in
      Out_channel.eprintf "[branch-conjunctive] side=%s rewritten=%d\n%!" side
        rewritten;
      muclp)
    else (
      if Common.ActCensus.on () then (
        let _, rewritten = MuCLP.Util.branch_conjunctive_problem muclp in
        if rewritten > 0 then Common.ActCensus.note "branch_conjunctive");
      muclp)

  (* [preprocess ?erased_constants muclp]: the optimized problem (with
     [branch_conjunctive], its branches rewritten as conjunctions); with
     [erased_constants], the argument positions the optimizer removed as
     constant are added to it (see [MuCLP.Optimizer.OptimizerType]) *)
  let preprocess ?(id = None) ?(elim_forall = true) ?(elim_exists = true)
      ?(elim_pvar_args = true) ?(no_passthrough = false) ?erased_constants
      muclp =
    let open Or_error in
    optimizer_cfg >>= fun optimizer_cfg ->
    (* [no_passthrough]: the configured optimizer with only the predicates
       called once inlined (an inlining withheld never changes a fixpoint) *)
    let optimizer_cfg =
      if no_passthrough then
        {
          optimizer_cfg with
          MuCLP.Optimizer.Config.inline_cycle_passthrough =
            MuCLP.Optimizer.Config.No_passthrough;
        }
      else optimizer_cfg
    in
    Ok (MuCLP.Optimizer.make optimizer_cfg)
    >>= fun (module Optimizer : MuCLP.Optimizer.OptimizerType) ->
    (* always: a predicate applied without a definition would otherwise reach
       the reducer, which dies on its arity lookup with an internal error that
       does not say the input is at fault; the check is one pass over the
       problem's formulas *)
    let muclp =
      Common.PhaseTime.with_phase "muval-check-problem" @@ fun () ->
      MuCLP.Problem.check_problem muclp
    in
    Debug.print ~id
    @@ lazy (sprintf "before optimization: %s\n" @@ MuCLP.Problem.str_of muclp);
    (* with COAR_SHARE_CENSUS set, the sharing of the muCLP before and after
       each step of the optimization (an instrument: prints only) *)
    Common.DagCensus.report "muval-optimize: input" muclp;
    (* [optimizer_shared_simplify]: the whole optimization inside one
       sharing scope of the simplifier; the same problem, only more shared
       (see the field) *)
    let shared_scope f =
      if config.optimizer_shared_simplify then (
        Atomic.set Evaluator.share_simplify_terms true;
        Atomic.set LogicOld.share_elim_let true;
        let hits0 = Atomic.get LogicOld.shared_memo_hits in
        let res =
          Evaluator.with_shared_simplify_scope @@ fun () ->
          LogicOld.with_let_pass_scope f
        in
        (* the firing event (an instrument): a stored image was served *)
        if Atomic.get LogicOld.shared_memo_hits > hits0 then
          Common.PhaseTime.event "optimizer-shared-fire";
        res)
      else f ()
    in
    let muclp =
      Common.PhaseTime.with_phase "muval-optimize" @@ fun () ->
      shared_scope @@ fun () ->
      (* the free variables of a formula read once per shared node
         ([LogicOld.with_shared_tvs]): exact, and the optimizer asks them of
         every quantifier's body in a problem its inlining shares *)
      LogicOld.with_shared_tvs @@ fun () ->
      let muclp = MuCLP.Problem.simplify muclp in
      Common.DagCensus.report "muval-optimize: after simplify" muclp;
      Optimizer.f ~id ~elim_forall ~elim_exists ~elim_pvar_args ?erased_constants
        muclp
    in
    Common.DagCensus.report "muval-optimize: output" muclp;
    Debug.print ~id
    @@ lazy (sprintf "after optimization: %s\n" @@ MuCLP.Problem.str_of muclp);
    Ok (branch_conjunctive ~side:"primal" muclp)

  (* [reduction_stats ~side ~muclp pfwcsp]: one line describing the parity
     unknowns of [pfwcsp], read off its kind map.  A family is one [Kind.nwf]
     (one per strongly connected component reduced, or one for the whole
     problem); its ranked predicates are the tags its relations relate, and
     each holds [max_pri] ranking functions, shared by every relation of the
     family that mentions it, over that predicate's arguments.  [named_parts]
     counts the unknowns that name a part of a clause and that no elimination
     may remove (those [name_multiplied_parts] added), with their arities
     summed.  The last fields describe [muclp], the problem the reduction
     received ([Reducer.scc_alternation_depths]): its [predicates]; [sccs],
     the strongly connected components of its call graph, an acyclic single
     predicate included; [nontrivial_sccs], those with a cycle; [ranked_sccs],
     the nontrivial ones holding a least-fixpoint predicate (on this side);
     [alternation_depth], the largest alternation depth of a predicate, each
     computed within its component (0 without predicates), a [MuOrNu]
     predicate adding no alternation, so that a problem and its dual report
     the same value; [ad_per_scc], each nontrivial component's largest one,
     [/]-separated ([-] for none); [alternation_depth_as_nu], the largest
     with [MuOrNu] read as [Nu], the reading the reduction assigns priorities
     from where it reads the alternation depth.  These are fields of the
     problem, whatever the reduction configured. *)
  let reduction_stats ~side ~muclp pfwcsp =
    let fams =
      Map.Poly.fold (PCSP.Problem.kind_map_of pfwcsp) ~init:Map.Poly.empty
        ~f:(fun ~key:_ ~data acc ->
          match data with
          | Kind.Parity (nwf, (l, r)) ->
              Map.Poly.update acc (Ident.name_of_tvar nwf.Kind.name)
                ~f:(function
                | None -> (nwf, 1, Set.Poly.of_list [ l; r ])
                | Some (nwf, n, tags) -> (nwf, n + 1, Set.add (Set.add tags l) r))
          | _ -> acc)
    in
    let data = Map.Poly.data fams in
    let arity_of nwf tag =
      List.length (Hashtbl.Poly.find_exn nwf.Kind.sorts_map tag)
    in
    (* the unknowns [name_multiplied_parts] added (none without it): the
       protected names present in this problem, and their arities summed *)
    let named =
      PCSP.Parser.premise_unknowns_of (PCSP.Problem.senv_of pfwcsp)
    in
    let named_args =
      Set.sum (module Int) named ~f:(fun v ->
          List.length
            (Logic.Sort.args_of
               (Map.Poly.find_exn (PCSP.Problem.senv_of pfwcsp) v)))
    in
    (* the well-foundedness unknowns of the well-foundedness reduction, and
       the widest unknown of each kind, other unknowns' arity counting every
       argument the reduction prepended *)
    let wf_count, widest_wf, widest_other =
      let kind_map = PCSP.Problem.kind_map_of pfwcsp in
      Map.Poly.fold (PCSP.Problem.senv_of pfwcsp) ~init:(0, 0, 0)
        ~f:(fun ~key ~data (n, w, o) ->
          let a = List.length (Logic.Sort.args_of data) in
          match Map.Poly.find kind_map key with
          | Some Kind.WF -> (n + 1, max w a, o)
          | _ -> (n, w, max o a))
    in
    let sccs = Reducer.scc_alternation_depths muclp in
    let nontrivial = List.filter sccs ~f:(fun (_, cyclic, _, _, _) -> cyclic) in
    sprintf
      "reduction-stats: side=%s parity_families=%d parity_relations=%d \
       ranked_predicates=%d ranking_functions=%d ranking_function_args=%d \
       components=%s named_parts=%d named_part_args=%d fn_unknowns=%d \
       wf_unknowns=%d widest_wf_args=%d widest_other_args=%d predicates=%d \
       sccs=%d nontrivial_sccs=%d ranked_sccs=%d alternation_depth=%d \
       ad_per_scc=%s alternation_depth_as_nu=%d"
      side (List.length data)
      (List.sum (module Int) data ~f:(fun (_, n, _) -> n))
      (List.sum (module Int) data ~f:(fun (_, _, t) -> Set.length t))
      (List.sum
         (module Int)
         data
         ~f:(fun (nwf, _, t) -> nwf.Kind.max_pri * Set.length t))
      (List.sum
         (module Int)
         data
         ~f:(fun (nwf, _, t) ->
           nwf.Kind.max_pri * Set.sum (module Int) t ~f:(arity_of nwf)))
      (String.concat_map_list ~sep:"/" data ~f:(fun (nwf, _, _) ->
           string_of_int nwf.Kind.max_pri))
      (Set.length named) named_args
      (Map.Poly.count (PCSP.Problem.kind_map_of pfwcsp) ~f:(function
         | Kind.FN -> true
         | _ -> false))
      wf_count widest_wf widest_other
      (List.length muclp.MuCLP.Problem.preds)
      (List.length sccs) (List.length nontrivial)
      (List.count nontrivial ~f:(fun (_, _, has_mu, _, _) -> has_mu))
      (List.fold sccs ~init:0 ~f:(fun m (_, _, _, a, _) -> max m a))
      (match nontrivial with
      | [] -> "-"
      | _ ->
          String.concat_map_list ~sep:"/" nontrivial ~f:(fun (_, _, _, a, _) ->
              string_of_int a))
      (List.fold sccs ~init:0 ~f:(fun m (_, _, _, _, a) -> max m a))

  (* [~ad:true] reduces with [ReducerAD] (the second primal of
     [alternation_depth_primal]); the families then still carry their
     switches, which [check] removes. *)
  let pfwcsp_of ?(id = None) ?(ad = false) ?layout ?(tiers = TemplateTiers.empty)
      ~side ~messenger ~exc_info unknowns muclp =
    (* the tier table read as positions of the problem the reduction receives,
       before [aconv_tvar] renames its parameters (it keeps their positions) *)
    let tier_positions = TemplateTiers.positions tiers muclp in
    (* the declared candidate atoms, likewise read by parameter name before
       the renaming, and only for the primal: the dual's unknowns stand for
       complements, for which a declared invariant is no candidate *)
    (* the generated split disjunctions are kept apart from the declared
       atoms ([late]), so that the Houdini pre-pass can try the declared
       atoms alone first ([PCSP.Params.late_candidate_atoms]) *)
    let (declared, declared_lost), (late, late_lost), later =
      if String.equal side "dual" then
        ((Map.Poly.empty, []), (Map.Poly.empty, []), [])
      else
        let split, later_problems, generated =
          DeclaredCandidates.split_disjunction_problem
            ~access_paths:config.access_path_clauses
            ~limit:config.split_disjunction_candidates
            ~clause_limit:config.universal_clause_candidates muclp
        in
        List.iter generated ~f:(fun (p, n, m, a1, a2) ->
            if a1 > 0 || a2 > 0 then
              Debug.print ~id
              @@ lazy
                   (sprintf "declared candidates (%s): %d access-path \
                             clause(s) of tier 1 and %d of tier 2 generated \
                             for %s"
                      side a1 a2 (Ident.name_of_pvar p));
            if n > 0 then
              Debug.print ~id
              @@ lazy
                   (sprintf "declared candidates (%s): %d split disjunction(s) \
                             generated for %s"
                      side n (Ident.name_of_pvar p));
            if m > 0 then
              Debug.print ~id
              @@ lazy
                   (sprintf "declared candidates (%s): %d universal clause(s) \
                             generated for %s"
                      side m (Ident.name_of_pvar p)));
        let late = DeclaredCandidates.of_muclp split in
        let later = List.map later_problems ~f:DeclaredCandidates.of_muclp in
        (* the generated atoms themselves, one line each: what a reader asks
           when an expected invariant is or is not among them *)
        Map.Poly.iteri (fst late) ~f:(fun ~key ~data:(_, atoms) ->
            List.iteri atoms ~f:(fun i phi ->
                Debug.print ~id
                @@ lazy
                     (sprintf "generated candidate (%s) %s #%d: %s" side
                        (Ident.name_of_tvar key) i (Formula.str_of phi))));
        List.iteri later ~f:(fun t (m, _) ->
            Map.Poly.iteri m ~f:(fun ~key ~data:(_, atoms) ->
                List.iteri atoms ~f:(fun i phi ->
                    Debug.print ~id
                    @@ lazy
                         (sprintf "generated candidate (%s) %s tier %d #%d: %s"
                            side (Ident.name_of_tvar key) (t + 2) i
                            (Formula.str_of phi)))));
        (* [quorum_clause_candidates]: the generated quorum clauses, which
           arrive among the declared candidates, become a generated tier of
           their own placed first, so that the Houdini pre-pass tries the
           declared atoms alone, then with the quorum clauses, then with
           each earlier tier in turn.  Exact as a search order (a fixed
           point of fewer atoms is still inductive and passes the same final
           check), and the last run, and every reader of all the atoms,
           reads the atoms in the order they had before.  Why: a quorum
           clause nests [exists n] under [forall Q] and Z3 decides its
           checks slowly (about 45 s for six members), which the problems
           the declared atoms solve alone paid in their only run.  Without
           a quorum clause nothing moves. *)
        let own, tiers =
          if not config.quorum_clause_candidates then (muclp, [])
          else
            let own, quorum = DeclaredCandidates.quorum_clauses_apart muclp in
            let quorum = DeclaredCandidates.of_muclp quorum in
            if Map.Poly.is_empty (fst quorum) then (muclp, [])
            else (
              Map.Poly.iteri (fst quorum) ~f:(fun ~key ~data:(_, atoms) ->
                  Out_channel.eprintf
                    "[quorum-clauses] tier (%s): %d member(s) of %s read after \
                     the declared atoms\n%!"
                    side (List.length atoms) (Ident.name_of_tvar key));
              (own, [ quorum ]))
        in
        (* [two_index_clauses]: the generated two-index clauses, likewise a
           generated tier of their own, placed after the quorum clauses' tier
           (first when there is none), for the same reason and exact in the
           same way.  Without a two-index clause nothing moves. *)
        let own, tiers =
          if not config.two_index_clauses then (own, tiers)
          else
            let own', two = DeclaredCandidates.two_index_clauses_apart own in
            let two = DeclaredCandidates.of_muclp two in
            if Map.Poly.is_empty (fst two) then (own, tiers)
            else (
              Map.Poly.iteri (fst two) ~f:(fun ~key ~data:(_, atoms) ->
                  Out_channel.eprintf
                    "[two-index-clauses] tier (%s): %d member(s) of %s read \
                     after the %s\n%!"
                    side (List.length atoms) (Ident.name_of_tvar key)
                    (if List.is_empty tiers then "declared atoms"
                     else "quorum clauses' tier"));
              (own', tiers @ [ two ]))
        in
        let late, later =
          match tiers with
          | [] -> (late, later)
          | first :: rest ->
              let none_generated =
                Map.Poly.is_empty (fst late)
                && List.for_all later ~f:(fun (m, _) -> Map.Poly.is_empty m)
              in
              (* with no other generated atom these tiers are the only ones
                 (an empty tier after them would repeat the last run); the
                 atoms the others could not carry are still reported, with
                 the first tier's *)
              if none_generated then
                ( (fst first, snd first @ snd late @ List.concat_map later ~f:snd),
                  rest )
              else (first, rest @ (late :: later))
        in
        (DeclaredCandidates.of_muclp own, late, later)
    in
    let later_lost = List.concat_map later ~f:snd in
    let later = List.map later ~f:fst in
    let declared_lost = declared_lost @ late_lost @ later_lost in
    List.iter declared_lost ~f:(fun (p, atoms) ->
        Debug.print ~id
        @@ lazy
             (sprintf "declared candidates (%s): %d atom(s) of %s not over its \
                       parameters, not carried: %s"
                side (List.length atoms) (Ident.name_of_pvar p)
                (String.concat_map_list ~sep:" | " atoms ~f:Formula.str_of)));
    let muclp =
      let muclp =
        Common.PhaseTime.with_phase "muval-aconv" @@ fun () ->
        MuCLP.Problem.aconv_tvar muclp
      in
      let muclp =
        Common.PhaseTime.with_phase "muval-complete-tsort" @@ fun () ->
        MuCLP.Problem.complete_tsort muclp
      in
      Common.PhaseTime.with_phase "muval-complete-psort" @@ fun () ->
      MuCLP.Problem.complete_psort (Kind.pred_sort_env_map_of unknowns) muclp
    in
    (*Debug.print ~id @@ lazy (sprintf "Preprocessed muCLP: %s\n" @@ str_of muclp);*)
    Common.DagCensus.report ("muval-reduce: input " ^ side) muclp;
    let pfwcsp =
      let pfwcsp, _ =
        let exchange = Option.is_some exc_info in
        Common.PhaseTime.with_phase "muval-reduce" @@ fun () ->
        (* the free variables of a formula read once per shared node
           ([LogicOld.with_shared_tvs], exact): the reduction asks them of
           every clause of a greatest fixpoint's clausal form, whose pure parts
           share the inlined bodies' terms *)
        LogicOld.with_shared_tvs @@ fun () ->
        (* and the predicate variables of a formula once per formula
           ([LogicOld.with_shared_pvs], exact): the elimination of each
           fixpoint block asks them of every body *)
        LogicOld.with_shared_pvs @@ fun () ->
        (* and the simplifier remembering each node's result by identity
           ([Evaluator.with_shared_simplify_scope], exact: the same values and
           draws): the elimination of a greatest fixpoint simplifies each
           predicate's substituted body, whose parts the substitution shares,
           and a result rebuilt per path made the clause sets' polymorphic
           comparisons walk equal copies as trees, where shared copies compare
           at once *)
        Evaluator.with_shared_simplify_scope @@ fun () ->
        let name_shared_args =
          match config.name_args with
          | Shared_args -> true
          | All_free_args -> false
        in
        let name_gain =
          match config.name_rule with
          | Gaining_parts -> true
          | Fewest_to_bound -> false
        in
        (* [side] is "dual" for the query's negation and "primal" or
           "primal-ad" otherwise *)
        let name_bound =
          let dual = String.equal side "dual" in
          match config.name_sides with
          | Both_sides -> config.name_multiplied_parts
          | Dual_only -> if dual then config.name_multiplied_parts else None
          | Primal_only -> if dual then None else config.name_multiplied_parts
        in
        let factor_guards =
          match config.guarded_disjunctions with
          | As_reduced -> false
          | Factor_exclusive_guards | Merge_witnesses_and_factor -> true
        in
        let merge_witness_vars =
          match config.guarded_disjunctions with
          | Merge_witnesses_and_factor -> true
          | As_reduced | Factor_exclusive_guards -> false
        in
        if ad then
          ReducerAD.f ~id ~factor_guards ~merge_witness_vars ?layout ?name_bound ~name_gain
            ~name_shared_args ~exchange ~messenger muclp unknowns
        else
          Reducer.f ~id ~factor_guards ~merge_witness_vars ?layout ?name_bound ~name_gain
            ~name_shared_args ~exchange ~messenger muclp unknowns
      in
      let pfwcsp =
        match exc_info with
        | None -> pfwcsp
        | Some (partial_sol_targets, dep_graph) ->
            PCSP.Problem.update_params pfwcsp
            @@ PCSP.Problem.
                 { (params_of pfwcsp) with partial_sol_targets; dep_graph }
      in
      (* the declared atoms go to the unknowns that kept their predicate's
         parameters as they were (same sorts, in order); any other is said
         and left out, as a least fixpoint's extended unknown is.  The
         generated ones ([late]) likewise, into their own map *)
      let pfwcsp =
        if
          Map.Poly.is_empty declared && Map.Poly.is_empty late
          && List.for_all later ~f:Map.Poly.is_empty
        then pfwcsp
        else
          let senv = PCSP.Problem.senv_of pfwcsp in
          let fits key (xs, _) =
            match Map.Poly.find senv key with
            | Some sort ->
                let sorts = Logic.Sort.args_of sort in
                List.length sorts = List.length xs
                && List.for_all2_exn sorts xs ~f:(fun s (_, s') ->
                       Stdlib.(Logic.ExtTerm.to_old_sort s = s'))
            | None -> false
          in
          let carried what map =
            let kept, unfit =
              Map.Poly.partitioni_tf map ~f:(fun ~key ~data -> fits key data)
            in
            if not (Map.Poly.is_empty map) then
              Debug.print ~id
              @@ lazy
                   (sprintf "%s (%s): %s%s" what side
                      (String.concat_map_list ~sep:"; " (Map.Poly.to_alist kept)
                         ~f:(fun (x, (_, atoms)) ->
                           sprintf "%s %d atom(s)" (Ident.name_of_tvar x)
                             (List.length atoms)))
                      (if Map.Poly.is_empty unfit then ""
                       else
                         sprintf "; not carried (no unknown of these sorts): %s"
                           (String.concat_map_list ~sep:", " (Map.Poly.keys unfit)
                              ~f:Ident.name_of_tvar)));
            kept
          in
          let kept = carried "declared candidates" declared in
          let late_kept = carried "generated candidates" late in
          let later_kept =
            List.map later ~f:(carried "generated candidates (later tier)")
          in
          let params = PCSP.Problem.params_of pfwcsp in
          PCSP.Problem.update_params pfwcsp
            {
              params with
              candidate_atoms =
                Map.Poly.merge_skewed params.PCSP.Params.candidate_atoms kept
                  ~combine:(fun ~key:_ _ declared -> declared);
              late_candidate_atoms =
                Map.Poly.merge_skewed params.PCSP.Params.late_candidate_atoms
                  late_kept ~combine:(fun ~key:_ _ late -> late);
              later_candidate_atoms =
                (match later_kept with
                | [] -> params.PCSP.Params.later_candidate_atoms
                | _ -> later_kept);
            }
      in
      if Map.Poly.is_empty tier_positions then pfwcsp
      else
        (* only the unknowns that kept the predicate's arguments as they
           were: a least fixpoint's unknown, extended by the reduction, has no
           reading of these positions *)
        let senv = PCSP.Problem.senv_of pfwcsp in
        let template_tiers =
          Map.Poly.filteri tier_positions ~f:(fun ~key ~data ->
              match Map.Poly.find senv key with
              | Some sort -> List.length (Logic.Sort.args_of sort) = List.length data
              | None -> false)
        in
        Debug.print ~id
        @@ lazy
             (sprintf "template tiers (%s): %s" side
                (String.concat_map_list ~sep:"; "
                   (Map.Poly.to_alist template_tiers) ~f:(fun (x, ts) ->
                     sprintf "%s %s" (Ident.name_of_tvar x)
                       (String.concat_map_list ~sep:"," ts ~f:string_of_int))));
        PCSP.Problem.update_params pfwcsp
          { (PCSP.Problem.params_of pfwcsp) with template_tiers }
    in
    if Common.DagCensus.enabled then (
      let phis = PCSP.Problem.formulas_of ~full_clauses:false pfwcsp in
      Common.DagCensus.report ~items:(Set.length phis)
        ("muval-reduce: output " ^ side) phis);
    Debug.print ~id
    @@ lazy
         (sprintf "******* Generated pfwCSP:\n%s" @@ PCSP.Problem.str_of pfwcsp);
    (* one write per line: the primal and the dual are reduced in two domains
       at once, so a line written in two parts (text, then newline) can be
       split by the other side's line *)
    if config.output_reduction_stats then (
      Out_channel.output_string stderr
        (reduction_stats ~side ~muclp pfwcsp ^ "\n");
      Out_channel.flush stderr);
    pfwcsp

  (* [check ~ad:true] is the second primal of [alternation_depth_primal]
     (with [~primal:true]): its families keep alternation depth's priorities
     throughout, and when no family's loop-hierarchy priorities differ from
     them the problem is the loop-level primal's own, so it answers [Unknown]
     at once without solving. *)
  (* [check] answers the verdict of [muclp] (the query's, with [~primal];
     else that of the dual problem it is given, not yet flipped), the CEGIS
     iteration count, and, with [want_certificate], what the certificate of
     that answer is written from: the problem reduced, the solution or
     refutation, the ranking certificates and the prepended positions.
     Without [want_certificate] the third component is [None] and the run is
     the one it always was. *)
  (* [skolemised ?id muclp]: [muclp] with its existentials eliminated as
     [check] eliminates them (see [check] for the two modes), the unknowns
     the elimination introduced, and whether the elimination was bounded
     ([bounded_exists]), on which side a refutation is not one of [muclp].
     Shared by [check] and [pfwcsp_of_query], so that the problem the
     Printer prints is the one [check] solves. *)
  let skolemised ?(id = None) muclp =
    let skolem_instead =
      (match config.qelim.MuCLP.Qelim.Config.elimination with
       | MuCLP.Qelim.(Mu | Mu' | Mus | Nu _) -> true
       | SkolemFun | SkolemPred -> false)
      && not (stepping_elim_applies muclp)
    in
    let bounded_exists =
      (match config.qelim.MuCLP.Qelim.Config.elimination with
       | MuCLP.Qelim.Nu _ -> not skolem_instead
       | Mu | Mu' | Mus | SkolemFun | SkolemPred -> false)
      && not (MuCLP.Problem.has_only_forall muclp)
    in
    let muclp, unknowns =
      let unknowns = (Map.Poly.empty, Map.Poly.empty) in
      if MuCLP.Problem.has_only_forall muclp then
        (* Skolemization is not required *)
        (muclp, unknowns)
      else (
        (* Skolemize existential quantifiers *)
        if false then
          Debug.print ~id
          @@ lazy (sprintf "Input muCLP: %s\n" @@ MuCLP.Problem.str_of muclp);
        let muclp, unknowns =
          if skolem_instead then (
            Debug.print ~id
            @@ lazy
                 "an existential is neither an integer nor a bit-vector: \
                  Skolemised instead of the configured stepping elimination";
            Qelim_skolem.elim_exists (muclp, unknowns))
          else Qelim.elim_exists (muclp, unknowns)
        in
        Debug.print ~id
        @@ lazy (sprintf "Skolemized: %s\n" @@ MuCLP.Problem.str_of muclp);
        (muclp, unknowns))
    in
    (bounded_exists, muclp, unknowns)

  (* [dual_of muclp]: the dual problem [check ~primal:false] solves; with
     [dual_definitional_forall], its definitional existentials read as
     universals (see the field), under phases of their own and with one line
     on stderr counting what was rewritten; with [branch_conjunctive], its
     branches rewritten as conjunctions after that *)
  let dual_of muclp =
    branch_conjunctive ~side:"dual"
    @@
    if not config.dual_definitional_forall then MuCLP.Util.get_dual muclp
    else
      let dual =
        Common.PhaseTime.with_phase "dual-negate" @@ fun () ->
        MuCLP.Util.get_dual muclp
      in
      Common.PhaseTime.with_phase "dual-definitional" @@ fun () ->
      let dual, rewritten, declined =
        MuCLP.Util.definitional_exists_as_forall_problem dual
      in
      Out_channel.eprintf
        "[dual-definitional] rewritten=%d declined=%d only_forall=%s\n%!"
        rewritten declined
        (try Bool.to_string (MuCLP.Problem.has_only_forall dual)
         with exn_ when not (Common.Timer.is_async exn_) -> "unknown");
      dual

  let check ~primal ?(ad = false) ?(id = None) ?tiers ~messenger ~exc_info muclp =
    let check_forall_only (exi_senv, kind_map) muclp :
        (Verdict.t * int * Certificate.evidence option) Or_error.t =
      let open Or_error.Monad_infix in
      pcsp_solver ~primal >>= fun (module PCSPSolver) ->
      let layout =
        if want_certificate then Some (Hashtbl.Poly.create ()) else None
      in
      let pcsp =
        muclp
        |> pfwcsp_of ~id ~ad ?layout ?tiers
             ~side:(if ad then "primal-ad" else if primal then "primal" else "dual")
             ~messenger ~exc_info (exi_senv, kind_map)
        |> PCSP.Problem.map ~f:Logic.Term.refresh
      in
      let evidence solution kind_certs =
        if not want_certificate then None
        else
          Some
            Certificate.
              {
                side = (if ad then Primal_ad else if primal then Primal else Dual);
                solved = Some muclp;
                solution = Some solution;
                kind_certs;
                extended = Option.value_exn layout;
                wf_reduction =
                  (match config.fixpoint_reduction with
                  | MuCLP.Reducer.Config.Wf_reduction _ -> not ad
                  | Parity_progress_measure _ -> false);
              }
      in
      let pcsp, differs =
        if ad then
          let params = PCSP.Problem.params_of pcsp in
          let kind_map, differs = Kind.drop_priority_switches params.kind_map in
          (PCSP.Problem.update_params pcsp PCSP.Params.{ params with kind_map }, differs)
        else (pcsp, true)
      in
      if not differs then (
        Debug.print ~id
        @@ lazy
             "the alternation-depth primal coincides with the loop-level one: \
              not solved";
        Ok (Verdict.Unknown, 0, None))
      else
      (if want_certificate then
         PCSPSolver.solve_with_kind_certificates pcsp
         >>= fun (sol, info, certs) -> Ok ((sol, info), certs)
       else PCSPSolver.solve pcsp >>= fun r -> Ok (r, Map.Poly.empty))
      >>= function
      | (PCSP.Problem.Sat sol, info), certs -> (
          match config.output_certificates with
          | Some filename ->
              Debug.print
              @@ lazy (sprintf "Outputting certificates to %s" filename);
              let file = Out_channel.create ~binary:false filename in
              Map.Poly.iteri sol ~f:(fun ~key ~data ->
                  try
                    let prefix = "U_state_" in
                    let plen = String.length prefix in
                    let slen = String.length (Ident.name_of_tvar key) in
                    if slen < plen + 1 then invalid_arg "too short";
                    if not (String.is_prefix ~prefix (Ident.name_of_tvar key))
                    then invalid_arg "invalid prefix";
                    if Stdlib.((Ident.name_of_tvar key).[slen - 1] <> '_') then
                      invalid_arg "missing trailing underscore";
                    let pid =
                      String.sub (Ident.name_of_tvar key) ~pos:plen
                        ~len:(slen - plen - 1)
                    in
                    let fml =
                      let args, term = Logic.ExtTerm.let_lam data in
                      let fml =
                        Logic.ExtTerm.to_old_formula Map.Poly.empty
                          (Map.Poly.of_alist_exn args)
                          term []
                      in
                      let ren =
                        let args' =
                          Map.Poly.find_exn
                            (PCSP.Problem.params_of pcsp).arg_original_names
                            (Ident.Pvar ("state_" ^ pid))
                        in
                        Map.Poly.of_alist_exn
                        @@ List.map2_exn args args' ~f:(fun (v, _) orig_name ->
                            (v, orig_name))
                      in
                      Formula.rename ren fml
                    in
                    Out_channel.output_string file
                    @@ sprintf "%s, %s\n" pid (Formula.str_of ~c_style:true fml)
                  with exn_ when not (Common.Timer.is_async exn_) ->
                    (* an unknown that is not a location's, or whose
                       solution does not match its name table, has no line
                       in this file; say which and why *)
                    Debug.print ~id
                    @@ lazy
                         (sprintf "output_certificates: %s not written: %s"
                            (Ident.name_of_tvar key) (Exn.to_string exn_)));
              Out_channel.flush file;
              Out_channel.close file;
              Ok (Verdict.Valid, info, evidence (PCSP.Problem.Sat sol) certs)
          | None -> Ok (Verdict.Valid, info, evidence (PCSP.Problem.Sat sol) certs))
      | (Unsat _, info), _
        when (not primal) && PCSP.Problem.reads_open_term ~definitions:true pcsp
        ->
          (* The dual's [Invalid] is flipped into the query's [valid] by every
             caller, and the query is valid only if it holds in every model of
             the background theory, so that reading needs the dual's problem
             refuted in EVERY model.  A constraint solver's [Unsat] gives less
             once the problem reads a value the theory leaves open: a refutation
             realised in one model (a conflict between examples whose joint
             guard is satisfiable in some model only), which shows the query
             true in that model alone.  With
             [P l n =mu (n = 0 /\ hd l = 1) \/ (n > 0 /\ P l (n - 1))] and the
             query [P nil 2], the dual was refuted where [hd nil = 1] and the
             run printed [valid], although the query is false wherever
             [hd nil] is not 1.  The primal's [Unsat] needs one model only (the
             query fails there, so it is not valid in every model) and is not
             guarded.
             Contract: this arm adds no answer; it turns the dual's [Invalid]
             into [Unknown] when [reads_open_term] holds, which
             over-approximates "the refutation used an open value", so it may
             also cost a dual refutation that never read one.  Every caller
             reads the dual's [Unknown] as undecided: the race waits for the
             other tasks, the sequential driver tries the primal. *)
          Out_channel.eprintf
            "muval-open-term-refutation: declined (dual, answering unknown)\n%!";
          Debug.print ~id
          @@ lazy
               "The dual problem is unsatisfiable, but it reads a value the \
                theory leaves open: the refutation may hold in some models \
                only, so the query is not shown valid (answering unknown)";
          Ok (Unknown, info, None)
      | (Unsat r, info), _ -> Ok (Invalid, info, evidence (PCSP.Problem.Unsat r) Map.Poly.empty)
      | (Unknown, info), _ -> Ok (Unknown, info, None)
      | (OutSpace _, _), _ -> failwith "out of space" (* TODO *)
      | (Timeout, info), _ -> Ok (Timeout, info, None)
    in
    (* [bounded_exists]: the existentials of [muclp] are eliminated by
       [MuCLP.Qelim]'s [Nu range] encoding, which replaces [exists x. F x] by
       a search for a witness in [-range, range] only.  The existentials
       occur positively (the eliminator works on the negation normal form),
       so the encoded problem implies [muclp] and is not implied by it: a
       solution of the encoded problem is one of [muclp], a refutation is
       not.  [exists x. x > 120 /\ P x] with [P] true at every non-negative
       [x] is valid, yet with range 100 the encoded primal was refuted and
       printed [invalid]; on the dual side the same refutation was flipped
       into a wrong [valid].  So on such a side [Invalid] (not yet flipped) is
       read as [Unknown]; every other mode of elimination is exact.
       [skolem_instead]: a stepping elimination asked for on a problem whose
       existentials it cannot state ([stepping_elim_applies]) is replaced by
       the exact Skolemising one, so that side is not bounded. *)
    let bounded_exists, muclp, unknowns =
      if config.dual_definitional_forall then
        Common.PhaseTime.with_phase "skolemise" @@ fun () -> skolemised ~id muclp
      else skolemised ~id muclp
    in
    Common.DagCensus.report
      ("muval-skolemised " ^ if primal then "primal" else "dual") muclp;
    (* [real_witness]: a Skolem witness predicate ([FN], witness last) of an
       existential over the reals.  The constraint solver searched such a
       witness among the integers only: [exists r : real. r + r = 1 /\ P r]
       with [P x =nu x >= 0] (witness 1/2) was refuted at the first
       iteration, and with [r + r = 2] (witness 1) proved.  That refutation
       came from the strategy game that eliminates the witness predicate,
       whose opponent moves were declared integers, and the game now plays
       over the reals; the guard is kept because the witness templates still
       have integer argument coefficients and nothing yet shows that no other
       step refutes from an integer-only space.  A solution is still one of
       the problem; a refutation is read as [Unknown] like
       [bounded_exists]'s. *)
    let real_witness =
      let exi_senv, kind_map = unknowns in
      Map.Poly.existsi exi_senv ~f:(fun ~key ~data ->
          Kind.is_fn (Kind.kind_of kind_map key)
          &&
          match List.last (Logic.Sort.args_of data) with
          | Some s -> Logic.ExtTerm.is_real_sort s
          | None -> false)
    in
    Or_error.map (check_forall_only unknowns muclp) ~f:(function
      | Verdict.Invalid, info, _ when bounded_exists ->
          Debug.print ~id
          @@ lazy
               "refuted with existential witnesses searched in a bounded \
                range only: not a refutation of the problem, answered unknown";
          (Verdict.Unknown, info, None)
      | Verdict.Invalid, info, _ when real_witness ->
          Debug.print ~id
          @@ lazy
               "refuted with a real-sorted existential witness the \
                constraint solver searches among the integers only: not a \
                refutation of the problem, answered unknown";
          (Verdict.Unknown, info, None)
      | res -> res)

  (* [ground_decide muclp]: with [ground_query_solve = Ground_solve], the
     verdict of a ground query decided on its finite reachable part
     ([MuCLP.GroundSolve.run]), or [None] when the problem is outside that
     class, an evaluation is refused, or the reachable atoms exceed the
     budget; the caller then solves [muclp] as it would have.  Called on the
     optimized problem the reduction would receive: the decision is exact for
     that problem, and the optimizer is equivalence-preserving.  With
     [output_reduction_stats], one stderr line says what happened. *)
  (* [pfwcsp_of_query ~primal muclp]: the predicate constraint problem
     [check] hands its constraint solver for [muclp] ([~primal:true]) or for
     its dual ([MuCLP.Util.get_dual]), after the preprocessing [solve]
     applies first: what the Printer's [PfwCSP_primal] and [PfwCSP_dual]
     modes print.  Without the exchange of partial solutions between the two
     sides (a parallel mode's) and without a certificate layout, neither of
     which changes the clauses. *)
  let pfwcsp_of_query ~primal muclp =
    let open Or_error.Monad_infix in
    preprocess ~elim_forall:true ~elim_exists:true ~elim_pvar_args:true muclp
    >>= fun muclp ->
    let muclp = if primal then muclp else dual_of muclp in
    let _, muclp, unknowns = skolemised muclp in
    Ok
      (pfwcsp_of
         ~side:(if primal then "primal" else "dual")
         ~messenger:None ~exc_info:None unknowns muclp
      |> PCSP.Problem.map ~f:Logic.Term.refresh)

  let ground_decide ?(id = None) muclp =
    MuCLP.GroundSolve.run ~phase:"muval-ground-solve"
      ~report:(fun line ->
        Debug.print ~id @@ lazy line;
        if config.output_reduction_stats then (
          Out_channel.output_string stderr (line ^ "\n");
          Out_channel.flush stderr))
      config.ground_query_solve muclp

  (* the evidence of an answer [ground_decide] gave on [muclp]: the problem it
     decided, from whose reached atoms a valid answer's invariants are read
     (no constraint solver's solution) *)
  let ground_evidence muclp =
    if not want_certificate then None
    else
      Some
        Certificate.
          {
            side = Ground;
            solved = Some muclp;
            solution = None;
            kind_certs = Map.Poly.empty;
            extended = Hashtbl.Poly.create ();
            wf_reduction = false;
          }

  (* [witness_constant data]: a value [c] with [data c] true, when [data] (a
     candidate of an [FN] unknown, [fun x1 ... xk -> phi]) does not depend on
     its leading arguments [x1 ... x(k-1)] and its witness [xk] is an
     integer; [None] otherwise.  [c] is read off an equation [t1 = t2] of
     [phi] linear in [xk] with coefficient +-1 (two evaluations), and kept
     only if [phi] evaluates true at it; so [c] is a value the candidate
     allows, but not necessarily the only one.  Heuristic only: any value is
     sound for [witness_refute], which never trusts it. *)
  let witness_constant data =
    try
      let params =
        List.mapi (fst @@ Logic.ExtTerm.let_lam data) ~f:(fun i (_, s) ->
            (Ident.Tvar (sprintf "x%d" (i + 1)), s))
      in
      match List.last params with
      | None -> None
      | Some (x, s) ->
          let phi =
            Logic.ExtTerm.to_old_formula Map.Poly.empty
              (Map.Poly.of_alist_exn params) data
              (List.map params ~f:(fst >> Logic.ExtTerm.mk_var))
          in
          let sort = Logic.ExtTerm.to_old_sort s in
          if
            (not (Term.is_int_sort sort))
            || not
                 (Set.for_all (Formula.tvs_of phi) ~f:(Ident.tvar_equal x))
          then None
          else
            let at v t =
              match
                Evaluator.eval_term
                  ~env:(Map.Poly.singleton x (Value.Int (Z.of_int v)))
                  t
              with
              | Value.Int z -> Some z
              | _ -> None
            in
            let holds z =
              Evaluator.eval ~env:(Map.Poly.singleton x (Value.Int z)) phi
            in
            let from_eq t1 t2 =
              let d = T_int.mk_sub t1 t2 in
              match (at 0 d, at 1 d, at 2 d) with
              | Some d0, Some d1, Some d2
                when Z.equal (Z.sub d1 d0) (Z.sub d2 d1)
                     && Z.equal (Z.abs (Z.sub d1 d0)) Z.one ->
                  let c = Z.neg (Z.mul d0 (Z.sub d1 d0)) in
                  if holds c then Some c else None
              | _ -> None
            in
            let rec find = function
              | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _)
                ->
                  from_eq t1 t2
              | Formula.BinaryOp ((Formula.And | Formula.Or), p1, p2, _) -> (
                  match find p1 with Some c -> Some c | None -> find p2)
              | _ -> None
            in
            find phi
    with exn when not (Common.Timer.is_async exn) -> None

  (* [witness_refute muclp sol]: with [dual_witness_refutation =
     Witness_refutation], [Some Invalid] when the primal [muclp] (the
     problem the dual was built from by [MuCLP.Util.get_dual]) is refuted on
     the instance [sol] suggests, [None] otherwise.  [sol] is a candidate of
     the dual's constraint problem; its [FN_<owner>_<x>_] entries (with an
     optional numeric suffix: [MuCLP.Qelim]'s naming of the Skolem predicate
     of the existential [x] in the dual body of [owner], ["query"] for the
     query) whose candidates are constants ([witness_constant]) give [x] its
     value.  Sound for every [sol]: [MuCLP.GroundSolve.refute_instance] only
     refutes when the query is false under a weakening of [muclp], whatever
     the values; the name matching only chooses values.  [tried] holds the
     constant sets already tried, so each is tried once. *)
  let witness_refute ~tried muclp sol =
    match config.dual_witness_refutation with
    | No_witness_refutation | Seed_primal_labeling _ -> None
    | Witness_refutation { atom_budget; max_combos; choice_values } ->
        let consts =
          Map.Poly.filter_mapi sol ~f:(fun ~key ~data ->
              if String.is_prefix (Ident.name_of_tvar key) ~prefix:"FN_" then
                witness_constant data
              else None)
        in
        let key =
          String.concat ~sep:","
          @@ List.map (Map.Poly.to_alist consts) ~f:(fun (k, c) ->
              Ident.name_of_tvar k ^ "=" ^ Z.to_string c)
        in
        if Map.Poly.is_empty consts || Hash_set.mem tried key then None
        else (
          Hash_set.add tried key;
          let nullary =
            Set.Poly.of_list
            @@ "query"
               :: List.filter_map muclp.MuCLP.Problem.preds ~f:(fun p ->
                   if List.is_empty p.MuCLP.Pred.args then
                     Some (Ident.name_of_pvar p.MuCLP.Pred.name)
                   else None)
          in
          (* the constants of [FN_<owner>_<x>_] and its numbered copies *)
          let consts_of owner x =
            let base = "FN_" ^ owner ^ "_" ^ Ident.name_of_tvar x ^ "_" in
            Map.Poly.fold consts ~init:[] ~f:(fun ~key ~data acc ->
                let n = Ident.name_of_tvar key in
                if
                  String.is_prefix n ~prefix:base
                  && String.for_all
                       (String.drop_prefix n (String.length base))
                       ~f:Char.is_digit
                then Value.Int data :: acc
                else acc)
            |> List.dedup_and_sort ~compare:Stdlib.compare
          in
          let inst ~owner x sort =
            if Term.is_bool_sort sort then
              Some [ Value.Bool true; Value.Bool false ]
            else if not (Term.is_int_sort sort) then None
            else
              let cs = consts_of owner x in
              if Set.mem nullary owner && not (List.is_empty cs) then Some cs
              else
                Some
                  (List.dedup_and_sort ~compare:Stdlib.compare
                     (cs
                     @ List.map choice_values ~f:(fun v -> Value.Int (Z.of_int v))
                     ))
          in
          let t0 = Common.PhaseTime.now () in
          let res, stats =
            Common.PhaseTime.with_phase "muval-witness-refute" @@ fun () ->
            MuCLP.GroundSolve.refute_instance ~atom_budget ~max_combos ~inst
              muclp
          in
          let line =
            sprintf "witness-refute: %s atoms=%d constants=%d time=%.3f [%s]"
              (match res with
              | `Refuted -> "refuted"
              | `Not_refuted why -> "not refuted, " ^ why)
              stats.MuCLP.GroundSolve.atoms (Map.Poly.length consts)
              (Common.PhaseTime.now () -. t0)
              key
          in
          Debug.print @@ lazy line;
          if config.output_reduction_stats then (
            Out_channel.output_string stderr (line ^ "\n");
            Out_channel.flush stderr);
          match res with `Refuted -> Some Verdict.Invalid | `Not_refuted _ -> None)

  (* [witness_seeds ~tried muclp sol]: with [dual_witness_refutation =
     Seed_primal_labeling], the seeds [sol] suggests for the primal's
     constraint solver, or [None] (another configuration, no constant
     witness, or a set of constants already sent).  Each [FN_<owner>_<x>_<n>]
     entry of [sol] whose candidate is a constant [c] ([witness_constant])
     seeds the binder [x] of [owner] (the longest owner name that prefixes
     the entry, ["query"] or a predicate of [muclp]) with [c] alone when
     [owner] is the query or a nullary predicate (the program's inputs) and
     with [c] and [choice_values] otherwise (and such a non-input constant
     also joins the choice values the message carries, since the receiver's
     clauses may have renamed the binder); and each predicate application
     in the body of such an input owner gives an atom pattern, its arguments
     evaluated with the seeded binders at their constants (an argument that
     does not evaluate is left open).  Nothing here is trusted: the receiver
     uses the seeds only to choose which ground instances of its own clauses
     it holds as examples. *)
  let witness_seeds ~tried muclp sol =
    match config.dual_witness_refutation with
    | No_witness_refutation | Witness_refutation _ -> None
    | Seed_primal_labeling
        {
          atom_budget;
          max_combos;
          choice_values;
          seed_scope;
          seed_keep;
          stop_after_fruitless;
        } ->
        let consts =
          Map.Poly.filter_mapi sol ~f:(fun ~key ~data ->
              if String.is_prefix (Ident.name_of_tvar key) ~prefix:"FN_" then
                witness_constant data
              else None)
        in
        let key =
          String.concat ~sep:","
          @@ List.map (Map.Poly.to_alist consts) ~f:(fun (k, c) ->
              Ident.name_of_tvar k ^ "=" ^ Z.to_string c)
        in
        if Map.Poly.is_empty consts || Hash_set.mem tried key then None
        else (
          Hash_set.add tried key;
          (* each owner with its body and whether it is the query or a
             nullary predicate *)
          let owners =
            ("query", muclp.MuCLP.Problem.query, true)
            :: List.map muclp.MuCLP.Problem.preds ~f:(fun p ->
                ( Ident.name_of_pvar p.MuCLP.Pred.name,
                  p.MuCLP.Pred.body,
                  List.is_empty p.MuCLP.Pred.args ))
          in
          let choice = List.map choice_values ~f:(fun v -> Value.Int (Z.of_int v)) in
          (* (owner, binder, constant) of each constant [FN] entry *)
          let entries =
            Map.Poly.fold consts ~init:[] ~f:(fun ~key ~data acc ->
                let n = Ident.name_of_tvar key in
                let owner =
                  List.filter owners ~f:(fun (o, _, _) ->
                      String.is_prefix n ~prefix:("FN_" ^ o ^ "_"))
                  |> List.max_elt ~compare:(fun (o1, _, _) (o2, _, _) ->
                      Int.compare (String.length o1) (String.length o2))
                in
                match owner with
                | None -> acc
                | Some ((o, _, _) as owner) ->
                    let rest = String.drop_prefix n (String.length o + 4) in
                    let x =
                      String.rstrip rest ~drop:Char.is_digit
                      |> String.chop_suffix_if_exists ~suffix:"_"
                    in
                    if String.is_empty x then acc else (owner, x, data) :: acc)
          in
          let seeds =
            List.map entries ~f:(fun ((_, _, inputs), x, c) ->
                (x, if inputs then [ Value.Int c ] else Value.Int c :: choice))
          in
          (* the constants of the binders that are not inputs (a choice inside
             a transition) join every unnamed variable's values: the
             receiver's clauses keep no binder name to put them on *)
          let choice =
            List.dedup_and_sort ~compare:Stdlib.compare
              (choice
              @ List.filter_map entries ~f:(fun ((_, _, inputs), _, c) ->
                  if inputs then None else Some (Value.Int c)))
          in
          (* the applications in the body of an input owner (the query or a
             nullary predicate) with its seeded binders at their constants:
             an argument that evaluates is given, any other is open.  The
             receiver's clauses may have renamed the binders, never the
             predicates' argument positions, so these patterns find the
             seeded instance where the names do not. *)
          let atoms =
            List.concat_map owners ~f:(fun (o, body, inputs) ->
                let env =
                  List.filter_map entries ~f:(fun ((o', _, _), x, c) ->
                      if String.equal o o' then
                        Some (Ident.Tvar x, Value.Int c)
                      else None)
                in
                if (not inputs) || List.is_empty env then []
                else
                  let env = Map.Poly.of_alist_reduce env ~f:(fun v _ -> v) in
                  Set.to_list (fst (Formula.atoms_of ~nrec:true body))
                  |> List.filter_map ~f:(function
                    | Atom.App (Predicate.Var (q, _), ts, _) ->
                        let vs =
                          List.map ts ~f:(fun t ->
                              try Some (Evaluator.eval_term ~env t)
                              with exn when not (Common.Timer.is_async exn) ->
                                None)
                        in
                        if List.exists vs ~f:Option.is_some then
                          Some (Ident.name_of_pvar q, vs)
                        else None
                    | _ -> None))
          in
          if List.is_empty seeds then None
          else (
            if config.output_reduction_stats then (
              Out_channel.output_string stderr
                (sprintf "ground-seeds: sent %d binder(s), %d atom(s) [%s]\n"
                   (List.length seeds) (List.length atoms) key);
              Out_channel.flush stderr);
            Some
              PCSP.Problem.
                {
                  seeds;
                  atoms;
                  choice_values = choice;
                  atom_budget;
                  max_combos;
                  trace = config.output_reduction_stats;
                  synthesis_reads =
                    (match seed_scope with
                    | Labeling_and_synthesis -> true
                    | Labeling_only -> false);
                  refutation_cone =
                    (match seed_keep with
                    | All_instances -> false
                    | Refutation_cone -> true);
                  stop_after_fruitless;
                }))

  let rec solve_primal ?(id = None) ?tiers ~messenger ~exc_info flip_on_failure
      muclp =
    Or_error.Monad_infix.(
      check ~primal:true ~id ?tiers ~messenger ~exc_info muclp >>= function
      | ((Unknown | Timeout) as r), info, ev ->
          if flip_on_failure then
            solve_dual ~id ?tiers ~messenger ~exc_info false muclp
          else Ok (r, info, ev)
      | x ->
          Debug.print @@ lazy "primal finished";
          Ok x)

  and solve_dual ?(id = None) ?tiers ~messenger ~exc_info flip_on_failure muclp
      =
    Or_error.Monad_infix.(
      check ~primal:false ~id ?tiers ~messenger ~exc_info (dual_of muclp)
      >>= function
      | ((Unknown | Timeout) as r), info, ev ->
          if flip_on_failure then
            solve_primal ~id ?tiers ~messenger ~exc_info false muclp
          else Ok (r, info, ev)
      | res, info, ev ->
          Debug.print @@ lazy "dual finished";
          Ok (Verdict.flip res, info, ev))

  (* [number_of_pairs] primal/dual pairs, each in its own domains; the first
     task to decide answers.  Requires [number_of_pairs >= 1]. *)
  let solve_primal_dual ?tiers ~number_of_pairs muclp =
    let open Or_error.Monad_infix in
    assert (number_of_pairs >= 1);
    let pool =
      Util.Task.setup_pool ~num_additional_domains:(2 * number_of_pairs)
    in
    let rec gen_tasks i =
      if i < number_of_pairs then
        let task_primal =
          let id = Some ((i * 2) + 1) in
          Util.Task.async pool (fun () ->
              Debug.print @@ lazy "task_prove";
              solve_primal ~id ?tiers ~messenger:None ~exc_info:None false
                muclp)
        in
        let task_dual =
          let id = Some ((i * 2) + 2) in
          Util.Task.async pool (fun () ->
              Debug.print @@ lazy "task_disprove";
              solve_dual ~id ?tiers ~messenger:None ~exc_info:None false
                muclp)
        in
        task_primal :: task_dual :: gen_tasks (i + 1)
      else []
    in
    (* the first task that decides ([Valid] or [Invalid]) answers; an
       undecided task ([Unknown], [Timeout]) leaves the run to the others, and
       only when every task has ended undecided does one of them answer (the
       first in task order).
       Reading the first task to end, whatever it said, lost the other side's
       answer whenever one side gave up early -- as a side whose refutation is
       not trusted does.  An error ends the run at once, as before. *)
    let await_decided promises =
      let rec loop () =
        ignore @@ Core_unix.nanosleep 0.1;
        let ended = List.filter_map promises ~f:Atomic.get in
        match
          List.find ended ~f:(function
            | Ok (Ok ((Verdict.Valid | Verdict.Invalid), _, _)) -> true
            | Ok (Ok ((Verdict.Unknown | Verdict.Timeout), _, _)) -> false
            | Ok (Error _) | Error _ -> true)
        with
        | Some (Ok v) -> v
        | Some (Error (e, bt)) -> Stdlib.Printexc.raise_with_backtrace e bt
        | None -> (
            if List.length ended < List.length promises then loop ()
            else
              match List.find_map promises ~f:Atomic.get with
              | Some (Ok v) -> v
              | Some (Error (e, bt)) -> Stdlib.Printexc.raise_with_backtrace e bt
              | None -> assert false)
      in
      loop ()
    in
    (* once the answer is read, the race is stopped: the tasks still running
       park at their next safe point instead of computing answers nobody
       reads (they took the processor time the caller's certificate step,
       the verdict's last step, then ran short of) *)
    try
      let tasks = gen_tasks 0 in
      Common.Timer.protect ~finally:(fun () -> Util.Task.stop pool)
        (fun () -> await_decided tasks)
      >>= function
      | sol, info, ev ->
          Debug.print @@ lazy "task over";
          Ok (sol, info, ev)
    with err when not (Common.Timer.is_async err) ->
      (* the backtrace of the raise, which [Util.Task] carries over from the
         worker domain: without it an exception from a task is reported with
         no location *)
      Or_error.of_exn ~backtrace:`Get err

  (*
  type info += Examples of ExClauseSet.t

  let send_examples messenger id exs =
    send_boardcast messenger id @@ Examples exs

  let receive_examples messenger_opt id =
    match messenger_opt with
    | None -> Set.Poly.empty
    | Some messenger ->
        receive_all_infos_with messenger id ~filter:(function
          | Examples _ -> true
          | _ -> false)
        |> List.map ~f:(function _, Examples exs -> exs | _ -> Set.Poly.empty)
        |> Set.Poly.union_list
  *)

  let receive_candidate_solutions messenger_opt mean_id cache =
    match messenger_opt with
    | None -> ()
    | Some messenger ->
        Messenger.receive_all_infos_with messenger mean_id ~filter:(function
          | PCSP.Problem.CandidateSolution _ -> true
          | _ -> false)
        |> List.iter ~f:(function
          | _, PCSP.Problem.CandidateSolution sol -> Hash_set.add cache sol
          | _ -> assert false)

  (* The resource limit of the question whether a bound about to be sent is
     trivially valid (see its use below): a count of Z3's own steps, so the
     question stops at the same point on every run.  The value is the one two
     other optional validity questions of the tree are asked under (the side
     conditions of the pointwise sequence rewrite and the guard witness check
     of the sequence elimination); the question is optional, so the
     value bounds only the time it can take, never an answer. *)
  let trivial_bound_rlimit = 2_000_000

  (* [send_partial_solutions messenger_from messengers_to main_id from_id
     to_ids ...]: the bounds read off the sending side's candidate partial
     solutions in [cache] are sent as upper bounds to every side of
     [messengers_to] (the other side's runs: one, or the two primals of
     [alternation_depth_primal]), and, with [send_lower_bounds], as lower bounds
     back to the sender.  [to_ids] names the receivers in the trace only.
     A bound is a fact about the muCLP's predicates, not about a reduction, so
     it holds for every primal however its parity families were prioritised. *)
  let send_partial_solutions messenger_from messengers_to main_id from_id to_ids
      arity_map target_pvars history cache =
    Hash_set.iter cache
      ~f:(fun (sol, sol_before_red, violated_clauses, full_clauses, lbs_opt) ->
        Debug.print
        @@ lazy
             (sprintf "*** A new candidate partial solution from [%d]:\n%s"
                (Option.value_exn from_id)
                (Logic.str_of_term_subst Logic.ExtTerm.str_of sol));
        let interm =
          let fast_checked =
            Map.Poly.filter_mapi sol ~f:(fun ~key ~data ->
                match Map.Poly.find arity_map key with
                | None -> None
                | Some (dep_pvars, arity) ->
                    let (uni_params, lambda_params), upper_bound =
                      let params =
                        List.mapi ~f:(fun i (_, s) ->
                            (Ident.Tvar (sprintf "x%d" (i + 1)), s))
                        @@ fst @@ Logic.ExtTerm.let_lam data
                      in
                      ( List.split_n params (List.length params - arity),
                        Normalizer.normalize @@ Evaluator.simplify_neg
                        @@ Logic.ExtTerm.to_old_formula Map.Poly.empty
                             (Map.Poly.of_alist_exn params)
                             data
                        @@ List.map params ~f:(fst >> Logic.ExtTerm.mk_var) )
                    in
                    Debug.print
                    @@ lazy
                         (sprintf "*** fast partial solution checking for [%s]"
                         @@ Ident.name_of_tvar key);
                    if not (Hash_set.mem history (key, upper_bound)) then
                      (* ToDo: check if [is_qualified_partial_solution] is indeed sufficient for partial solution checking
                         [violated_clauses] may contain clauses that do not define [key] but such clauses will be ignored *)
                      if
                        not
                          (PCSP.Problem.is_qualified_partial_solution
                             ~print:Debug.print dep_pvars target_pvars
                             violated_clauses)
                      then (
                        Debug.print @@ lazy "no";
                        None)
                      else (
                        Debug.print @@ lazy "yes!";
                        Some (arity, (uni_params, lambda_params), upper_bound))
                    else (
                      Debug.print @@ lazy "yes!!";
                      Some (arity, (uni_params, lambda_params), upper_bound)))
          in
          Map.force_merge fast_checked
          @@
          match lbs_opt with
          | Some (senv, fenv, lbs) ->
              Debug.print
              @@ lazy "*** partial solution checking using lower bounds";
              let pvs =
                ClauseSet.partial_sols_of ~print:Debug.print
                  (Z3Smt.Z3interface.is_valid ~id:main_id fenv)
                  senv sol_before_red lbs full_clauses target_pvars
                  (Map.key_set fast_checked)
              in
              Map.Poly.filter_mapi sol ~f:(fun ~key ~data ->
                  if not @@ Set.mem pvs key then None
                  else
                    match Map.Poly.find arity_map key with
                    | None -> failwith "send_partial_solutions"
                    | Some (_dep_pvars, arity) ->
                        let (uni_params, lambda_params), upper_bound =
                          let params =
                            List.mapi ~f:(fun i (_, s) ->
                                (Ident.Tvar (sprintf "x%d" (i + 1)), s))
                            @@ fst @@ Logic.ExtTerm.let_lam data
                          in
                          ( List.split_n params (List.length params - arity),
                            Normalizer.normalize @@ Evaluator.simplify_neg
                            @@ Logic.ExtTerm.to_old_formula Map.Poly.empty
                                 (Map.Poly.of_alist_exn params)
                                 data
                            @@ List.map params ~f:(fst >> Logic.ExtTerm.mk_var)
                          )
                        in
                        Some (arity, (uni_params, lambda_params), upper_bound))
          | None -> Map.Poly.empty
        in
        (* A candidate's entry for an unknown the constraint solver's
           preprocessing removed (by resolution, or by fixing it to a bound) is
           not a value the solver checked: it is a definition recorded at the
           removal and read under the remaining unknowns' candidate values, and
           it was chosen to satisfy the removed unknown's clauses together with
           its CALLERS -- the occurrences it was resolved against -- not only
           with the unknowns it depends on.  The clauses the removal leaves
           behind mention the callers and the removed unknown's callees but no
           longer the removed unknown, so a violated one is not seen by the
           test above as touching the removed unknown's dependency set.  On a
           fixpoint problem whose greatest fixpoints [A5 = A3, A3 = false]
           were removed, a caller's wrong candidate made the recorded
           definition of [A5] read [true]; the test passed, the bound
           [A5 => false] reached the other side, and that side then refuted a
           valid problem.  So a target whose dependency set holds such an
           unknown is never sent: a bound is sound only when every unknown it
           depends on carries a value the candidate itself proposed and that
           the clauses defining it were checked against. *)
        let interm =
          let removed =
            Set.diff (Map.key_set sol) (Map.key_set sol_before_red)
          in
          if Set.is_empty removed then interm
          else
            Map.Poly.filter_keys interm ~f:(fun key ->
                match Map.Poly.find arity_map key with
                | None -> false
                | Some (dep_pvars, _) ->
                    not
                    @@ Set.exists removed ~f:(fun removed_pvar ->
                        Set.exists dep_pvars
                          ~f:(Ident.is_related_tvar removed_pvar)))
        in
        let bounds =
          Map.Poly.filter_mapi interm
            ~f:(fun
                ~key ~data:(arity, (uni_params, lambda_params), upper_bound) ->
              if Hash_set.mem history (key, upper_bound) then (
                Debug.print
                @@ lazy
                     (sprintf "the upper bound [%s] is not new"
                     @@ Formula.str_of
                     @@ Evaluator.simplify_neg upper_bound);
                None)
              else if
                (* Whether the bound is trivial only decides whether sending
                   it is worth the receiver's time: a valid bound sent is a
                   learned clause that says nothing, and a bound kept back is
                   one fact fewer, so either answer leaves every verdict as
                   it is.  The question is asked in the domain that collects
                   the two sides' verdicts, and while it runs no verdict is
                   collected: on a nonlinear bound (a geometric series' loop
                   invariant) one such question did not return in 795 s while
                   the primal had already ended, and the run timed out with
                   its answer unread.  So it is asked under a resource limit
                   (Z3's [rlimit], a count of the solver's own steps, the same
                   on every run whatever the load), and a question the limit
                   stops counts as "not trivial", which sends the bound. *)
                Z3Smt.Z3interface.with_rlimit ~label:"muval-trivial-bound"
                  (Some trivial_bound_rlimit) (fun () ->
                    Evaluator.is_valid
                      (Z3Smt.Z3interface.is_valid ~id:main_id @@ get_fenv ())
                      upper_bound)
              then (
                Debug.print
                @@ lazy
                     (sprintf "the upper bound [%s] is trivial"
                     @@ Formula.str_of
                     @@ Evaluator.simplify_neg upper_bound);
                Hash_set.Poly.add history (key, upper_bound);
                None)
              else (
                Hash_set.Poly.add history (key, upper_bound);
                Debug.print
                @@ lazy
                     (sprintf "send %d -> %s : forall %s. %s (%s) => %s"
                        (Option.value_exn from_id)
                        (String.concat_map_list ~sep:"," to_ids
                           ~f:(fun id -> string_of_int (Option.value_exn id)))
                        (String.concat_map_list ~sep:"," uni_params
                           ~f:(fst >> Ident.name_of_tvar))
                        (Ident.name_of_tvar key)
                        (String.concat_map_list ~sep:"," lambda_params
                           ~f:(fst >> Ident.name_of_tvar))
                        (Formula.str_of upper_bound));
                let fresh_uni_params =
                  fst @@ refresh_sort_env_list ~prefix:None uni_params
                in
                let sub =
                  Map.Poly.of_alist_exn
                  @@ List.map2_exn uni_params fresh_uni_params
                       ~f:(fun (v1, _) (v2, _) -> (v1, Logic.ExtTerm.mk_var v2))
                in
                let lb_pred =
                  ( Map.Poly.of_alist_exn @@ fresh_uni_params,
                    Logic.ExtTerm.mk_lambda lambda_params
                    @@ Logic.ExtTerm.subst sub @@ Logic.ExtTerm.of_old_formula
                    @@ Evaluator.simplify_neg upper_bound )
                in
                let ub_pred =
                  ( Map.Poly.of_alist_exn @@ fresh_uni_params,
                    Logic.ExtTerm.mk_lambda lambda_params
                    @@ Logic.ExtTerm.subst sub
                    @@ Logic.ExtTerm.of_old_formula upper_bound )
                in
                SendRecords.incr from_id;
                Some (arity, lb_pred, ub_pred)))
        in
        if Fn.non Map.Poly.is_empty bounds then (
          List.iter messengers_to ~f:(function
            | Some messenger_to ->
                Messenger.send_boardcast messenger_to main_id
                @@ PCSP.Problem.UpperBounds
                     (Map.Poly.map bounds ~f:(fun (ar, _, ub) -> (ar, ub)))
            | None -> ());
          match messenger_from with
          | Some messenger_from ->
              if config.send_lower_bounds then
                Messenger.send_boardcast messenger_from main_id
                @@ PCSP.Problem.LowerBounds
                     (Map.Poly.map bounds ~f:(fun (ar, lb, _) -> (ar, lb)))
              else ()
          | None -> ()));
    Hash_set.clear cache

  let id_mean = Some 0
  let id_primal = Some 1
  let id_dual = Some 2
  let id_primal_ad = Some 3
  let id_havoc = Some 4
  let id_lasso = Some 5

  (* [havoc_input] ([havoc_summaries]): the received problem with its return
     summaries [false]; [havoc_erased] collects the argument positions its
     optimization removes as constant, as [erased_constants] does for
     [muclp]'s; [havoc_answered] is set when the run's answer is the havocked
     primal's, whose evidence is then about [havoc_input], not [muclp] *)
  let solve_primal_dual_exc ?tiers ?erased_constants ?havoc_input ?havoc_erased
      ?havoc_answered ?lasso_input muclp =
    let open Or_error.Monad_infix in
    SendRecords.set id_primal 0;
    SendRecords.set id_dual 0;
    (* [solve] has already preprocessed [muclp]; this second preprocessing is
       not a no-op.  One run of the optimizer is one round of a shrinking
       fixpoint iteration (its inlining decides eligibility on the input's call
       graph, its validity replacement asks an outer binder before the inner
       ones are replaced, and the later steps leave predicates unreached and
       arguments irrelevant for the earlier ones), and on the POPL 2023 muCLP
       corpus the second round still changed half of the problems.  Removing it
       changes what the solver receives.  With COAR_OPTIMIZER_IDEMPOTENCE set,
       one stderr line says whether this round changed the problem
       (COAR_OPTIMIZER_IDEMPOTENCE_EXIT then exits, ..._DUMP=<prefix> writes
       the problem this round receives to <prefix>.in, and the one it returns
       to <prefix>.out when they differ); unset, nothing is computed. *)
    let input = muclp in
    preprocess ~elim_forall:true ~elim_exists:true ~elim_pvar_args:true
      ?erased_constants muclp
    >>= fun muclp ->
    (* [second_round_growth_limit]: an enlarged second round is undone, which
       gives the solver the problem [solve] already optimized once -- the
       problem every other task receives *)
    let muclp =
      match config.second_round_growth_limit with
      | None -> muclp
      | Some factor ->
          let n_in = MuCLP.Problem.ast_size_of input
          and n_out = MuCLP.Problem.ast_size_of muclp in
          let keep = Float.(of_int n_out <= factor * of_int n_in) in
          Debug.print
          @@ lazy
               (sprintf "second optimizer round: %d -> %d formula nodes, %s"
                  n_in n_out
                  (if keep then "kept" else "undone"));
          if config.output_reduction_stats then (
            Out_channel.output_string stderr
              (sprintf "second-round: nodes_in=%d nodes_out=%d %s\n" n_in
                 n_out
                 (if keep then "kept" else "undone"));
            Out_channel.flush stderr);
          if keep then muclp else input
    in
    (if Option.is_some (Sys.getenv "COAR_OPTIMIZER_IDEMPOTENCE") then (
       let s_in = MuCLP.Problem.str_of input in
       let s_out = MuCLP.Problem.str_of muclp in
       let structural =
         try if Stdlib.( = ) input muclp then "same" else "differs"
         with Invalid_argument _ -> "incomparable"
       in
       Out_channel.eprintf
         "[optimizer-idempotence] %s structural=%s preds=%d->%d chars=%d->%d\n%!"
         (if String.equal s_in s_out then "same" else "differs")
         structural (List.length input.preds) (List.length muclp.preds)
         (String.length s_in) (String.length s_out);
       (match Sys.getenv "COAR_OPTIMIZER_IDEMPOTENCE_DUMP" with
       | Some prefix ->
           Out_channel.write_all (prefix ^ ".in") ~data:s_in;
           if not (String.equal s_in s_out) then
             Out_channel.write_all (prefix ^ ".out") ~data:s_out
       | None -> ());
       if Option.is_some (Sys.getenv "COAR_OPTIMIZER_IDEMPOTENCE_EXIT") then
         Common.ProcessExit.exit 0));
    match ground_decide ~id:id_mean muclp with
    | Some sol -> Ok (sol, 0, ground_evidence muclp)
    | None ->
    (* [havoc_input] ([havoc_summaries]): the received problem with its
       return summaries [false], optimized here; [None] when the caller gave
       none or the optimization failed *)
    let havoc =
      match havoc_input with
      | None -> None
      | Some h -> (
          match
            preprocess ~id:id_havoc ~elim_forall:true ~elim_exists:true
              ~elim_pvar_args:true ?erased_constants:havoc_erased h
          with
          | Ok h -> Some h
          | Error e ->
              prerr_endline
                ("[havoc-summaries] not run: " ^ Error.to_string_hum e);
              None)
    in
    let arity_map =
      let open Reducer.DepGraph in
      let g = transitive_closure @@ gen_init_graph muclp.query muclp.preds in
      let reached_pvs pv =
        Set.Poly.map ~f:Ident.pvar_to_tvar
        @@ Set.add (Map.Poly.find_exn g pv).reachable pv
      in
      Debug.print @@ lazy ("dep_pvars_graph:\n" ^ Reducer.DepGraph.str_of g);
      Map.Poly.of_alist_exn
      @@ List.map muclp.preds ~f:(fun pred ->
          ( Ident.pvar_to_tvar pred.name,
            (reached_pvs pred.name, List.length pred.args) ))
    in
    let exc_info =
      match config.extra_partial_sols with
      | No_extra -> Some (Map.Poly.empty, Map.Poly.empty)
      | Random_examples { bound; size } ->
          Some
            ( Map.Poly.filter_mapi arity_map ~f:(fun ~key ~data:(_, arity) ->
                  if arity = 0 then None
                  else
                    Option.some @@ Set.Poly.singleton
                    @@ PCSP.Params.mk_random_info (Ident.uninterp key) bound
                         size),
              Map.Poly.map ~f:fst arity_map )
    in
    (* [target_pvars] must stay the raw muCLP predicate names: the pfwCSP
       names [U_p_]/[WF_p_] are matched against them by [Ident.is_related_tvar],
       which never matches an [uninterp]'d key -- a refactor that passed the
       [uninterp]'d names here left the primal/dual exchange sending nothing
       for two years.  [arity_map] is keyed by the pfwCSP
       names because candidate solutions are. *)
    let target_pvars = Map.key_set arity_map in
    let arity_map = Map.change_keys arity_map ~f:Ident.uninterp in
    let messenger_primal = Some (Messenger.create 2) in
    let messenger_dual = Some (Messenger.create 2) in
    let ad_primal = Option.is_some ad_primal_reduction in
    let messenger_primal_ad =
      if ad_primal then Some (Messenger.create 2) else None
    in
    (* [lasso_race]: the race runs the linear lasso search only on a
       termination problem, the one shape whose invalidity a lasso shows *)
    let lasso_race =
      match config.lasso_race with
      | Config.No_lasso_race -> false
      | Lasso_path_race -> Violation.is_nontermination_shape muclp
      | Lasso_path_first _ -> false
    in
    (* [Lasso_path_first]: the bounded lasso search once, before any task
       starts; a replayed lasso answers NO (sound as for [task_lasso]
       below) *)
    let lasso_first =
      match config.lasso_race with
      | Config.Lasso_path_first { max_depth }
        when Violation.is_nontermination_shape muclp ->
          Common.PhaseTime.with_phase "lasso-path-first" @@ fun () ->
          let search m =
            let too_large = ref false in
            match
              LassoPath.search ~budget_s:Float.infinity ~max_depth
                ~relax_ranges:config.lasso_ranges_at_reads ~too_large
                ~id:id_mean ~print:(Debug.print ~id:id_mean) m
            with
            | Ok _ ->
                Common.PhaseTime.event "lasso-path-answered";
                `Found
            | Error why ->
                Debug.print
                @@ lazy ("the bounded lasso search found none: " ^ why);
                if !too_large then `Too_large else `None
            | exception exn_ when not (Common.Timer.is_async exn_) -> `None
          in
          (match search muclp with
          | `Found -> true
          | `None -> false
          | `Too_large -> (
              (* The search's question has one copy of the reachable bodies
                 per step, so its size is that of the bodies; the
                 pass-through inlining copies a predicate into each of its
                 callers, and a loop whose body is two predicates, the second
                 called from several places in the first, becomes one body
                 several times their sum (a ring of state machines: 6 times,
                 over the cap at depth 2).  The received problem optimized
                 without that inlining is the same problem (withholding an
                 inlining changes no fixpoint) with each body once; its round
                 takes more steps, but each step is small.  Asked only when it
                 is smaller, and a lasso found is replayed on it as always. *)
              match lasso_input with
              | None -> false
              | Some input -> (
                  match
                    preprocess ~id:id_mean ~elim_forall:true ~elim_exists:true
                      ~elim_pvar_args:true ~no_passthrough:true input
                  with
                  | Ok m
                    when Violation.is_nontermination_shape m
                         && MuCLP.Problem.ast_size_of m
                            < MuCLP.Problem.ast_size_of muclp -> (
                      Common.PhaseTime.event "lasso-path-unshared";
                      Debug.print
                      @@ lazy
                           (sprintf
                              "the bounded lasso search on the problem without \
                               pass-through inlining (%d against %d nodes)"
                              (MuCLP.Problem.ast_size_of m)
                              (MuCLP.Problem.ast_size_of muclp));
                      match search m with
                      | `Found -> true
                      | `None | `Too_large -> false)
                  | Ok _ | Error _ -> false
                  | exception exn_ when not (Common.Timer.is_async exn_) ->
                      false)))
      | _ -> false
    in
    (* with COAR_LASSO_FIRST_EXIT set, the run ends here (an instrument for a
       census of where the search before the race acts: its phase events are
       read from the phase report) *)
    if Option.is_some (Sys.getenv "COAR_LASSO_FIRST_EXIT") then
      Common.ProcessExit.exit (if lasso_first then 0 else 3);
    if lasso_first then
      Ok (Verdict.Invalid, 0, ground_evidence muclp)
    else
    let pool =
      Util.Task.setup_pool
        ~num_additional_domains:
          (2
          + (if ad_primal then 1 else 0)
          + (if Option.is_some havoc then 1 else 0)
          + if lasso_race then 1 else 0)
    in
    let task_primal =
      let id = id_primal in
      let messenger = messenger_primal in
      Util.Task.async pool (fun () ->
          Common.PhaseTime.with_phase "primal" @@ fun () ->
          check ~primal:true ~id ?tiers ~messenger ~exc_info muclp)
    in
    let task_dual =
      let id = id_dual in
      let messenger = messenger_dual in
      Util.Task.async pool (fun () ->
          Common.PhaseTime.with_phase "dual" @@ fun () ->
          check ~primal:false ~id ?tiers ~messenger ~exc_info (dual_of muclp)
          >>= function
          | res, info, ev -> Ok (Verdict.flip res, info, ev))
    in
    (* the second primal of [alternation_depth_primal]; its answer ends the run
       only when it is valid or invalid (see [ad_decided] below) *)
    let task_primal_ad =
      if ad_primal then
        let id = id_primal_ad in
        let messenger = messenger_primal_ad in
        Some
          (Util.Task.async pool (fun () ->
               Common.PhaseTime.with_phase "primal-ad" @@ fun () ->
               check ~primal:true ~ad:true ~id ?tiers ~messenger ~exc_info
                 muclp))
      else None
    in
    (* the primal of [havoc] ([havoc_summaries]): no exchange, and none of
       the random examples of [extra_partial_sols], whose unknowns are the
       full problem's *)
    let task_havoc =
      Option.map havoc ~f:(fun h ->
          Util.Task.async pool (fun () ->
              Common.PhaseTime.with_phase "primal-havoc" @@ fun () ->
              check ~primal:true ~id:id_havoc ?tiers ~messenger:None
                ~exc_info:(Some (Map.Poly.empty, Map.Poly.empty))
                h))
    in
    (* the lasso search of [lasso_race], on the problem the race solves: a
       lasso it returns has been replayed on [muclp] by ground evaluation
       ([Violation.replay_lasso]), so [muclp] is invalid; the optimizer's
       rounds preserve validity, so the received problem is invalid too.
       Its evidence is the ground one, as for the dual's witness refutation:
       the certificate step looks for its own lasso on the received problem.
       [Error] when the search found none (its reason, for the trace) *)
    let task_lasso =
      if not lasso_race then None
      else
        Some
          (Util.Task.async pool (fun () ->
               Common.PhaseTime.with_phase "lasso-path" @@ fun () ->
               LassoPath.search ~budget_s:Float.infinity
                 ~relax_ranges:config.lasso_ranges_at_reads ~id:id_lasso
                 ~print:(Debug.print ~id:id_lasso)
                 muclp))
    in
    (* [lasso_decided ()]: [Invalid] once the lasso search has found a
       replayed lasso; its failure, an exception included, is ignored, the
       search being an extra chance to refute, never the only one *)
    let lasso_ignored = ref false in
    let lasso_decided () =
      if !lasso_ignored then None
      else
        match task_lasso with
        | None -> None
        | Some task -> (
            match Atomic.get task with
            | None -> None
            | Some (Ok (Ok _)) ->
                Common.PhaseTime.event "lasso-path-answered";
                Some (Ok (Ok (Verdict.Invalid, 0, ground_evidence muclp)))
            | Some res ->
                lasso_ignored := true;
                Debug.print
                @@ lazy
                     (sprintf "the lasso search ended without a lasso: %s"
                        (match res with
                        | Ok (Error why) -> why
                        | Ok (Ok _) -> assert false
                        | Error (e, _) -> Exn.to_string e));
                None)
    in
    (* [havoc_decided ()]: [Valid] when the havocked primal has proved its
       problem, with its evidence, which is about the havocked problem (the
       caller learns so through [havoc_answered]); every other answer of it,
       an error included, is ignored, since only its validity carries over *)
    let havoc_ignored = ref false in
    let havoc_decided () =
      if !havoc_ignored then None
      else
        match task_havoc with
        | None -> None
        | Some task -> (
            match Atomic.get task with
            | None -> None
            | Some (Ok (Ok (Verdict.Valid, _, _)) as sol) -> Some sol
            | Some res ->
                havoc_ignored := true;
                Debug.print
                @@ lazy
                     (sprintf "the havocked primal ended without a proof%s"
                        (match res with
                        | Ok (Ok (v, _, _)) -> ": " ^ Verdict.str_of v
                        | Ok (Error e) -> ": " ^ Error.to_string_hum e
                        | Error (e, _) -> ": " ^ Exn.to_string e));
                None)
    in
    (* [ad_decided ()]: the second primal's answer when it has one that decides
       the query.  An undecided answer ([Unknown], [Timeout], or the immediate
       [Unknown] of a primal that coincides with the loop-level one) and an
       error leave the run to the other two tasks: the second primal is an
       extra chance to refute or prove, never the only one, so its failure must
       not end a run the loop-level primal or the dual may still answer. *)
    let ad_ignored = ref false in
    let ad_decided () =
      if !ad_ignored then None
      else
        match task_primal_ad with
        | None -> None
        | Some task -> (
            match Atomic.get task with
            | None -> None
            | Some (Ok (Ok ((Verdict.Valid | Verdict.Invalid), _, _)) as sol) ->
                Some sol
            | Some res ->
                ad_ignored := true;
                Debug.print
                @@ lazy
                     (sprintf "the alternation-depth primal ended undecided%s"
                        (match res with
                        | Ok (Ok (v, _, _)) -> ": " ^ Verdict.str_of v
                        | Ok (Error e) -> ": " ^ Error.to_string_hum e
                        | Error (e, _) -> ": " ^ Exn.to_string e));
                None)
    in
    let sol_cache_primal = Hash_set.Poly.create () in
    let sol_cache_primal_ad = Hash_set.Poly.create () in
    let send_history_primal_ad = Hash_set.Poly.create () in
    let sol_cache_dual = Hash_set.Poly.create () in
    let send_history_primal = Hash_set.Poly.create () in
    let send_history_dual = Hash_set.Poly.create () in
    let witness_tried = Hash_set.Poly.create () in
    (* with [output_reduction_stats], one stderr line naming the task whose
       result ends the run: the line after the verdict does not say *)
    let answered side sol =
      if config.output_reduction_stats then (
        Out_channel.output_string stderr (sprintf "answered-by: %s\n" side);
        Out_channel.flush stderr);
      sol
    in
    (* the primal and the dual end the run as soon as one of them decides or
       fails; one that ends undecided ([Unknown], [Timeout]) leaves the run to
       the other, and the primal's undecided answer is the run's only when the
       dual has ended undecided too.  Taking whichever ended first lost the
       other side's answer whenever one side gave up early. *)
    let undecided = function
      | Some (Ok (Ok ((Verdict.Unknown | Verdict.Timeout), _, _))) -> true
      | _ -> false
    in
    let rec inner () =
      let primal = Atomic.get task_primal and dual = Atomic.get task_dual in
      match (primal, dual) with
      | Some sol, _ when not (undecided primal) -> answered "primal" sol
      | _, Some sol when not (undecided dual) -> answered "dual" sol
      | Some sol, Some _ -> answered "primal" sol
      | _ -> (
      match (ad_decided (), havoc_decided (), lasso_decided ()) with
      | Some sol, _, _ -> answered "primal-ad" sol
      | None, Some sol, _ ->
          Option.iter havoc_answered ~f:(fun r -> r := true);
          answered "primal-havoc" sol
      | None, None, Some sol -> answered "lasso-path" sol
      | None, None, None ->
          receive_candidate_solutions messenger_primal id_mean
            sol_cache_primal;
          receive_candidate_solutions messenger_dual id_mean
            sol_cache_dual;
          receive_candidate_solutions messenger_primal_ad id_mean
            sol_cache_primal_ad;
          (* [dual_witness_refutation = Seed_primal_labeling]: each dual
             candidate's witness constants sent once to the primals'
             constraint solvers as seeds; under any other value nothing is
             computed or sent *)
          (match config.dual_witness_refutation with
          | Seed_primal_labeling _ ->
              Hash_set.iter sol_cache_dual ~f:(fun (sol, _, _, _, _) ->
                  match witness_seeds ~tried:witness_tried muclp sol with
                  | None -> ()
                  | Some seeds ->
                      List.iter [ messenger_primal; messenger_primal_ad ]
                        ~f:(function
                        | Some m ->
                            Messenger.send_boardcast m id_mean
                              (PCSP.Problem.GroundSeeds seeds)
                        | None -> ()))
          | No_witness_refutation | Witness_refutation _ -> ());
          (* [dual_witness_refutation]: each dual candidate's
             witness constants tried once on the primal *)
          let refuted =
            Hash_set.find_map sol_cache_dual
              ~f:(fun (sol, _, _, _, _) ->
                witness_refute ~tried:witness_tried muclp sol)
          in
          match refuted with
          | Some v ->
              answered "dual-witness" (Ok (Ok (v, 0, ground_evidence muclp)))
          | None ->
          if
            Hash_set.is_empty sol_cache_primal
            && Hash_set.is_empty sol_cache_dual
            && Hash_set.is_empty sol_cache_primal_ad
          then ignore @@ Core_unix.nanosleep 0.1
          else (
            send_partial_solutions messenger_primal [ messenger_dual ]
              id_mean id_primal [ id_dual ] arity_map target_pvars
              send_history_primal sol_cache_primal;
            send_partial_solutions messenger_primal_ad
              [ messenger_dual ] id_mean id_primal_ad [ id_dual ]
              arity_map target_pvars send_history_primal_ad
              sol_cache_primal_ad;
            send_partial_solutions messenger_dual
              (if ad_primal then [ messenger_primal; messenger_primal_ad ]
               else [ messenger_primal ])
              id_mean id_dual
              (if ad_primal then [ id_primal; id_primal_ad ]
               else [ id_primal ])
              arity_map target_pvars send_history_dual sol_cache_dual);
          inner ())
    in
    (* the race is decided once [inner] returns (or raises): every task still
       running, the losing side's, parks at its next safe point
       ([ForkGuard.park_if_stopped]) instead of taking processor time beside
       the certificate step that follows; nothing reads its answer *)
    match
      Common.Timer.protect ~finally:(fun () -> Util.Task.stop pool) inner
    with
    | Ok sol -> sol
    | Error (err, bt) ->
        Or_error.of_exn
          ~backtrace:(`This (Stdlib.Printexc.raw_backtrace_to_string bt))
          err

  let resolve_auto muclp mode =
    if Stdlib.(mode = Config.Auto) then
      if MuCLP.Problem.has_only_forall muclp then (
        if MuCLP.Problem.has_only_nu muclp then
          Debug.print @@ lazy "vvvv muCLP shape: only forall-nu"
        else if MuCLP.Problem.has_only_mu muclp then
          Debug.print @@ lazy "vvvv muCLP shape: only forall-mu"
        else Debug.print @@ lazy "vvvv muCLP shape: only forall";
        Config.Prove)
      else if MuCLP.Problem.has_only_exists muclp then (
        if MuCLP.Problem.has_only_nu muclp then
          Debug.print @@ lazy "vvvv muCLP shape: only exists-nu"
        else if MuCLP.Problem.has_only_mu muclp then
          Debug.print @@ lazy "vvvv muCLP shape: only exists-mu"
        else Debug.print @@ lazy "vvvv muCLP shape: only exists";
        Config.Disprove)
      else (
        if MuCLP.Problem.has_only_nu muclp then
          Debug.print @@ lazy "vvvv muCLP shape: only nu"
        else if MuCLP.Problem.has_only_mu muclp then
          Debug.print @@ lazy "vvvv muCLP shape: only mu"
        else Debug.print @@ lazy "vvvv muCLP shape: otherwise";
        Config.Prove)
    else mode

  (* [solve_witnessed ?print_sol muclp]: [solve]'s answer, and the grounds of
     the side that decided it as a [Witness.t] ([None] unless
     [print_certificates] asks for them: without it nothing is collected and
     the run is the one it always was).  With [print_sol] the verdict line is
     printed, followed by the witness's lines. *)
  let solve_witnessed_once ?(print_sol = false) ?tiers muclp =
    let open Or_error.Monad_infix in
    Debug.print @@ lazy "======== MuVal ========";
    SendRecords.reset ();
    let received = muclp in
    let erased_constants = if want_certificate then Some (ref []) else None in
    (* [havoc_summaries]: the havocked problem, its erased positions, and
       whether its primal gave the answer, in which case the certificate is
       written from that problem (why that is sound: at the rebinding of
       [received] below) *)
    let havoc_received = ref None in
    let havoc_erased = if want_certificate then Some (ref []) else None in
    let havoc_answered = ref false in
    let preprocess = preprocess ?erased_constants in
    (match resolve_auto muclp config.task with
      | Config.Auto -> failwith "not reachable here"
      | Config.Prove ->
          Debug.print @@ lazy "-=-=-=-= proving -=-=-=-=";
          preprocess ~elim_forall:true ~elim_exists:true ~elim_pvar_args:true
            muclp
          >>= fun muclp ->
          (match ground_decide muclp with
          | Some sol -> Ok (sol, 0, ground_evidence muclp)
          | None -> solve_primal ?tiers ~messenger:None ~exc_info:None true muclp)
      | Config.Disprove ->
          Debug.print @@ lazy "-=-=-=-= disproving -=-=-=-=";
          preprocess ~elim_forall:true ~elim_exists:true ~elim_pvar_args:true
            muclp
          >>= fun muclp ->
          (match ground_decide muclp with
          | Some sol -> Ok (sol, 0, ground_evidence muclp)
          | None -> solve_dual ?tiers ~messenger:None ~exc_info:None true muclp)
      | Config.Parallel { number_of_pairs } ->
          Debug.print @@ lazy "-=-=-=-= proving/disproving -=-=-=-=";
          Debug.set_id id_mean;
          preprocess ~id:id_mean ~elim_forall:true ~elim_exists:true
            ~elim_pvar_args:true muclp
          >>= fun muclp ->
          (match ground_decide ~id:id_mean muclp with
          | Some sol -> Ok (sol, 0, ground_evidence muclp)
          | None -> solve_primal_dual ?tiers ~number_of_pairs muclp)
      | Config.ParallelExc ->
          Debug.print
          @@ lazy
               "-=-=-=-= proving/disproving exchange learned clauses -=-=-=-=";
          Debug.set_id id_mean;
          (* [havoc_summaries]: the summaries are found in the problem as
             received, where a call still has the shape the frontend wrote;
             the optimizer's argument and binder eliminations take it apart.
             One stderr line of counts. *)
          let havoc_input =
            if not config.havoc_summaries then None
            else
              let h, summaries = MuCLP.Util.havoc_summaries muclp in
              Out_channel.output_string stderr
                (sprintf "[havoc-summaries] summaries=%d of %d predicates\n"
                   (List.length summaries) (List.length muclp.preds));
              Out_channel.flush stderr;
              if List.is_empty summaries then None
              else (
                havoc_received := Some h;
                Some h)
          in
          preprocess ~id:id_mean ~elim_forall:true ~elim_exists:true
            ~elim_pvar_args:true muclp
          >>= solve_primal_dual_exc ?tiers ?erased_constants ?havoc_input
                ?havoc_erased ~havoc_answered ~lasso_input:muclp)
    >>= function
    | sol, info, ev ->
        Debug.print @@ lazy "=========================";
        let str_sol =
          MuCLP.Problem.(
            if config.output_yes_no then lts_str_of_solution
            else str_of_solution)
            sol
        in
        (* [info] is the CEGIS iteration count of the side that answered: in the
           parallel modes, whichever of the primal and dual tasks returned first,
           which this line does not name.  The two send counts are keyed by the
           sending side: partial solutions the primal sent, then the dual. *)
        let str_info =
          match
            (SendRecords.find id_primal, SendRecords.find id_dual)
          with
          | Some primal_num_sent, Some dual_num_sent ->
              sprintf "%d,%d|%d" info primal_num_sent dual_num_sent
          | _ (*ToDo*) -> sprintf "%d" info
        in
        (* with [havoc_summaries], when the havocked primal answered, its
           evidence is about the problem [received] with its return summaries
           [S] given the body [false], and the certificate is read off and
           checked over that problem, under its own erased positions.  Its
           names, kinds, parameters, order and query are [received]'s, and so
           are the bodies outside [S].  An assignment that passes the check
           there passes it over [received]: an obligation outside [S] and the
           query's are the same formula; the obligation of a member of [S] was
           [inv => false], so [inv] is unsatisfiable and [inv => body] is
           valid whatever the body.  A ranking's obligation over the havocked
           problem implies the one over [received], since an unfolded
           non-recursive member of [S] is [false] there and its body here,
           and every predicate occurs positively (a problem where one may
           not gets no summaries). *)
        let received, erased_constants =
          match (!havoc_answered, !havoc_received) with
          | true, Some h -> (h, havoc_erased)
          | _ -> (received, erased_constants)
        in
        let witness =
          match ev with
          | None -> None
          | Some ev -> (
              Common.PhaseTime.with_phase "muval-certificate" @@ fun () ->
              let compute () =
                Option.some
                @@ Certificate.witness ~id:id_mean
                     ~print:(Debug.print ~id:id_mean)
                     ~repair_rounds:config.certificate_repair_rounds
                     ~ranking_repair:config.certificate_ranking_repair
                     ~skipped_depths:
                       (match config.witness_depths with
                       | Config.Skipped_depths_too -> true
                       | Doubling_depths -> false)
                     ~ground_paths:
                       (match config.violation_sources with
                       | Config.Refutation_and_ground
                       | Refutation_ground_and_dual ->
                           true
                       | Refutation_only -> false)
                     ~dual_paths:
                       (match config.violation_sources with
                       | Config.Refutation_ground_and_dual -> true
                       | Refutation_and_ground | Refutation_only -> false)
                     ?ground_budget:
                       (match config.ground_query_solve with
                       | MuCLP.GroundSolve.Config.Ground_solve
                           { atom_budget; _ } ->
                           Some atom_budget
                       | No_ground_solve -> None)
                     ~ground_finite_combos:
                       (match config.ground_query_solve with
                       | MuCLP.GroundSolve.Config.Ground_solve
                           { finite_binder_combos; _ } ->
                           finite_binder_combos
                       | No_ground_solve -> 0)
                     ~error_events:
                       (match config.error_reached with
                       | Config.Error_reached_read -> true
                       | No_error_reached -> false)
                     ~invalid:
                       (match sol with Verdict.Invalid -> true | _ -> false)
                     ~check_inductive:
                       (match config.print_certificates with
                       | Config.Checked_certificates -> true
                       | No_certificates | Unchecked_certificates -> false)
                     ~erased:
                       (match erased_constants with
                       | Some r -> List.rev !r
                       | None -> [])
                     received ev
              in
              (* [certificate_budget_s]: the certificate only describes a
                 verdict already decided, so running out of its budget costs
                 the certificate and never the verdict; a NO of a termination
                 problem with one reachable cut point still gets its
                 cycle-head witness, which needs no search
                 (Certificate.head_only).  With [certificate_cpu_deadline_s]
                 the budget is at most what is left of that much processor
                 time, and none at all past it.  An enclosing budget
                 (the alarm is one per process) is left in charge, and the
                 certificate then runs without one of its own. *)
              let invalid =
                match sol with Verdict.Invalid -> true | _ -> false
              in
              (* the budget, cut to what is left of the processor-time
                 deadline, counted as the run's harness counts it as far as
                 this process can see ([ForkGuard.run_cpu_used_s]): the
                 cgroup's count where the cgroup is the run's (every process
                 of the run: a second CoAR beside this one, the wrapper),
                 else the process's own time (every domain) and that of its
                 children already waited for (forked queries) *)
              let budget =
                match
                  (config.certificate_budget_s, config.certificate_cpu_deadline_s)
                with
                | Some s, Some d when s > 0 && d > 0 ->
                    let used =
                      Common.ForkGuard.run_cpu_used_s ~limit_s:(Float.of_int d)
                    in
                    let left = d - Float.iround_down_exn used in
                    Some (min s left, Some d)
                | Some s, _ when s > 0 -> Some (s, None)
                | _ -> None
              in
              match budget with
              | Some (s, Some d) when s <= 0 -> (
                  match Certificate.head_only ~invalid received ev with
                  | Some w ->
                      prerr_endline
                        (sprintf
                           "certificate: past its processor-time deadline of \
                            %d s; the cycle head alone"
                           d);
                      Some w
                  | None ->
                      prerr_endline
                        (sprintf
                           "certificate: not written, past its processor-time \
                            deadline of %d s"
                           d);
                      None)
              | Some (s, _) when not !Common.Timer.already_set ->
                  Common.Timer.enable_timeout s Fn.id ignore compute
                    (fun _ w -> w)
                    (fun _ -> function
                      | Common.Timer.Timeout -> (
                          match Certificate.head_only ~invalid received ev with
                          | Some w ->
                              prerr_endline
                                (sprintf
                                   "certificate: its budget of %d s ran out; \
                                    the cycle head alone"
                                   s);
                              Some w
                          | None ->
                              prerr_endline
                                (sprintf
                                   "certificate: not written, its budget of %d \
                                    s ran out"
                                   s);
                              None)
                      | e -> raise e)
              | Some _ | None -> compute ())
        in
        if print_sol then (
          print_endline
          @@
          if config.output_iteration then sprintf "%s,%s" str_sol str_info
          else sprintf "%s" str_sol;
          Option.iter witness ~f:(fun w ->
              List.iter (Witness.lines w) ~f:print_endline));
        Or_error.return (sol, str_info, info, witness)

  (* [solve_refined ?print_sol muclp]: [solve_witnessed_once] on [muclp], or,
     with [var_refinement], on restrictions of it (see [VarRefine]).

     Guarantees with [var_refinement]: a YES is a restricted problem's YES,
     hence [muclp]'s; its witness is the restricted problem's, whose
     invariants read only the kept parameters and hold of [muclp]'s
     predicates of the same names.  A NO is either a refutation tree of
     [muclp] replayed by ground evaluation (the witness's violation path when
     certificates are asked for) or the answer of [muclp] itself.  Every round
     either adds a variable or falls back to [muclp], so the loop stops.

     [template_tiers] is a caller's tier table for [muclp] (see
     [TemplateTiers]), positions as in [muclp]; what it does is
     [config.template_tiers]'s choice, and with the default nothing reads it.
     It never changes what an answer means: the constraint solver checks every
     candidate it proposes, and its refutations read no template.  A
     restricted round of [var_refinement] reads it through the parameter names
     it keeps. *)
  let solve_refined ?(print_sol = false) ?template_tiers muclp =
    let open Or_error.Monad_infix in
    (* [definitional_binders_subst]: the defined bound variables replaced by
       their values (an equivalence; predicates, arguments and order kept, so
       [template_tiers]' positions still apply).  Here, after the path
       search, which reads the named form better, and before everything
       that solves.  One stderr line of counts. *)
    let muclp =
      if not config.definitional_binders_subst then muclp
      else
        Common.PhaseTime.with_phase "muval-definitional-subst" @@ fun () ->
        let muclp, rewritten, kept =
          MuCLP.Util.definitional_binders_as_values_problem muclp
        in
        Out_channel.eprintf "[definitional-subst] rewritten=%d binders_left=%d\n%!"
          rewritten kept;
        muclp
    in
    (* [quorum_clause_candidates]: the generated quorum clauses join the
       declared candidates here, on the problem as received, before the
       preprocessing Skolemises the bodies' existentials (a quorum premise
       [forall m. Q[m] => G] under a negation is such an existential); the
       body may already be in negation normal form, which the generator
       reads.  The preprocessing then carries them by parameter name like
       declared ones, and [pfwcsp_of] takes them apart again into a
       generated tier of their own, read after the declared atoms alone.
       Hints only. *)
    let muclp =
      if not config.quorum_clause_candidates then muclp
      else
        let muclp, counts = DeclaredCandidates.quorum_clause_problem muclp in
        List.iter counts ~f:(fun (p, guards, n) ->
            Out_channel.eprintf
              "[quorum-clauses] %s: %d guard(s), %d candidate(s) added\n%!"
              (Ident.name_of_pvar p) guards n);
        Out_channel.eprintf "[quorum-clauses] total=%d\n%!"
          (List.sum (module Int) counts ~f:(fun (_, _, n) -> n));
        List.iter muclp.MuCLP.Problem.preds ~f:(fun (q : MuCLP.Pred.t) ->
            List.iter q.candidates ~f:(fun phi ->
                Debug.print
                @@ lazy
                     (sprintf "candidate of %s: %s" (Ident.name_of_pvar q.name)
                        (Formula.str_of phi))));
        muclp
    in
    (* [two_index_clauses]: the generated two-index clauses join the declared
       candidates here, as the quorum clauses do and for the same reason (the
       body as received, before the preprocessing rewrites it), and
       [pfwcsp_of] takes them apart into a tier of their own after the
       quorum clauses' tier.  Hints only. *)
    let muclp =
      if not config.two_index_clauses then muclp
      else
        let muclp, counts = DeclaredCandidates.two_index_clause_problem muclp in
        List.iter counts ~f:(fun (p, n) ->
            Out_channel.eprintf "[two-index-clauses] %s: %d candidate(s) added\n%!"
              (Ident.name_of_pvar p) n);
        Out_channel.eprintf "[two-index-clauses] total=%d\n%!"
          (List.sum (module Int) counts ~f:snd);
        List.iter muclp.MuCLP.Problem.preds ~f:(fun (q : MuCLP.Pred.t) ->
            List.iter q.candidates ~f:(fun phi ->
                Debug.print
                @@ lazy
                     (sprintf "candidate of %s: %s" (Ident.name_of_pvar q.name)
                        (Formula.str_of phi))));
        muclp
    in
    let tiers =
      match (config.template_tiers, template_tiers) with
      | Config.Ignore_template_tiers, _ -> TemplateTiers.empty
      | Received_template_tiers, t ->
          TemplateTiers.of_received muclp (Option.value t ~default:[])
      | Thread_name_template_tiers, (None | Some []) ->
          TemplateTiers.of_received muclp (TemplateTiers.thread_names muclp)
      | Thread_name_template_tiers, Some t -> TemplateTiers.of_received muclp t
    in
    let solve_witnessed_once ?print_sol m =
      solve_witnessed_once ?print_sol ~tiers m
    in
    match config.var_refinement with
    | Config.No_var_refinement -> solve_witnessed_once ~print_sol muclp
    | (Config.Shared_and_main_first | Config.Nothing_first)
      when not (VarRefine.applies muclp) ->
        (* not a safety problem with a thread other than main: solved as
           received, with nothing run before it, so such a problem behaves
           exactly as with [No_var_refinement] *)
        solve_witnessed_once ~print_sol muclp
    | (Config.Shared_and_main_first | Config.Nothing_first) as mode ->
        let t_start = Core_unix.gettimeofday () in
        (* progress of the loop, a trace like every other: shown with
           [verbose] only, so stderr stays quiet under a plain config *)
        let note fmt =
          ksprintf
            (fun s ->
              Debug.print
              @@ lazy
                   (sprintf "var-refine: [%.1f s] %s"
                      (Core_unix.gettimeofday () -. t_start)
                      s))
            fmt
        in
        let all = VarRefine.params muclp in
        let finish ((sol, str_info, _, witness) as answer) =
          if print_sol then (
            let str_sol =
              MuCLP.Problem.(
                if config.output_yes_no then lts_str_of_solution
                else str_of_solution)
                sol
            in
            print_endline
            @@
            if config.output_iteration then sprintf "%s,%s" str_sol str_info
            else str_sol;
            Option.iter witness ~f:(fun w ->
                List.iter (Witness.lines w) ~f:print_endline));
          Or_error.return answer
        in
        let full round why =
          note "round %d: the full problem (%s)" round why;
          solve_witnessed_once muclp >>= finish
        in
        let rec go round keep =
          match VarRefine.restrict muclp keep with
          | None -> full round "nothing to restrict"
          | Some r -> (
              note "round %d: %d of %d variables kept" round (Set.length keep)
                (Set.length all);
              (* the round runs in a forked copy, killed when it answers: the
                 parallel solve returns with the losing side still running in
                 its domain (nothing stops it), so rounds run in this process
                 would pile up abandoned primal or dual solves that keep
                 taking CPU and memory; and with no domain left here, the
                 questions of the refinement can themselves be asked in
                 copies that are killed at their budget *)
              let answer =
                match
                  PCSatCommon.ForkedQuery.run_forked ~ms:(86_400 * 1000) (fun () ->
                      match solve_witnessed_once r with
                      | Ok (sol, str_info, info, _) -> Ok (sol, str_info, info)
                      | Error e -> Error (Error.to_string_hum e))
                with
                | `Value (Ok v) -> Ok (Some v)
                | `Value (Error e) -> Error (Error.of_string e)
                | `Lost -> Ok None
                | `Not_forked ->
                    solve_witnessed_once r
                    >>| fun (sol, str_info, info, _) -> Some (sol, str_info, info)
              in
              answer >>= function
              | None -> full (round + 1) "the restricted round's copy died"
              | Some (sol, str_info, info) ->
              match sol with
              | Verdict.Valid ->
                  note "round %d: YES" round;
                  if want_certificate then
                    (* the witness does not survive the copy's Marshal (its
                       formulas hold extensible variants): solve this round
                       again here for it *)
                    solve_witnessed_once r >>= finish
                  else finish (sol, str_info, info, None)
              | Verdict.Invalid -> (
                  note "round %d: the restricted problem is NO" round;
                  let print = Debug.print ~id:id_mean in
                  match
                    Common.PhaseTime.with_phase "muval-var-refine" @@ fun () ->
                    match VarRefine.abstract_path ~id:id_mean ~print r with
                    | Error why -> VarRefine.Undecided why
                    | Ok abs ->
                        VarRefine.concretise ~id:id_mean muclp
                          ~dropped:(Set.diff all keep) abs
                  with
                  | VarRefine.Real v ->
                      note "round %d: NO, the counterexample is real" round;
                      finish
                        ( Verdict.Invalid,
                          str_info,
                          info,
                          if want_certificate then
                            Some
                              {
                                (Witness.empty Witness.Ground) with
                                violation = Some v;
                                error_reached =
                                  (match config.error_reached with
                                  | Config.Error_reached_read ->
                                      Certificate.error_of_path v
                                  | No_error_reached -> None);
                              }
                          else None )
                  | VarRefine.Spurious vs ->
                      note "round %d: spurious, adding %s" round
                        (String.concat_map_list ~sep:" " vs ~f:Ident.name_of_tvar);
                      go (round + 1) (Set.union keep (Set.Poly.of_list vs))
                  | VarRefine.Undecided why -> full (round + 1) why)
              | Verdict.Unknown | Verdict.Timeout ->
                  full (round + 1) "the restricted problem was not decided")
        in
        (* the ground decision first, on the problem as received: it decides
           on the finite reachable part, and a restriction turns each dropped
           variable into an unbounded universal binder, which takes that
           part away (inputs decided this way in well under a second were
           otherwise lost to the restricted rounds) *)
        let grounded =
          match
            preprocess ~id:id_mean ~elim_forall:true ~elim_exists:true
              ~elim_pvar_args:true muclp
          with
          | Ok m -> Option.is_some (ground_decide ~id:id_mean m)
          | Error _ -> false
        in
        if grounded then full 1 "decided on its ground part"
        else
          go 1
            (match mode with
            | Config.Nothing_first -> Set.Poly.empty
            | _ -> VarRefine.initial_vocabulary muclp)

  (* [solve_witnessed ?print_sol muclp]: [solve_refined], after the bounded
     search for a violation path when [path_search] asks for one.

     Guarantees: a NO from the search is a refutation tree of [muclp] replayed
     on [muclp] by ground evaluation ([Violation.replay]), so it is exact, and
     it is the witness's violation path when certificates are asked for.  The
     search answers nothing else: when it is off, when [muclp] is not a safety
     problem, or when it finds no path within its budget, the answer is
     [solve_refined]'s.  The search takes at most [budget_s] seconds: it runs
     in a forked copy killed then, and is skipped when no copy can be made.
     [template_tiers] is passed on to [solve_refined]. *)
  let solve_witnessed ?(print_sol = false) ?template_tiers muclp =
    let searched_path =
      match config.path_search with
      | Config.No_path_search -> None
      | Path_search_first { budget_s; question_s } ->
          if not (Violation.is_safety_shape muclp) then None
          else
            Common.PhaseTime.with_phase "muval-path-search" @@ fun () ->
            let deadline = Core_unix.gettimeofday () +. Float.of_int budget_s in
            let print = Debug.print ~id:id_mean in
            (* The search runs in a forked copy that is killed at the budget:
               a question's own time limit is a request the SMT solver does
               not always honour, and building a large unfolding takes time
               no limit covers, so in this process the search overran its
               budget by the rest of the run on inputs it could not help.
               A candidate is plain data and closures of this same program,
               which cross back as the forked questions' own candidates do. *)
            let search () =
              (* as a path when every body is one (linear in the depth), else
                 as a tree, callee summaries included *)
              match
                VarRefine.abstract_path ~deadline
                    ~question_ms:(question_s * 1000) ~id:id_mean ~print muclp
                with
                | Ok cand -> Some cand
                | Error _ -> (
                    try
                      Violation.search ~deadline ~skipped_depths:true
                        ~id:id_mean ~print
                        ~max_depth:Violation.search_max_depth muclp
                        (Hashtbl.Poly.create ())
                    with exn_ when not (Common.Timer.is_async exn_) -> None)
            in
            let cand =
              match
                PCSatCommon.ForkedQuery.run_forked ~ms:(budget_s * 1000) search
              with
              | `Value cand -> cand
              | `Lost | `Not_forked -> None
            in
            Option.bind cand ~f:(fun cand ->
                match Violation.replay ~source:"path-search" muclp cand with
                | Ok v -> Some v
                | Error _ -> None)
    in
    match searched_path with
    | None -> solve_refined ~print_sol ?template_tiers muclp
    | Some v ->
        let sol = Verdict.Invalid in
        let witness =
          if want_certificate then
            Some
              {
                (Witness.empty Witness.Ground) with
                violation = Some v;
                error_reached =
                  (match config.error_reached with
                  | Config.Error_reached_read -> Certificate.error_of_path v
                  | No_error_reached -> None);
              }
          else None
        in
        if print_sol then (
          let str_sol =
            MuCLP.Problem.(
              if config.output_yes_no then lts_str_of_solution
              else str_of_solution)
              sol
          in
          print_endline
          @@ if config.output_iteration then sprintf "%s,0" str_sol else str_sol;
          Option.iter witness ~f:(fun w ->
              List.iter (Witness.lines w) ~f:print_endline));
        Or_error.return (sol, "0", 0, witness)

  (* [solve_certified ?print_sol muclp]: [solve_witnessed] with the witness
     as its certificate lines (empty unless [print_certificates] asks) *)
  let solve_certified ?(print_sol = false) ?template_tiers muclp =
    Or_error.map (solve_witnessed ~print_sol ?template_tiers muclp)
      ~f:(fun (sol, str_info, info, w) ->
        (sol, str_info, info, Option.value_map w ~default:[] ~f:Witness.lines))

  let solve ?(print_sol = false) ?template_tiers muclp =
    Or_error.map (solve_certified ~print_sol ?template_tiers muclp)
      ~f:(fun (sol, str_info, info, _) -> (sol, str_info, info))

  let solve_pcsp ?(print_sol = false) pcsp =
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
       seventeen of them, among them a three-line file whose two clauses force one
       functional predicate to take two values at the same argument.

       The problem constructor is shared -- the class name on the command line
       documents the input and nothing checks it -- so the compatibility table
       cannot refuse the pairing and the check has to happen here.  Naming the
       one kind that IS supported cannot go stale the way a list of kinds to
       refuse did: the kinds nobody thought of were accepted by such a list. *)
    (* a universally quantified Horn system read from SMT-LIB: the reader has
       named each universal premise by a functional predicate, which the
       refusal below would reject, so the assertions as written are solved as
       the fixpoint problem of [MuCLP.OfUchc] instead (valid iff satisfiable) *)
    match MuCLP.OfUchc.of_kept_pcsp pcsp with
    | Some muclp ->
        let open Or_error.Monad_infix in
        solve ~print_sol:false muclp >>= fun (sol, _, _) ->
        let sol =
          match sol with
          | Valid -> PCSP.Problem.Sat Map.Poly.empty
          | Invalid -> PCSP.Problem.Unsat None
          | Unknown -> PCSP.Problem.Unknown
          | Timeout -> PCSP.Problem.Timeout
        in
        if print_sol then print_endline (PCSP.Problem.str_of_solution sol);
        Or_error.return
          ( sol,
            {
              PCSatCommon.State.num_cegis_iters = -1;
              unsat_witness = None;
              kind_certificates = Map.Poly.empty;
            } )
    | None ->
    PCSP.Problem.refuse_non_ord_kinds ~backend:"MuVal" pcsp;
    let (module Preprocessor : Preprocessor.PreprocessorType) =
      Preprocessor.(make @@ Config.make true config.verbose 4 4 true)
    in
    Debug.print
    @@ lazy "************* converting pfwCSP to muCLP ***************";
    Preprocessor.solve
      (fun ?oracle pcsp ->
        ignore oracle;
        let open Or_error.Monad_infix in
        solve ~print_sol:false (MuCLP.Util.of_chc ~print:Debug.print pcsp)
        >>= fun (sol, str_info, info) ->
        let sol =
          match sol with
          | Valid -> PCSP.Problem.Sat Map.Poly.empty (* ToDo *)
          | Invalid -> PCSP.Problem.Unsat None (* ToDo *)
          | Unknown -> PCSP.Problem.Unknown
          | Timeout -> PCSP.Problem.Timeout
        in
        if print_sol then
          print_endline
          @@
          if config.output_iteration then
            sprintf "%s,%s" (PCSP.Problem.str_of_solution sol) str_info
          else sprintf "%s" (PCSP.Problem.str_of_solution sol);
        Or_error.return
          ( sol,
            {
              PCSatCommon.State.num_cegis_iters = info;
              unsat_witness = None;
              kind_certificates = Map.Poly.empty;
            } ))
      pcsp

  let solve_interactive muclp =
    let pre_primal, muclp_primal =
      let bounds, phi, _ =
        if Formula.is_forall muclp.MuCLP.Problem.query then
          Formula.let_forall muclp.query
        else ([], muclp.query, Dummy)
      in
      let _, sorts, args, _ =
        try Atom.let_pvar_app @@ fst @@ Formula.let_atom phi
        with exn_ when not (Common.Timer.is_async exn_) ->
          failwith @@ "unsupported shape of query: " ^ Formula.str_of phi
      in
      let senv = Map.Poly.of_alist_exn @@ Logic.(of_old_sort_env_list bounds) in
      let pre =
        Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar "PrePrimal") sorts args
      in
      ( (senv, pre),
        MuCLP.Problem.make muclp.preds
        @@ Formula.(forall bounds @@ mk_imply pre phi) )
    in
    let pre_dual, muclp_dual =
      let muclp = MuCLP.Util.get_dual muclp in
      let bounds, phi, _ =
        if Formula.is_exists muclp.query then Formula.let_exists muclp.query
        else ([], muclp.query, Dummy)
      in
      let _, sorts, args, _ =
        Atom.let_pvar_app @@ fst @@ Formula.let_atom phi
      in
      let senv = Map.Poly.of_alist_exn @@ Logic.(of_old_sort_env_list bounds) in
      let pre =
        Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar "PreDual") sorts args
      in
      ( (senv, pre),
        MuCLP.Problem.make muclp.preds
        @@ Formula.(forall bounds @@ mk_imply pre phi) )
    in
    let ord_pvs_primal = Formula.pred_sort_env_of @@ snd pre_primal in
    let ord_pvs_dual = Formula.pred_sort_env_of @@ snd pre_dual in
    let pcsp_primal =
      let muclp_primal, unknowns =
        Qelim.elim_exists_in_preds
          (muclp_primal, (Map.Poly.empty, Map.Poly.empty))
      in
      PCSP.Problem.add_non_emptiness (Set.choose_exn ord_pvs_primal)
      @@ pfwcsp_of ~side:"primal" ~messenger:None ~exc_info:None
           (Kind.add_pred_env_set unknowns Kind.Ord ord_pvs_primal)
           muclp_primal
    in
    let pcsp_dual =
      let muclp_dual, unknowns =
        Qelim.elim_exists_in_preds (muclp_dual, (Map.Poly.empty, Map.Poly.empty))
      in
      PCSP.Problem.add_non_emptiness (Set.choose_exn ord_pvs_dual)
      @@ pfwcsp_of ~side:"dual" ~messenger:None ~exc_info:None
           (Kind.add_pred_env_set unknowns Kind.Ord ord_pvs_dual)
           muclp_dual
    in
    Debug.print
    @@ lazy
         (sprintf "pfwCSP for Primal Problem:\n%s\n"
         @@ PCSP.Problem.str_of pcsp_primal);
    Debug.print
    @@ lazy
         (sprintf "pfwCSP for Dual Problem:\n%s\n"
         @@ PCSP.Problem.str_of pcsp_dual);
    let open Or_error.Monad_infix in
    pcsp_solver ~primal:true
    (*ToDo:dual config is not used*) >>= fun (module PCSPSolver) ->
    Out_channel.output_string Out_channel.stdout "timeout in sec: ";
    Out_channel.flush Out_channel.stdout;
    let timeout =
      try Some (int_of_string @@ In_channel.input_line_exn In_channel.stdin)
      with exn_ when not (Common.Timer.is_async exn_) -> None
    in
    let rec refine primal dual unknown pos neg =
      Out_channel.output_string Out_channel.stdout
        "action (primal/dual/unknown/pos/neg/end): ";
      Out_channel.flush Out_channel.stdout;
      match In_channel.input_line_exn In_channel.stdin with
      | "primal" -> (
          let phi =
            let pre = Logic.ExtTerm.of_old_formula @@ snd pre_primal in
            Logic.BoolTerm.and_of
              [
                Logic.BoolTerm.imply_of pre
                @@ Logic.ExtTerm.of_old_formula
                @@ Formula.mk_and unknown (Formula.mk_neg neg);
                Logic.BoolTerm.imply_of (Logic.ExtTerm.of_old_formula pos) pre;
              ]
          in
          let pcsp =
            PCSP.Problem.add_formula (fst pre_primal, phi) pcsp_primal
          in
          let bpvs =
            Set.Poly.map ord_pvs_primal ~f:(fst >> Ident.pvar_to_tvar)
          in
          (match timeout with
            | None -> PCSPSolver.solve ~bpvs pcsp
            | Some tm ->
                Timer.enable_timeout tm Fn.id ignore
                  (fun () -> PCSPSolver.solve ~bpvs pcsp)
                  (fun _ res -> res)
                  (fun _ -> function
                    | Timer.Timeout -> Or_error.return (PCSP.Problem.Timeout, -1)
                    | e -> raise e))
          >>= function
          | PCSP.Problem.Sat sol, _ ->
              (*Out_channel.print_endline @@ CandSol.str_of sol;*)
              let phi =
                Z3Smt.Z3interface.simplify (get_fenv ()) ~id:None
                @@ Evaluator.simplify
                @@ Logic.ExtTerm.to_old_fml Map.Poly.empty (fst pre_primal)
                     Logic.(
                       Term.subst sol @@ ExtTerm.of_old_formula
                       @@ snd pre_primal)
              in
              let primal =
                Z3Smt.Z3interface.simplify ~id:None (get_fenv ())
                @@ Evaluator.simplify
                @@ Formula.or_of [ phi; primal ]
              in
              let unknown =
                Z3Smt.Z3interface.simplify ~id:None (get_fenv ())
                @@ Evaluator.simplify
                @@ Formula.and_of [ Formula.mk_neg phi; unknown ]
              in
              Out_channel.print_endline @@ Formula.str_of primal;
              if Z3Smt.Z3interface.is_sat ~id:None (get_fenv ()) unknown then
                refine primal dual unknown (Formula.mk_false ())
                  (Formula.mk_false ())
              else (
                Out_channel.print_endline "maximality is guaranteed";
                Or_error.return (Verdict.Unknown, -1) (*Dummy*))
          | Unsat _, _ ->
              if Formula.is_false pos && Formula.is_false neg then (
                Out_channel.print_endline
                  "maximally weak precondition for dual property:";
                Out_channel.print_endline @@ Formula.str_of unknown;
                Or_error.return (Verdict.Unknown, -1) (*Dummy*))
              else (
                Out_channel.print_endline
                  "the specified constraints for positive and negative \
                   examples are incorrect";
                refine primal dual unknown (Formula.mk_false ())
                  (Formula.mk_false ()))
          | (Unknown | Timeout), _ ->
              refine primal dual unknown (Formula.mk_false ())
                (Formula.mk_false ())
          | OutSpace _, _ -> assert false)
      | "dual" -> (
          let phi =
            let pre = Logic.ExtTerm.of_old_formula @@ snd pre_dual in
            Logic.BoolTerm.and_of
              [
                Logic.BoolTerm.imply_of pre
                @@ Logic.ExtTerm.of_old_formula
                @@ Formula.mk_and unknown (Formula.mk_neg neg);
                Logic.BoolTerm.imply_of (Logic.ExtTerm.of_old_formula pos) pre;
              ]
          in
          let pcsp = PCSP.Problem.add_formula (fst pre_dual, phi) pcsp_dual in
          let bpvs = Set.Poly.map ord_pvs_dual ~f:(fst >> Ident.pvar_to_tvar) in
          (match timeout with
            | None -> PCSPSolver.solve ~bpvs pcsp
            | Some tm ->
                Timer.enable_timeout tm Fn.id ignore
                  (fun () -> PCSPSolver.solve ~bpvs pcsp)
                  (fun _ res -> res)
                  (fun _ -> function
                    | Timer.Timeout -> Or_error.return (PCSP.Problem.Timeout, -1)
                    | e -> raise e))
          >>= function
          | PCSP.Problem.Sat sol, _ ->
              (*Out_channel.print_endline @@ Ast.CandSol.str_of sol;*)
              let phi =
                Z3Smt.Z3interface.simplify ~id:None (get_fenv ())
                @@ Evaluator.simplify
                @@ Logic.ExtTerm.to_old_fml Map.Poly.empty (fst pre_dual)
                     Logic.(
                       Term.subst sol @@ ExtTerm.of_old_formula @@ snd pre_dual)
              in
              let dual =
                Z3Smt.Z3interface.simplify ~id:None (get_fenv ())
                @@ Evaluator.simplify
                @@ Formula.or_of [ phi; dual ]
              in
              let unknown =
                Z3Smt.Z3interface.simplify ~id:None (get_fenv ())
                @@ Evaluator.simplify
                @@ Formula.and_of [ Formula.mk_neg phi; unknown ]
              in
              Out_channel.print_endline @@ Formula.str_of dual;
              if Z3Smt.Z3interface.is_sat ~id:None (get_fenv ()) unknown then
                refine primal dual unknown (Formula.mk_false ())
                  (Formula.mk_false ())
              else (
                Out_channel.print_endline "maximality is guaranteed";
                Or_error.return (Verdict.Unknown, -1) (*Dummy*))
          | Unsat _, _ ->
              if Formula.is_false pos && Formula.is_false neg then (
                Out_channel.print_endline
                  "maximally weak precondition for primal property:";
                Out_channel.print_endline @@ Formula.str_of unknown;
                Or_error.return (Verdict.Unknown, -1) (*Dummy*))
              else (
                Out_channel.print_endline
                  "the specified constraints for positive and negative \
                   examples are incorrect";
                refine primal dual unknown (Formula.mk_false ())
                  (Formula.mk_false ()))
          | (Unknown | Timeout), _ ->
              refine primal dual unknown (Formula.mk_false ())
                (Formula.mk_false ())
          | OutSpace _, _ -> assert false)
      | "pos" -> (
          Out_channel.output_string Out_channel.stdout "positive examples: ";
          Out_channel.flush Out_channel.stdout;
          match
            MuCLP.Util.query_from_string ~print:Debug.print
            @@ In_channel.(input_line_exn stdin)
          with
          | Ok phi -> refine primal dual unknown (Formula.mk_or pos phi) neg
          | Error msg -> failwith (Error.to_string_hum msg))
      | "neg" -> (
          Out_channel.output_string Out_channel.stdout "negative examples: ";
          Out_channel.flush Out_channel.stdout;
          match
            MuCLP.Util.query_from_string ~print:Debug.print
            @@ In_channel.(input_line_exn stdin)
          with
          | Ok phi -> refine primal dual unknown pos (Formula.mk_or neg phi)
          | Error msg -> failwith (Error.to_string_hum msg))
      | "unknown" ->
          Out_channel.print_endline @@ Formula.str_of unknown;
          refine primal dual unknown pos neg
      | "end" -> Or_error.return (Verdict.Unknown, -1) (*Dummy*)
      | _ -> refine primal dual unknown pos neg
    in
    refine (Formula.mk_false ()) (Formula.mk_false ()) (Formula.mk_true ())
      (Formula.mk_false ()) (Formula.mk_false ())

  (* the QFL / supermartingale solver is [QflSolver], re-exported here so
     that the top-level dispatcher reaches every MuVal entry point through
     this module *)
  module Qfl = QflSolver.Make (Cfg)

  let solve_qfl = Qfl.solve_qfl
end
