(* Where can five off-by-default switches of the zero-unknown verdict act?  A
 * census, not a check, and solver-free: the input is read and preprocessed as
 * the constraint solver does before its coordinator sees it (the
 * preprocessor configuration given, [config/pcsat/preprocessor/enable.json]
 * by default), the coordinator configuration
 * [config/pcsat/coordinator/tbq_ar.json] is loaded and its ladder switches set
 * as the coordinator sets them, and the problem the zero-unknown verdict would
 * be asked about is formed:
 *   - [whole]: no unknown is left, so the whole problem;
 *   - [free-subset]: unknowns are left and some clauses mention none, which
 *     [unknown_free_clauses.prove_first] (on by default) hands to the verdict
 *     as a problem of its own;
 *   - [none]: unknowns are left and every clause mentions one.  No switch can
 *     act on the process's own problem then.  Not modelled: problems the
 *     probes (true precondition, lower bound, witness seed) build in raced
 *     copies, which may have no unknown left.
 *
 * Per input one line per switch,
 *   ARM <switch> <yes|no|may> <detail>
 * followed by [DONE_FILE].  Nothing here asks a solver, so which clauses the
 * ladder has already shown valid when a stage runs (the quick sweep, the early
 * rewritten pass) is unknown: every clause is taken as open and whole, and an
 * act that holds under that assumption is reported [may], never [yes].
 *
 * [cheap] ([zero_unknown.early_stage.pins (Early_pins cheap_first)]): [SeqPin.cheap_first]
 *   over the clauses as the stage takes them (unrewritten).  No live clause
 *   (none keeps a free sequence whose length-0 negation does not simplify to
 *   false): [no], exact for every subset of open clauses.  The question over
 *   all clauses within [SeqPin.cheap_max_size]: [may].  Past it, or no
 *   question over all clauses although each live clause has one (a name free
 *   at a sequence sort in one clause and at another sort in another): [may]
 *   when the smallest single live clause's question is within the bound (the
 *   question over fewer open clauses can be), [no] otherwise -- this [no]
 *   assumes the question's size over a set of clauses is at least that over
 *   any one of them, which the simplifier makes near-additive but which is
 *   not proved.  The switch also needs [early_pins_after_exact_forms], which
 *   the [GATE] line reports.
 * [refsk] ([zero_unknown.early_stage.rewritten.refute_skipped]): the rewritten
 *   clauses whose [ClausePieces.leaf_count] passes
 *   [zero_unknown.early_stage.rewritten.max_pieces]; any: [may] (the quick
 *   sweep may prove such a clause first), none: [no].
 * [unasked] ([zero_unknown.pieces.grouping.mode (Open After unasked_groups)] with
 *   [zero_unknown.pieces.grouping.max_nodes] = 380000): the sequence
 *   instantiation's [prove_valid] is run over the rewritten clauses with
 *   every question answered [`Valid] (so nothing is asked and every group and
 *   piece is reached) and the switch and the bound on: the pieces whose lead
 *   forms (push-witness and matched-instance forms) the switch asks as a stage
 *   of their own are counted ([SeqInstantiation.lead_forms_unasked_proved]),
 *   with the grouped questions past the bound and their sizes.  Any such
 *   piece: [may].  The grouping is that of whole clauses; when an earlier
 *   stage proves part of a clause, the sequence instantiation is given the
 *   undecided rest, which groups differently, so where whole clauses show no
 *   act but some piece of a clause of several pieces has lead forms the line
 *   is [may] with the detail starting [residual-only]; [no] only when no such
 *   piece has a lead form.
 * [askpin] ([zero_unknown.pins.seq_lengths (Length_pin asked_shapes_only)]): the
 *   sequence-length pin is given the ladder problem's clauses as they stand;
 *   with the switch it does not ask a pinned negation that
 *   [Z3interface.may_not_return] refuses.  Pinning substitutes literals for
 *   free sequences (or adds length equations) and keeps every binder, and the
 *   refusal is a disjunction over the formula's binders and sorts, so a
 *   question about a group of clauses is refused exactly when the question
 *   about one of its members is.  So: a clause with a free sequence whose
 *   pinned negation (at the fixed lengths, or length-pinned) is refused:
 *   [may] (whether the ladder reaches the pin before deciding, and whether
 *   that clause is still open then, needs a solver); none: [no], exact for
 *   the ladder problem formed here.  Two lines beside it, [ASKPIN_READ] and
 *   [ASKPIN_PRE], count such clauses over the whole problem as read and as
 *   preprocessed (unknowns or not): problems the probes build are made from
 *   the same input, so an input with none in either is one where the switch
 *   is unlikely to act on any path (a bound resting on the probes' readings
 *   and the preprocessing introducing no sequence binder, which is not
 *   proved).  With [ARM_ACT_READING=lower] the input is read as the
 *   lower-bound probe reads it (witness-causing unknowns relaxed, no
 *   forced-true names), to model that probe's problem; with
 *   [ARM_ACT_ASKPIN_ONLY] set the census stops after this arm.
 * [openlead] ([zero_unknown.pieces.grouping.mode (Open Before_grouping)]): on the open
 *   grouping path the lead stage asks the pieces of a clause of several
 *   pieces in order up to the first whose lead forms do not prove it, so it
 *   asks something exactly when the clause's first piece has lead forms.
 *   Clauses whose first piece has: [may]; none, but some later piece of a
 *   clause of several has: [may] with [residual-only]; otherwise [no].
 *   Needs [group_open_pieces] and [lead_forms_before_grouping] (the [GATE]
 *   line).
 *
 * Build and run from the repository root with
 *   dune build test/arm_act_census.exe && \
 *   ./_build/default/test/arm_act_census.exe FILE.smt2 [PREPROCESSOR.json] *)

open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation
module Coord = Coordination.Coordinator

let arm name act detail =
  printf "ARM %s %s %s\n%!" name act detail

(* the per-clause record the trace of [prove_valid] fills *)
type clause_obs = {
  index : int;
  pieces : int;
  mutable leads : int list; (* lead-form counts, in order of listing *)
  mutable over_bound : (int * int) list; (* (members, nodes) *)
  mutable asked_groups : int;
  mutable unasked_lead : int;
}

let () =
  let args = Sys.get_argv () in
  let file = args.(1) in
  let pre_cfg =
    if Array.length args > 2 then args.(2)
    else "./config/pcsat/preprocessor/enable.json"
  in
  SMT.Smtlib2.law_reaches_dependents := true;
  let pcsp =
    match Sys.getenv "ARM_ACT_READING" with
    | Some "lower" ->
        (* the solver reads the file as given first, which registers its
           definitions; the probe's reading comes after it *)
        ignore
          (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
             ~skolem_pred:true file);
        let relaxed = ref [] in
        let p =
          PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
            ~skolem_pred:true ~lower_bound_witness_causing:true
            ~lower_bound_rounds:2 ~relaxed file
        in
        printf "READING lower relaxed=%d\n%!" (List.length !relaxed);
        if List.is_empty !relaxed then (
          printf "READING lower: nothing relaxed, the probe is not made\n%!";
          printf "DONE_FILE\n%!";
          exit 0);
        p
    | _ ->
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
          ~skolem_pred:true file
  in
  let askpin_shape fs =
    let module Pin = PCSatCommon.SeqPin in
    let refused q = Z3Smt.Z3interface.may_not_return q in
    let pinnable =
      List.filter fs ~f:(fun c -> not (List.is_empty (Pin.free_sequences c)))
    in
    let is_refused c =
      List.exists Pin.lengths ~f:(fun length ->
          Option.exists (Pin.strengthened_negation ~length [ c ]) ~f:refused)
      || Option.exists
           (Pin.length_pinned_negation
              (List.map (Pin.free_sequences c) ~f:(fun (s, se) -> (s, se, 0)))
              [ c ])
           ~f:refused
    in
    (List.length fs, List.length pinnable, List.length (List.filter pinnable ~f:is_refused))
  in
  (* a problem as read is not yet in clausal form; its clausal form, so that
     a clause's universally quantified variables are free as the pin sees them *)
  let formulas_of p =
    Set.to_list @@ PCSP.Problem.old_formulas_of @@ PCSP.Problem.to_cnf p
  in
  (let n, k, r = askpin_shape (formulas_of pcsp) in
   printf "ASKPIN_READ clauses=%d pinnable=%d refused=%d\n%!" n k r);
  let cfg =
    match
      Preprocessing.Preprocessor.Config.load_ext_file
        (Common.Util.ExtFile.Filename pre_cfg)
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "config not loaded"
    | Error e -> failwith (Error.to_string_hum e)
  in
  let (module P) = Preprocessing.Preprocessor.make cfg in
  let pcsp =
    if cfg.clauses.relativise_prop_positions then
      PCSP.Problem.relativise_prop_positions pcsp
    else pcsp
  in
  let _, pcsp = P.preprocess ~normalize_params:true pcsp in
  (let n, k, r = askpin_shape (formulas_of pcsp) in
   printf "ASKPIN_PRE clauses=%d pinnable=%d refused=%d\n%!" n k r);
  let c =
    match
      Coord.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "the coordinator configuration did not load as an instance"
    | Error e -> failwith (Error.to_string_hum e)
  in
  printf
    "GATE early_pins=%b pin_seq_lengths=%b early_pins_after_exact_forms=%b \
     exact_forms_first=%b early_rewritten_max_pieces=%s group_piece_forms=%b \
     group_open_pieces=%b lead_forms_before_grouping=%b \
     lemma_after_form_timeout=%b instantiate_sequence_premises=%b\n%!"
    (Coordination.ZeroUnknownConfig.Switch.early_pins c.zero_unknown) (Coordination.ZeroUnknownConfig.Switch.pin_seq_lengths c.zero_unknown)
    c.zero_unknown.early_stage.pins_after_exact_forms
    c.zero_unknown.early_stage.exact_forms_first
    (Option.value_map c.zero_unknown.early_stage.rewritten.max_pieces
       ~default:"none" ~f:Int.to_string)
    (Coordination.ZeroUnknownConfig.Switch.group_piece_forms c.zero_unknown) (Coordination.ZeroUnknownConfig.Switch.group_open_pieces c.zero_unknown)
    (Coordination.ZeroUnknownConfig.Switch.lead_forms_before_grouping c.zero_unknown)
    (Coordination.ZeroUnknownConfig.Switch.lemma_application_after_form_timeout c.zero_unknown)
    c.zero_unknown.seq_instantiation.premises;
  let bound = 380000 in
  (* the ladder's switches, with the [unasked] arm on; the index-case
     questions are off since every question is answered [`Valid] anyway and
     they do not change which pieces are grouped *)
  Coord.LadderSwitches.set
    {
      c with
      zero_unknown =
        {
          c.zero_unknown with
          pieces =
            {
              c.zero_unknown.pieces with
              grouping =
                Option.map c.zero_unknown.pieces.grouping ~f:(fun g ->
                    {
                      g with
                      max_nodes = Some bound;
                      mode =
                        Open
                          {
                            lead =
                              After
                                {
                                  unasked_groups = true;
                                  over_nodes =
                                    Coordination.ZeroUnknownConfig.Switch
                                    .lead_forms_under_open_grouping_min_nodes
                                      c.zero_unknown;
                                };
                          };
                    });
            };
          case_split_index = No_index_cases;
        };
    };
  Inst.lemma_application_prover := None;
  Inst.undecided_piece_prover := None;
  let senv = PCSP.Problem.senv_of pcsp in
  let all = PCSP.Problem.clauses_of pcsp in
  let mode, clauses =
    if Map.Poly.is_empty senv then ("whole", all)
    else if
      match c.unknown_free_clauses.prove_first with
      | Coordination.Coordinator.Config.No_prove_first -> true
      | Prove_first _ -> false
    then ("none", Set.Poly.empty)
    else
      let free = Set.filter all ~f:(PCSatCommon.UnknownFreeSweep.unknown_free senv) in
      if Set.is_empty free then ("none", free) else ("free-subset", free)
  in
  printf "LADDER %s unknowns=%d clauses=%d ladder_clauses=%d\n%!" mode
    (Map.Poly.length senv) (Set.length all) (Set.length clauses);
  if String.equal mode "none" then (
    let why =
      sprintf "no-zero-unknown-problem(%d-unknowns-left,no-unknown-free-clause)"
        (Map.Poly.length senv)
    in
    List.iter [ "cheap"; "refsk"; "askpin"; "unasked"; "openlead" ] ~f:(fun s ->
        arm s "no" why);
    printf "DONE_FILE\n%!";
    exit 0);
  (* the clauses as the cheap pin takes them: unrewritten *)
  let raw =
    Set.to_list @@ ClauseSetOld.to_formulas
    @@ ClauseSet.to_old_clause_set Map.Poly.empty clauses
  in
  (* [cheap] *)
  (let module Pin = PCSatCommon.SeqPin in
   let live = Pin.cheap_first_live raw in
   match live with
   | [] -> arm "cheap" "no" (sprintf "no-live-clause(of-%d)" (List.length raw))
   | _ -> (
       let single =
         List.filter_map live ~f:(fun l ->
             Option.map (Pin.strengthened_negation ~length:0 [ l ]) ~f:(fun q ->
                 Formula.ast_size (Evaluator.simplify q)))
       in
       let min_single =
         List.min_elt single ~compare:Int.compare |> Option.value ~default:0
       in
       let singles =
         String.concat ~sep:"," (List.map single ~f:Int.to_string)
       in
       (* past the bound, or no question at all over every clause although
          each live clause has one (a name free at a sequence sort in one
          clause and at another sort in another is no free sequence of their
          conjunction): a subset of open clauses can still give a question *)
       let over_subsets what =
         if min_single <= Pin.cheap_max_size then
           arm "cheap" "may"
             (sprintf "%s smallest-single=%d live=%d singles=%s" what
                min_single (List.length live) singles)
         else
           arm "cheap" "no"
             (sprintf "%s smallest-single=%d>%d live=%d" what min_single
                Pin.cheap_max_size (List.length live))
       in
       match Pin.cheap_first raw with
       | `Not_applicable -> over_subsets "all-open:no-joint-free-sequence"
       | `Ask q ->
           arm "cheap" "may"
             (sprintf "asked size=%d live=%d singles=%s"
                (Formula.ast_size (Evaluator.simplify q))
                (List.length live) singles)
       | `Too_large n ->
           over_subsets (sprintf "all-open=%d>%d" n Pin.cheap_max_size)));
  (* [askpin]: the pin is given the ladder problem's clauses as they stand *)
  (let n, k, r = askpin_shape raw in
   if r > 0 then
     arm "askpin" "may"
       (sprintf "%d-of-%d-pinnable-clauses-refused (of %d)" r k n)
   else arm "askpin" "no" (sprintf "pinnable=%d refused=0 (of %d)" k n));
  (* [ARM_ACT_ASKPIN_ONLY]: stop here (the lead-form arms below run the
     sequence instantiation over every clause, minutes on large inputs) *)
  if Option.is_some (Sys.getenv "ARM_ACT_ASKPIN_ONLY") then (
    printf "DONE_FILE\n%!";
    exit 0);
  (* the clauses as the coordinator prepares them, then rewritten *)
  let prepare phi =
    let phi =
      if c.zero_unknown.rewrites.subst_projection_definitions then
        Evaluator.subst_seq_projection_definitions phi
      else phi
    in
    let phi = Evaluator.split_seq_reads_for_validity phi in
    if
      (Coordination.ZeroUnknownConfig.Switch.split_seq_prefix_over_concat c.zero_unknown)
      && not (Coordination.ZeroUnknownConfig.Switch.split_seq_prefix_focus_only c.zero_unknown)
    then Evaluator.rewrite_seq_prefix_over_concat phi
    else phi
  in
  let per_clause = List.map raw ~f:prepare in
  let rewritten =
    if c.zero_unknown.rewrites.onepoint.split then
      List.map per_clause ~f:Evaluator.elim_onepoint_and_split_binders
    else per_clause
  in
  (* [refsk] *)
  (match c.zero_unknown.early_stage.rewritten.max_pieces with
  | None -> arm "refsk" "no" "no-piece-bound-configured"
  | Some n ->
      let counts =
        List.mapi rewritten ~f:(fun i r ->
            ( i,
              PCSatCommon.ClausePieces.leaf_count
                ?max:c.zero_unknown.pieces.bound r ))
      in
      let past = List.filter counts ~f:(fun (_, k) -> k > n) in
      let all_counts =
        String.concat ~sep:","
          (List.map counts ~f:(fun (_, k) -> Int.to_string k))
      in
      if List.is_empty past then
        arm "refsk" "no" (sprintf "none>%d leaf-counts=%s" n all_counts)
      else
        arm "refsk" "may"
          (sprintf "%d-clauses>%d (%s) leaf-counts=%s" (List.length past) n
             (String.concat ~sep:","
                (List.map past ~f:(fun (i, k) -> sprintf "c%d:%d" i k)))
             all_counts));
  (* [unasked] and [openlead]: [prove_valid] over the rewritten clauses with
     every question answered [`Valid], observed through its trace *)
  let obs = ref [] in
  let cur = ref None in
  let close_cur () =
    match !cur with
    | Some o ->
        o.leads <- List.rev o.leads;
        o.over_bound <- List.rev o.over_bound;
        obs := o :: !obs;
        cur := None
    | None -> ()
  in
  let counter_at_open = ref 0 in
  let finish_counter () =
    match !cur with
    | Some o -> o.unasked_lead <- !Inst.lead_forms_unasked_proved - !counter_at_open
    | None -> ()
  in
  Inst.clause_trace :=
    (fun msg ->
      let m = Lazy.force msg in
      try
        Scanf.sscanf m "clause %d: %d pieces" (fun i k ->
            finish_counter ();
            close_cur ();
            counter_at_open := !Inst.lead_forms_unasked_proved;
            cur :=
              Some
                {
                  index = i;
                  pieces = k;
                  leads = [];
                  over_bound = [];
                  asked_groups = 0;
                  unasked_lead = 0;
                })
      with _ -> (
        match !cur with
        | None -> ()
        | Some o -> (
            try
              Scanf.sscanf m "piece forms: order pushed %d, matched %d"
                (fun p q -> o.leads <- (p + q) :: o.leads)
            with _ -> (
              try
                Scanf.sscanf m
                  "grouped question over %d pieces not asked: %d nodes"
                  (fun k s -> o.over_bound <- (k, s) :: o.over_bound)
              with _ -> (
                try
                  Scanf.sscanf m "grouped question over %d pieces%!" (fun _ ->
                      o.asked_groups <- o.asked_groups + 1)
                with _ -> ())))));
  let t0 = Stdlib.Sys.time () in
  let result =
    Inst.prove_valid ~schedule:true ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun _ -> `Valid)
      rewritten
  in
  finish_counter ();
  close_cur ();
  let obs = List.sort !obs ~compare:(fun a b -> Int.compare a.index b.index) in
  printf "PROVE_VALID stub-result=%s cpu=%.1f clauses-traced=%d\n%!"
    (match result with `Valid -> "valid" | `Undecided -> "undecided")
    (Stdlib.Sys.time () -. t0)
    (List.length obs);
  List.iter obs ~f:(fun o ->
      printf "CLAUSE c%d pieces=%d leads=%s over_bound=%s asked_groups=%d unasked_lead_pieces=%d\n"
        o.index o.pieces
        (String.concat ~sep:"," (List.map o.leads ~f:Int.to_string))
        (String.concat ~sep:","
           (List.map o.over_bound ~f:(fun (k, s) -> sprintf "%dx%d" k s)))
        o.asked_groups o.unasked_lead);
  let multi = List.filter obs ~f:(fun o -> o.pieces > 1) in
  let some_lead o = List.exists o.leads ~f:(fun n -> n > 0) in
  let residual_possible = List.filter multi ~f:some_lead in
  let residual_detail () =
    sprintf "residual-only: %d-multi-piece-clauses-with-a-lead-form (%s)"
      (List.length residual_possible)
      (String.concat ~sep:","
         (List.map residual_possible ~f:(fun o -> sprintf "c%d" o.index)))
  in
  (* [unasked] *)
  let unasked = List.filter multi ~f:(fun o -> o.unasked_lead > 0) in
  let over = List.concat_map multi ~f:(fun o -> o.over_bound) in
  let over_detail =
    sprintf "over-bound-groups=%d%s" (List.length over)
      (if List.is_empty over then ""
       else
         " ("
         ^ String.concat ~sep:","
             (List.map over ~f:(fun (k, s) -> sprintf "%dpieces:%dnodes" k s))
         ^ ")")
  in
  (if not (List.is_empty unasked) then
     arm "unasked" "may"
       (sprintf "%d-pieces-in-%d-clauses (%s) %s"
          (List.sum (module Int) unasked ~f:(fun o -> o.unasked_lead))
          (List.length unasked)
          (String.concat ~sep:","
             (List.map unasked ~f:(fun o -> sprintf "c%d:%d" o.index o.unasked_lead)))
          over_detail)
   else if not (List.is_empty residual_possible) then
     arm "unasked" "may" (residual_detail () ^ " " ^ over_detail)
   else arm "unasked" "no" (sprintf "no-lead-form-in-a-multi-piece-clause %s" over_detail));
  (* [openlead] *)
  let first_lead =
    List.filter multi ~f:(fun o ->
        match o.leads with n :: _ -> n > 0 | [] -> false)
  in
  if not (List.is_empty first_lead) then
    arm "openlead" "may"
      (sprintf "%d-clauses-first-piece-has-lead (%s) multi-piece-clauses=%d"
         (List.length first_lead)
         (String.concat ~sep:","
            (List.map first_lead ~f:(fun o ->
                 sprintf "c%d:%dpieces" o.index o.pieces)))
         (List.length multi))
  else if not (List.is_empty residual_possible) then
    arm "openlead" "may" (residual_detail ())
  else
    arm "openlead" "no"
      (sprintf "no-lead-form-in-a-multi-piece-clause multi-piece-clauses=%d"
         (List.length multi));
  printf "DONE_FILE\n%!"
