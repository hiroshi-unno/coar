(* Does the solution checker's instance stage build the forms of the
 * configuration it is given, whether or not a zero-unknown verdict (or the
 * Houdini pre-pass) ran earlier in the process?
 *
 * The instantiation reads process-wide switches whose module defaults are
 * [false] while several configuration defaults are [true]; the verdict and
 * the pre-pass set them from the coordinator configuration before asking.
 * The checker is handed that configuration ([~ladder]) and sets them too.
 * Checked below, in this order, in one fresh process:
 *   - the constraint [len f0 != n0 \/ exists w. len w = n0 + 1 /\ e0 =
 *     w[n0] /\ forall k in [0, n0). w[k] = f0[k]] (valid at [f0 ++ seq.unit
 *     e0], a term written nowhere), and a concatenation stated pointwise
 *     (valid at [a ++ b]), are NOT proved by the stage without the
 *     configuration, the switches being at their module defaults -- what the
 *     checker did before it was given one;
 *   - with the default coordinator configuration and no setter run before,
 *     both are proved, and every switch the configuration sets reads as
 *     configured afterwards;
 *   - after a setter ran with a configuration turning the instantiation's
 *     candidate switches off (another instance's ladder), and after a setter
 *     ran with the default configuration (this instance's own ladder), the
 *     answer is the same;
 *   - an invalid variant ([w[n0] = e0 + 1] beside [e0 = w[n0]]) is never
 *     proved.
 *
 * Build and run from the repository root with
 *   dune build test/checker_ladder_switches.exe && ./_build/default/test/checker_ladder_switches.exe
 * Expected output: "N ok, 0 violations". *)
open Core
open Ast
open Ast.LogicOld
module Coord = Coordination.Coordinator
module Inst = Coord.NoUnknownSeqInst
module Cvc5 = PCSatCommon.Cvc5Proof
module ScalarPin = PCSatCommon.ScalarPin

let ok = ref 0
let bad = ref 0

let check what cond =
  if cond then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" what)

let focused_shape_choices () =
  Ast.Evaluator.isolate_through_ite_enabled ()
  && Ast.Evaluator.keep_single_cons_binders_enabled ()
  && Ast.Evaluator.split_single_cons_equations_enabled ()
  && Ast.Evaluator.constructor_point_testers_enabled ()
  && Ast.Evaluator.merge_guarded_definitions_enabled ()

let wait_until flag =
  while not (Atomic.get flag) do
    Domain.cpu_relax ()
  done

let se = T_int.SInt
let si = T_seq.SSeq se
let st = T_int.SInt
let v n s = Term.mk_var (Ident.Tvar n) s
let len s = T_seq.mk_len se s
let nth s i = T_seq.mk_nth se s i
let zero = T_int.zero ()
let one = T_int.one ()
let e0 = v "e0" st

let sv n = v n si

let f0 = sv "f0" and n0 = v "n0" st and a = sv "a" and b = sv "b"

let append_piece ?(bad = false) () =
  let w = sv "aw2" and k = v "ak2" st in
  Formula.or_of
    [
      Formula.neq (len f0) n0;
      Formula.mk_exists
        [ (Ident.Tvar "aw2", si) ]
        (Formula.and_of
           [
             Formula.eq (len w) (T_int.mk_add n0 one);
             Formula.eq e0 (nth w n0);
             (if bad then Formula.eq (nth w n0) (T_int.mk_add e0 one)
              else Formula.mk_true ());
             Formula.mk_forall
               [ (Ident.Tvar "ak2", st) ]
               (Formula.or_of
                  [ Formula.lt k zero; Formula.geq k n0; Formula.eq (nth w k) (nth f0 k) ]);
           ]);
    ]

let pw_piece =
  let w = sv "pv" and k1 = v "pk1" st and k2 = v "pk2" st in
  Formula.mk_exists [ (Ident.Tvar "pv", si) ]
    (Formula.and_of
      [
        Formula.eq (len w) (T_int.mk_add (len a) (len b));
        Formula.mk_forall
          [ (Ident.Tvar "pk1", st) ]
          (Formula.or_of
             [ Formula.lt k1 zero; Formula.geq k1 (len a); Formula.eq (nth w k1) (nth a k1) ]);
        Formula.mk_forall
          [ (Ident.Tvar "pk2", st) ]
          (Formula.or_of
             [
               Formula.lt k2 (len a);
               Formula.geq k2 (len w);
               Formula.eq (nth w k2) (nth b (T_int.mk_sub k2 (len a)));
             ]);
      ])


let ladder : Coord.Config.t =
  match
    Coord.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "the coordinator configuration did not load as an instance"
  | Error e -> failwith (Error.to_string_hum e)

(* the matched-forms argument the solver derives from the same configuration *)
let matched =
  if ladder.zero_unknown.matched_instances.forms then
    Some
      ( ladder.zero_unknown.matched_instances.aligned_hyps,
        ladder.zero_unknown.matched_instances.hyp_budget )
  else None

let prove ?ladder phi =
  PCSat.WitnessChecker.valid_by_instances ?matched ?ladder ~id:None phi

let policy_field name ok =
  if not ok then eprintf "candidate policy mismatch: %s\n" name;
  ok

let candidate_policy_matches (p : Inst.candidate_policy) =
  policy_field "onepoint_split_forms" (Bool.equal p.cfg_onepoint_split_forms (ladder.zero_unknown.rewrites.onepoint.split))
  && policy_field "contextual_ite_extra_form"
       (Bool.equal p.cfg_contextual_ite_extra_form
          (match ladder.zero_unknown.rewrites.contextual_ite with
          | Coordination.ZeroUnknownConfig.As_extra_form -> true
          | Coordination.ZeroUnknownConfig.No_contextual_ite
          | Coordination.ZeroUnknownConfig.In_place -> false))
  && policy_field "instantiate_element_binders" (Bool.equal p.cfg_instantiate_element_binders (ladder.zero_unknown.seq_instantiation.element_binders))
  && policy_field "instantiate_index_map_binders" (Bool.equal p.cfg_instantiate_index_map_binders (ladder.zero_unknown.seq_instantiation.index_map_binders))
  && policy_field "window_element_instances" (Bool.equal p.cfg_window_element_instances (ladder.zero_unknown.seq_instantiation.window_element_instances))
  && policy_field "seq_array_view_candidates" (Bool.equal p.cfg_seq_array_view_candidates (ladder.zero_unknown.candidates.seq_array_view))
  && policy_field "pointwise_array_witnesses" (Bool.equal p.cfg_pointwise_array_witnesses (ladder.zero_unknown.candidates.pointwise_array))
  && policy_field "pointwise_seq_literals" (Bool.equal p.cfg_pointwise_seq_literals (ladder.zero_unknown.candidates.pointwise_seq_literal))
  && policy_field "witness_forms" (Bool.equal p.cfg_witness_forms (ladder.zero_unknown.seq_instantiation.witness_forms))
  && policy_field "single_index_map_witness_forms" (Bool.equal p.cfg_single_index_map_witness_forms (ladder.zero_unknown.seq_instantiation.single_index_map_witness_forms))
  && policy_field "drop_array_hypotheses" (Bool.equal p.cfg_drop_array_hypotheses (ladder.zero_unknown.seq_instantiation.drop_array_hypotheses))
  && policy_field "unwrap_embedded_formulas_before_instantiation" (Bool.equal p.cfg_unwrap_embedded_formulas_before_instantiation (ladder.zero_unknown.rewrites.unwrap_embedded_formulas))
  && policy_field "skolemize_positive_universals_before_instantiation" (Bool.equal p.cfg_skolemize_positive_universals_before_instantiation (ladder.zero_unknown.rewrites.skolemize_positive_universals))
  && policy_field "cancel_forced_sequence_binders_before_instantiation" (Bool.equal p.cfg_cancel_forced_sequence_binders_before_instantiation (ladder.zero_unknown.rewrites.cancel_forced_sequence_binders))
  && policy_field "offset_int_candidates" (Bool.equal p.cfg_offset_int_candidates (Coordination.ZeroUnknownConfig.Switch.offset_int_candidates ladder.zero_unknown))
  && policy_field "array_read_int_candidates" (Bool.equal p.cfg_array_read_int_candidates (ladder.zero_unknown.candidates.array_read_int))
  && policy_field "index_map_shift_candidates" (Bool.equal p.cfg_index_map_shift_candidates (ladder.zero_unknown.candidates.index_map.shift))
  && policy_field "index_map_join_candidates" (Bool.equal p.cfg_index_map_join_candidates (ladder.zero_unknown.candidates.index_map.join))
  && policy_field "literal_range_int_candidates" (Bool.equal p.cfg_literal_range_int_candidates (ladder.zero_unknown.candidates.literal_range_int))
  && policy_field "recfun_predecessor_int_candidates" (Bool.equal p.cfg_recfun_predecessor_int_candidates (ladder.zero_unknown.candidates.recfun_predecessor_int))
  && policy_field "nested_focus_forms" (Bool.equal p.cfg_nested_focus_forms (ladder.zero_unknown.candidates.nested_focus_forms))
  && policy_field "element_candidates_through_constructors" (Bool.equal p.cfg_element_candidates_through_constructors (ladder.zero_unknown.candidates.through_constructors))
  && policy_field "bool_binder_candidates" (Bool.equal p.cfg_bool_binder_candidates (ladder.zero_unknown.candidates.bool_binder))
  && policy_field "split_seq_prefix_over_concat" (Bool.equal p.cfg_split_seq_prefix_over_concat (Coordination.ZeroUnknownConfig.Switch.split_seq_prefix_over_concat ladder.zero_unknown))
  && policy_field "split_seq_prefix_focus_only" (Bool.equal p.cfg_split_seq_prefix_focus_only (Coordination.ZeroUnknownConfig.Switch.split_seq_prefix_focus_only ladder.zero_unknown))
  && policy_field "offset_int_candidates_chain_only" (Bool.equal p.cfg_offset_int_candidates_chain_only (Coordination.ZeroUnknownConfig.Switch.offset_int_candidates_chain_only ladder.zero_unknown))
  && policy_field "chain_candidates_free_only" (Bool.equal p.cfg_chain_candidates_free_only (ladder.zero_unknown.candidates.chain_free_only))
  && policy_field "chain_concat_candidates" (Bool.equal p.cfg_chain_concat_candidates (ladder.zero_unknown.candidates.chain_concat))
  && policy_field "chain_focus_forms" (Bool.equal p.cfg_chain_focus_forms (ladder.zero_unknown.chains.focus.form))
  && policy_field "chain_focus_push_witnesses" (Bool.equal p.cfg_chain_focus_push_witnesses (ladder.zero_unknown.chains.focus.push_witnesses))
  && policy_field "case_split_index_forms" (Bool.equal p.cfg_case_split_index_forms (Coordination.ZeroUnknownConfig.Switch.case_split_index_forms ladder.zero_unknown))
  && policy_field "index_case_max_size_ratio" (Option.equal Float.equal p.cfg_index_case_max_size_ratio (Coordination.ZeroUnknownConfig.Switch.case_split_index_max_size_ratio ladder.zero_unknown))
  && policy_field "lazy_plain_form" (Bool.equal p.cfg_lazy_plain_form (ladder.zero_unknown.seq_instantiation.lazy_plain_form))
  && policy_field "piece_max_nodes" (Option.equal Int.equal p.cfg_piece_max_nodes (ladder.zero_unknown.seq_instantiation.max_nodes))
  && policy_field "piece_max_int_input_nodes" (Option.equal Int.equal p.cfg_piece_max_int_input_nodes (ladder.zero_unknown.seq_instantiation.max_int_input_nodes))
  && policy_field "chain_assoc_match_forms" (Bool.equal p.cfg_chain_assoc_match_forms (ladder.zero_unknown.chains.assoc_match))
  && policy_field "prepend_unit_candidates" (Bool.equal p.cfg_prepend_unit_candidates (ladder.zero_unknown.candidates.prepend_unit))
  && policy_field "pointwise_concat_candidates" (Bool.equal p.cfg_pointwise_concat_candidates (ladder.zero_unknown.candidates.pointwise_concat))
  && policy_field "singleton_extension_candidates" (Bool.equal p.cfg_singleton_extension_candidates (ladder.zero_unknown.candidates.singleton_extension))
  && policy_field "uncapped_conjunction_pieces" (Bool.equal p.cfg_uncapped_conjunction_pieces (ladder.zero_unknown.pieces.uncapped_conjunctions))

let onepoint_policy_matches (p : Ast.Evaluator.onepoint_policy) =
  Bool.equal p.split_constructor_equations
    ladder.zero_unknown.rewrites.split_constructor_equations
  && Bool.equal p.onepoint_array_reads
       ladder.zero_unknown.rewrites.onepoint.array_reads
  && Bool.equal p.contextual_ite
       (match ladder.zero_unknown.rewrites.contextual_ite with
       | Coordination.ZeroUnknownConfig.In_place -> true
       | Coordination.ZeroUnknownConfig.No_contextual_ite
       | Coordination.ZeroUnknownConfig.As_extra_form -> false)
  && Bool.equal p.surjective_pairing
       (Coordination.ZeroUnknownConfig.Switch.surjective_pairing
          ladder.zero_unknown)
  && Bool.equal p.surjective_pairing_nested
       (Coordination.ZeroUnknownConfig.Switch.surjective_pairing_nested
          ladder.zero_unknown)
  && Bool.equal p.lift_spine_blocks
       ladder.zero_unknown.rewrites.lift_spine_blocks
  && not p.isolate_through_ite
  && not p.keep_single_cons_binders
  && not p.split_single_cons_equations
  && not p.constructor_point_testers
  && not p.merge_guarded_definitions

let proof_route_signature = function
  | None -> None
  | Some (p : Inst.proof_route_policy) ->
      Some
        ( Option.is_some p.lemma_first,
          p.lemma_before_retry,
          p.lemma_after_form_timeout,
          Option.is_some p.lemma_application_prover,
          Option.is_some p.undecided_piece_prover,
          p.cvc5_on_undecided_form )

let () =
  (* first, before any setter: the module defaults *)
  check "without the configuration, the module defaults do not prove it"
    (not (prove (append_piece ())));
  check "without the configuration, nor the pointwise constraint"
    (not (prove pw_piece));
  let fresh = prove ~ladder (append_piece ()) in
  check "fresh process, configuration given: proved" fresh;
  check "fresh process, configuration given: the pointwise one too"
    (prove ~ladder pw_piece);
  check "the matched policy reads as configured after the check"
    (Option.value_map (Inst.configured_matched_policy ()) ~default:false
       ~f:(fun p ->
         Bool.equal p.forms ladder.zero_unknown.matched_instances.forms
         && Option.equal Int.equal p.hyp_budget
              ladder.zero_unknown.matched_instances.hyp_budget
         && Bool.equal p.aligned_hyps
              ladder.zero_unknown.matched_instances.aligned_hyps
         && Bool.equal p.element_candidates
              ladder.zero_unknown.matched_instances.element
         && Bool.equal p.chain_join_candidates
              ladder.zero_unknown.matched_instances.chain_join
         && Bool.equal p.chain_join_direct_reads
              ladder.zero_unknown.chains.join.direct_reads
         && Bool.equal p.chain_join_forms_first
              ladder.zero_unknown.chains.join.forms_first
         && Bool.equal p.last_index_candidates
              ladder.zero_unknown.matched_instances.last_index
         && Bool.equal p.collections_only
              ladder.zero_unknown.matched_instances.collections_only
         && Bool.equal p.chain_join_focused
              ladder.zero_unknown.chains.join.focused
         && Bool.equal p.assoc_open
              ladder.zero_unknown.matched_instances.assoc_open
         && Option.equal Int.equal p.max_form_size
              ladder.zero_unknown.matched_instances.max_form_size
         && Option.equal Int.equal p.max_chain_join_focus_size
              ladder.zero_unknown.chains.join.max_focus_size
         && Bool.equal p.bound_before_ranking
              ladder.zero_unknown.matched_instances.bound_before_ranking
         && Bool.equal p.goal_directed
              ladder.zero_unknown.matched_instances.goal_directed)
    && Bool.equal (Inst.ground_funapps_linear_enabled ())
         ladder.zero_unknown.seq_instantiation.ground_funapps_linear
    && Option.value_map (Inst.configured_grouping_policy ()) ~default:false
         ~f:(fun p ->
           Bool.equal p.group_forms
             (Coordination.ZeroUnknownConfig.Switch.group_piece_forms ladder.zero_unknown)
           && Bool.equal p.share_simplify
                (Coordination.ZeroUnknownConfig.Switch.share_piece_simplify ladder.zero_unknown)
           && Option.equal Int.equal p.max_nodes
                (Coordination.ZeroUnknownConfig.Switch.group_question_max_nodes ladder.zero_unknown)
           && Bool.equal p.replay_names
                (Coordination.ZeroUnknownConfig.Switch.replay_piece_fresh_names ladder.zero_unknown)
           && Bool.equal p.open_groups
                (Coordination.ZeroUnknownConfig.Switch.group_open_pieces ladder.zero_unknown)
           && Bool.equal p.lead_before
                (Coordination.ZeroUnknownConfig.Switch.lead_forms_before_grouping ladder.zero_unknown)
           && Bool.equal p.lead_under_open
                (Coordination.ZeroUnknownConfig.Switch.lead_forms_under_open_grouping ladder.zero_unknown)
           && Bool.equal p.lead_unasked
                (Coordination.ZeroUnknownConfig.Switch.lead_forms_for_unasked_groups ladder.zero_unknown)
           && Option.equal Int.equal p.lead_open_min_nodes
                (Coordination.ZeroUnknownConfig.Switch.lead_forms_under_open_grouping_min_nodes
                   ladder.zero_unknown))
    && Option.value_map (Inst.configured_sharing_policy ()) ~default:false
         ~f:(fun p ->
           Bool.equal p.premise_instances
             ladder.zero_unknown.pieces.share.premise_instances
           && Bool.equal p.replayed_int_instances
                ladder.zero_unknown.pieces.share.replayed_int_instances
           && Bool.equal p.deep_shapes
                ladder.zero_unknown.pieces.share.deep_shapes)
    && Bool.equal
         (Option.value (Inst.configured_true_forms_proved ()) ~default:false)
         ladder.zero_unknown.external_.proof_shortcuts
    && Option.value_map (Cvc5.configured_policy ()) ~default:false ~f:(fun p ->
         Bool.equal p.shortcuts ladder.zero_unknown.external_.proof_shortcuts
         && Bool.equal p.rename_reserved
              ladder.zero_unknown.external_.cvc5_spelling.rename_reserved_symbols
         && Bool.equal p.unindex_recursive
              ladder.zero_unknown.external_.cvc5_spelling.unindex_recursive_functions)
    && Option.value_map (Inst.configured_proof_route_policy ()) ~default:false
         ~f:(fun p ->
           Bool.equal (Option.is_some p.lemma_first)
             (Coordination.ZeroUnknownConfig.Switch.lemma_route_first_on_partial
                ladder.zero_unknown)
           && Bool.equal p.lemma_before_retry
                (Coordination.ZeroUnknownConfig.Switch.lemma_application_before_cvc5
                   ladder.zero_unknown)
           && Bool.equal p.lemma_after_form_timeout
                (Coordination.ZeroUnknownConfig.Switch.lemma_application_after_form_timeout
                   ladder.zero_unknown)
           && Bool.equal (Option.is_some p.lemma_application_prover)
                (Option.is_some
                   (Coordination.ZeroUnknownConfig.Switch.lemma_application_ms
                      ladder.zero_unknown))
           && Bool.equal (Option.is_some p.undecided_piece_prover)
                (Option.is_some
                   (Coordination.ZeroUnknownConfig.Switch.ladder_cvc5_retry_ms
                      ladder.zero_unknown))
           && Bool.equal p.cvc5_on_undecided_form
                (Coordination.ZeroUnknownConfig.Switch.ladder_cvc5_on_undecided_form
                   ladder.zero_unknown)
           && p.lemma_first_bounded (fun () -> true))
    && Option.value_map (Inst.configured_candidate_policy ()) ~default:false
         ~f:candidate_policy_matches
    && Option.value_map (Ast.Evaluator.configured_onepoint_policy ())
         ~default:false ~f:onepoint_policy_matches
    && Bool.equal
         (Option.value (ScalarPin.configured_binder_free_chain_bound ())
            ~default:false)
         (Coordination.ZeroUnknownConfig.Switch.pin_scalars_binder_free_chain_bound
            ladder.zero_unknown));
  let parent_policy = Inst.configured_matched_policy () in
  check "a child domain inherits the complete matched policy"
    (Poly.equal
       (Domain.join (Domain.spawn Inst.configured_matched_policy))
       parent_policy);
  check "a child domain inherits the ground application collector"
    (Bool.equal
       (Domain.join (Domain.spawn Inst.ground_funapps_linear_enabled))
       ladder.zero_unknown.seq_instantiation.ground_funapps_linear);
  check "a child's collector replacement does not change its parent"
    (let before = Inst.ground_funapps_linear_enabled () in
     let child =
       Domain.spawn (fun () ->
           Inst.set_ground_funapps_linear (not before);
           Inst.ground_funapps_linear_enabled ())
     in
     Bool.equal (Domain.join child) (not before)
     && Bool.equal (Inst.ground_funapps_linear_enabled ()) before);
  check "a child's matched policy replacement does not change its parent"
    (match parent_policy with
    | None -> false
    | Some p ->
        let child =
          Domain.spawn (fun () ->
              Inst.set_matched_policy { p with forms = not p.forms };
              Inst.configured_matched_policy ())
        in
        ignore (Domain.join child : Inst.matched_policy option);
        Poly.equal (Inst.configured_matched_policy ()) parent_policy);
  let parent_grouping = Inst.configured_grouping_policy () in
  check "a child domain inherits the complete grouping policy"
    (Poly.equal
       (Domain.join (Domain.spawn Inst.configured_grouping_policy))
       parent_grouping);
  check "a child's grouping replacement does not change its parent"
    (match parent_grouping with
    | None -> false
    | Some p ->
        let child =
          Domain.spawn (fun () ->
              Inst.set_grouping_policy { p with group_forms = not p.group_forms };
              Inst.configured_grouping_policy ())
        in
        ignore (Domain.join child : Inst.grouping_policy option);
        Poly.equal (Inst.configured_grouping_policy ()) parent_grouping);
  let parent_sharing = Inst.configured_sharing_policy () in
  check "a child domain inherits the complete sharing policy"
    (Poly.equal
       (Domain.join (Domain.spawn Inst.configured_sharing_policy))
       parent_sharing);
  check "a child's sharing replacement does not change its parent"
    (match parent_sharing with
    | None -> false
    | Some p ->
        let child =
          Domain.spawn (fun () ->
              Inst.set_sharing_policy
                { p with premise_instances = not p.premise_instances };
              Inst.configured_sharing_policy ())
        in
        ignore (Domain.join child : Inst.sharing_policy option);
        Poly.equal (Inst.configured_sharing_policy ()) parent_sharing);
  let parent_cvc5 = Cvc5.configured_policy () in
  check "a child domain inherits the cvc5 policy"
    (Poly.equal
       (Domain.join (Domain.spawn Cvc5.configured_policy))
       parent_cvc5);
  check "a child's cvc5 policy replacement does not change its parent"
    (match parent_cvc5 with
    | None -> false
    | Some p ->
        let child =
          Domain.spawn (fun () ->
              Cvc5.set_policy { p with shortcuts = not p.shortcuts };
              Cvc5.configured_policy ())
        in
        ignore (Domain.join child : Cvc5.policy option);
        Poly.equal (Cvc5.configured_policy ()) parent_cvc5);
  let parent_candidates = Inst.configured_candidate_policy () in
  check "a child domain inherits the complete candidate policy"
    (Poly.equal
       (Domain.join (Domain.spawn Inst.configured_candidate_policy))
       parent_candidates);
  check "a child's candidate-policy replacement does not change its parent"
    (match parent_candidates with
    | None -> false
    | Some p ->
        let child =
          Domain.spawn (fun () ->
              Inst.set_candidate_policy
                { p with cfg_witness_forms = not p.cfg_witness_forms };
              Inst.configured_candidate_policy ())
        in
        ignore (Domain.join child : Inst.candidate_policy option);
        Poly.equal (Inst.configured_candidate_policy ()) parent_candidates);
  let parent_onepoint = Ast.Evaluator.configured_onepoint_policy () in
  check "a child domain inherits the complete one-point rewrite policy"
    (Poly.equal
       (Domain.join
          (Domain.spawn Ast.Evaluator.configured_onepoint_policy))
       parent_onepoint);
  check "a child's one-point rewrite policy does not change its parent"
    (match parent_onepoint with
    | None -> false
    | Some p ->
        let child =
          Domain.spawn (fun () ->
              Ast.Evaluator.set_onepoint_policy
                {
                  p with
                  split_constructor_equations =
                    not p.split_constructor_equations;
                };
              Ast.Evaluator.configured_onepoint_policy ())
        in
        ignore (Domain.join child : Ast.Evaluator.onepoint_policy option);
        Poly.equal
          (Ast.Evaluator.configured_onepoint_policy ())
          parent_onepoint);
  check "the shape-rewrite scope overrides and restores the one-point policy"
    (match parent_onepoint with
    | None -> false
    | Some _ ->
        let inside =
          Ast.Evaluator.with_shape_rewrites (fun () ->
              Option.value_map
                (Ast.Evaluator.configured_onepoint_policy ()) ~default:false
                ~f:(fun p ->
                  p.surjective_pairing
                  && p.surjective_pairing_nested
                  && p.lift_spine_blocks)
              && focused_shape_choices ())
        in
        inside
        && Poly.equal
             (Ast.Evaluator.configured_onepoint_policy ())
             parent_onepoint);
  let a_inside = Atomic.make false in
  let b_inside = Atomic.make false in
  let a_outside = Atomic.make false in
  let a =
    Domain.spawn (fun () ->
        Ast.Evaluator.with_shape_rewrites (fun () ->
            Atomic.set a_inside true;
            wait_until b_inside);
        Atomic.set a_outside true)
  in
  let b =
    Domain.spawn (fun () ->
        wait_until a_inside;
        Ast.Evaluator.with_shape_rewrites (fun () ->
            Atomic.set b_inside true;
            wait_until a_outside;
            focused_shape_choices ()))
  in
  let b_kept_its_policy = Domain.join b in
  Domain.join a;
  check "overlapping shape-rewrite scopes do not restore each other's choices"
    (b_kept_its_policy && not (focused_shape_choices ()));
  let outer_restored = ref false in
  let raised =
    try
      Ast.Evaluator.with_keep_single_cons_binders true (fun () ->
          (try
             Ast.Evaluator.with_keep_single_cons_binders false (fun () ->
                 raise Exit)
           with Exit ->
             outer_restored :=
               Ast.Evaluator.keep_single_cons_binders_enabled ());
          failwith "outer")
    with Failure _ -> true
  in
  check "nested keep-single-constructor scopes restore after exceptions"
    (raised && !outer_restored
    && not (Ast.Evaluator.keep_single_cons_binders_enabled ()));
  let timeout_raised =
    match
      Ast.Evaluator.with_keep_single_cons_binders true (fun () ->
          raise Common.Timer.Timeout)
    with
    | exception Common.Timer.Timeout -> true
    | _ -> false
  in
  check "one-point policy scope preserves a timeout and restores its choice"
    (timeout_raised
    && not (Ast.Evaluator.keep_single_cons_binders_enabled ()));
  let parent_chain_bound = ScalarPin.configured_binder_free_chain_bound () in
  check "a child domain inherits the scalar-pin chain-bound policy"
    (Poly.equal
       (Domain.join
          (Domain.spawn ScalarPin.configured_binder_free_chain_bound))
       parent_chain_bound);
  check "a child's scalar-pin chain-bound policy does not change its parent"
    (match parent_chain_bound with
    | None -> false
    | Some enabled ->
        let child =
          Domain.spawn (fun () ->
              ScalarPin.set_binder_free_chain_bound (not enabled);
              ScalarPin.configured_binder_free_chain_bound ())
        in
        ignore (Domain.join child : bool option);
        Poly.equal
          (ScalarPin.configured_binder_free_chain_bound ())
          parent_chain_bound);
  let index_asker _ = `Valid in
  check "the index-case asker scope restores the configured absence"
    (Option.is_none (Inst.index_case_ask_here ())
    && Inst.with_index_case_ask (Some index_asker) (fun () ->
           Option.is_some (Inst.index_case_ask_here ()))
    && Option.is_none (Inst.index_case_ask_here ()));
  check "a child domain inherits the scoped index-case asker"
    (Inst.with_index_case_ask (Some index_asker) (fun () ->
         Domain.join
           (Domain.spawn (fun () ->
                Option.is_some (Inst.index_case_ask_here ())))));
  check "an exceptional index-case asker scope restores its predecessor"
    (let raised =
       try
         Inst.with_index_case_ask (Some index_asker) (fun () ->
             failwith "index-case-scope-test")
       with Failure message -> String.equal message "index-case-scope-test"
     in
     raised && Option.is_none (Inst.index_case_ask_here ()));
  let parent_proof_route = Inst.configured_proof_route_policy () in
  check "a child domain inherits the proof-route policy"
    (Poly.equal
       (proof_route_signature
          (Domain.join (Domain.spawn Inst.configured_proof_route_policy)))
       (proof_route_signature parent_proof_route));
  check "a child's proof-route replacement does not change its parent"
    (match parent_proof_route with
    | None -> false
    | Some p ->
        let child =
          Domain.spawn (fun () ->
              Inst.set_proof_route_policy
                { p with cvc5_on_undecided_form = not p.cvc5_on_undecided_form };
              Inst.configured_proof_route_policy ())
        in
        ignore (Domain.join child : Inst.proof_route_policy option);
        Poly.equal
          (proof_route_signature (Inst.configured_proof_route_policy ()))
          (proof_route_signature parent_proof_route));
  let parent_true_forms = Inst.configured_true_forms_proved () in
  check "a child domain inherits the true-form shortcut policy"
    (Poly.equal
       (Domain.join (Domain.spawn Inst.configured_true_forms_proved))
       parent_true_forms);
  check "a child's true-form replacement does not change its parent"
    (match parent_true_forms with
    | None -> false
    | Some value ->
        let child =
          Domain.spawn (fun () ->
              Inst.set_true_forms_proved (not value);
              Inst.configured_true_forms_proved ())
        in
        ignore (Domain.join child : bool option);
        Poly.equal (Inst.configured_true_forms_proved ()) parent_true_forms);
  let trace_calls = Atomic.make 0 in
  let note_trace () = ignore (Atomic.fetch_and_add trace_calls 1 : int) in
  let trace_policy : Inst.trace_policy =
    {
      form_built = (fun _ _ -> note_trace ());
      clause = (fun _ -> note_trace ());
    }
  in
  check "the sequence trace scope restores the configured absence"
    (Option.is_none (Inst.configured_trace_policy ())
    && Inst.with_trace_policy trace_policy (fun () ->
           (Inst.form_built_trace_here ()) 0. None;
           (Inst.clause_trace_here ()) (lazy "parent");
           Option.is_some (Inst.configured_trace_policy ()))
    && Option.is_none (Inst.configured_trace_policy ())
    && Int.equal (Atomic.get trace_calls) 2);
  check "a child domain inherits the scoped sequence trace callbacks"
    (Inst.with_trace_policy trace_policy (fun () ->
         Domain.join
           (Domain.spawn (fun () ->
                (Inst.clause_trace_here ()) (lazy "child");
                Option.is_some (Inst.configured_trace_policy ()))))
    && Int.equal (Atomic.get trace_calls) 3);
  check "an exceptional sequence trace scope restores its predecessor"
    (let raised =
       try
         Inst.with_trace_policy trace_policy (fun () ->
             failwith "trace-scope-test")
       with Failure message -> String.equal message "trace-scope-test"
     in
     raised && Option.is_none (Inst.configured_trace_policy ()));
  (* another instance's ladder, its candidate switches off *)
  Coord.LadderSwitches.set
    {
      ladder with
      zero_unknown =
        {
          ladder.zero_unknown with
          matched_instances =
            {
              ladder.zero_unknown.matched_instances with
              element = false;
              chain_join = false;
              assoc_open = false;
            };
          chains =
            {
              ladder.zero_unknown.chains with
              join =
                {
                  ladder.zero_unknown.chains.join with
                  focused = false;
                };
            };
          seq_instantiation =
            {
              ladder.zero_unknown.seq_instantiation with
              witness_forms = false;
            };
          candidates =
            {
              ladder.zero_unknown.candidates with
              chain_concat = false;
              pointwise_array = false;
              seq_array_view = false;
            };
        };
    };
  check "after another configuration's ladder: the same answer"
    (Bool.equal fresh (prove ~ladder (append_piece ())));
  (* this instance's own ladder *)
  Coord.LadderSwitches.set ladder;
  check "after the same configuration's ladder: the same answer"
    (Bool.equal fresh (prove ~ladder (append_piece ())));
  check "an invalid variant is never proved"
    (not (prove ~ladder (append_piece ~bad:true ())));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
