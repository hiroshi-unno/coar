(* Does constructing and using preprocessors leave the legacy fallback
   switches unchanged?  Configured preprocessors carry their settings in a
   domain-local policy; the public atomics and refs remain only for focused
   tests and callers that use the underlying helpers directly. *)
open Core
open Ast

module PE = Preprocessing.PvarEliminator

let option_int = function None -> "none" | Some n -> Int.to_string n
let bool b = Bool.to_string b

let snapshot () =
  [
    ("subsume-hash", bool (Atomic.get PE.ClauseSubsume.hash_prefilter));
    ("subsume-interned", bool (Atomic.get PE.ClauseSubsume.interned));
    ("subsume-persistent", bool (Atomic.get PE.ClauseSubsume.persistent));
    ("resolution-index", bool (Atomic.get PE.resolution_index));
    ("cnf-shared-fvs", bool (Atomic.get PE.cnf_shared_fvs));
    ("resolution-atom-pvs", bool (Atomic.get PE.resolution_atom_pvs_memo));
    ("resolution-avoid-seen", bool (Atomic.get PE.resolution_avoid_seen));
    ("widest-first", bool (Atomic.get PE.widest_first));
    ("words-first", bool (Atomic.get PE.words_first));
    ("seq-axioms-first", option_int (Atomic.get PE.seq_axioms_first_ms));
    ("words-keep-proved", bool (Atomic.get PE.words_keep_proved));
    ("defer-round", bool (Atomic.get PE.defer_pure_to_round_end));
    ("defer-verdict", bool (Atomic.get PE.defer_pure_to_verdict));
    ("words-full-major", option_int (Atomic.get PE.words_full_major_every));
    ("factor-equalities", bool (Atomic.get PE.implied_factor_equalities));
    ("kill-factor", option_int (Atomic.get PE.valid_kill_factor));
    ("reask-rlimit", option_int (Atomic.get PE.valid_reask_rlimit));
    ("onepoint", bool (Atomic.get PE.onepoint_questions));
    ("cvc5-rlimit", option_int (Atomic.get PE.cvc5_rlimit));
    ( "pieces-first",
      match Atomic.get PE.pieces_first with
      | None -> "none"
      | Some (z3, cvc5) -> sprintf "%d/%s" z3 (option_int cvc5) );
    ("fork-margin", option_int (Atomic.get PE.fork_quantified_margin_ms));
    ("fork-seq", bool (Atomic.get PE.fork_seq_unreturning));
    ("invalid-first", option_int (Atomic.get PE.invalid_first_ms));
    ("complete-max", option_int (Atomic.get PE.complete_max_resolvents));
    ("complete-self", bool (Atomic.get PE.complete_skip_self_loop));
    ( "complete-normalise",
      bool (Atomic.get PE.complete_early_exit_while_normalising) );
    ("split-binders", bool (Atomic.get PE.split_int_binders_at_ite));
    ("factor-rests", bool (Atomic.get PE.factor_shared_rests_on));
    ("exclusive-guards", bool (Atomic.get PE.exclusive_guards_on));
    ("cnf-tree", bool (Atomic.get PE.cnf_clause_tree));
    ("resolvent-cnf-tree", bool (Atomic.get PE.resolvent_cnf_clause_tree));
    ("shared-resolvent", bool (Atomic.get PE.shared_resolvent_normalise));
    ("reuse-cnf", bool (Atomic.get PE.reuse_unassigned_cnf));
    ("max-growth", option_int (Atomic.get PE.resolution_max_growth));
    ("alpha-dedup", bool !(PE.AlphaDedup.enabled));
    ("joint", bool !(PE.joint_condense));
    ("drop-derived", bool !(PE.drop_derived_premises));
    ("joint-prune", bool !(PE.joint_prune_doomed));
    ("merge-prune", bool !(PE.merge_pattern_prune));
    ("unknown-free-condense", bool !(PE.condense_unknown_free_resolvents));
    ("fruitless", bool !(PE.condense_fruitless_memo));
    ("fruitless-min", Int.to_string !(PE.condense_fruitless_min_checks));
    ("private-copies", bool !(PE.condense_private_copies));
    ("canonical-names", bool !(PE.condense_canonical_names));
    ("merge-gate", Int.to_string !(PE.merge_pattern_gate));
    ( "skip-spent",
      bool !(PCSatCommon.SeqInstantiation.skip_spent_budget_searches) );
    ("simplify", bool (Atomic.get Evaluator.share_simplify));
    ("simplify-terms", bool (Atomic.get Evaluator.share_simplify_terms));
    ("clause-dt", bool (Atomic.get Clause.shared_dt_conversion));
    ("term-conversion", bool (Atomic.get Logic.ExtTerm.share_term_conversion));
    ( "term-conversion-terms",
      bool (Atomic.get Logic.ExtTerm.share_term_conversion_terms) );
    ("normalize", bool (Atomic.get Normalizer.share_normalize));
    ("unused-fvs", bool (Atomic.get PCSP.Problem.share_unused_params_fvs));
    ("triv-fn", bool (Atomic.get PCSP.Problem.triv_fn_linear));
    ("let-passes", bool (Atomic.get LogicOld.share_let_passes));
    ("unify-negated", bool !(LogicOld.unify_negated_linear));
    ("condense-linear", bool !(ClauseOld.condense_up_to_linear));
    ("cbag", bool (Atomic.get ClauseOld.condense_cbag_memo));
    ("state-cache", bool (Atomic.get ClauseOld.condense_memo_state_cache));
    ("group-prefix", bool (Atomic.get ClauseOld.condense_memo_group_prefix));
    ("pattern-memo", bool (Atomic.get ClauseOld.condense_pattern_memo));
  ]

let load path =
  match
    Preprocessing.Preprocessor.Config.load_ext_file
      (Common.Util.ExtFile.Filename path)
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "preprocessor config was not instantiated"
  | Error e -> failwith (Error.to_string_hum e)

let check label expected =
  let got = snapshot () in
  if not Stdlib.(expected = got) then (
    List.iter2_exn expected got ~f:(fun (name, a) (_, b) ->
        if not (String.equal a b) then printf "FAIL %s %s: %s -> %s\n" label name a b);
    false)
  else (
    printf "ok   %s\n" label;
    true)

let () =
  let initial = snapshot () in
  let enabled = Preprocessing.Preprocessor.make (load "config/pcsat/preprocessor/enable.json") in
  let disabled = Preprocessing.Preprocessor.make (load "config/pcsat/preprocessor/disable.json") in
  let ok1 = check "construct enabled then disabled" initial in
  let file = Filename_unix.temp_file "preprocessor_policy_scope" ".smt2" in
  Out_channel.write_all file
    ~data:"(set-logic HORN)\n(assert true)\n(check-sat)\n";
  let problem =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true file
  in
  Sys_unix.remove file;
  let (module Enabled) = enabled in
  let (module Disabled) = disabled in
  ignore (Enabled.preprocess problem : _ * PCSP.Problem.t);
  ignore (Disabled.preprocess problem : _ * PCSP.Problem.t);
  ignore (Enabled.preprocess problem : _ * PCSP.Problem.t);
  let ok2 = check "enabled/disabled/enabled calls restore fallbacks" initial in
  let raised =
    try
      ignore
        (Enabled.preprocess
           ~purpose:
             (Preprocessing.Preprocessor.Purpose.Eliminate_keeping Set.Poly.empty)
           ~post_elim:(fun _ -> failwith "policy-scope-test") problem
          : _ * PCSP.Problem.t);
      false
    with Failure message when String.equal message "policy-scope-test" -> true
  in
  let ok3 = raised && check "exception restores fallbacks" initial in
  printf "preprocessor_policy_scope: %s\n"
    (if ok1 && ok2 && ok3 then "ok" else "FAILED");
  if not (ok1 && ok2 && ok3) then exit 1
