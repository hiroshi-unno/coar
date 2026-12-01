# Solver configurations

Each file here is a solver entry point, selected with `-c` and run from the repository root (nested
configuration files are named relative to it). How a name reads:

- **No suffix** (`muval.json`, `muval_ppm.json`, `mustrat.json`, `pcsat.json`): the engine at CoAR's
  defaults. The file states only what differs from the code's defaults and follows them as they move.
- **The default** (no `-c`): `portfolio_muval_ppm_mustrat_muval_ppm.json` (`muval_ppm` for 10 s, then `mustrat`
  for 60 s, then `muval_ppm`) for `muclp` and `pltsterm` (the classes it was measured on),
  `portfolio_muval_qfl_native_deg1_muval.json` (`muval_qfl_native_deg1` -- MuVal's QFL solver with CoAR's own
  Farkas/Handelman PQE encoder, `pqe`, PolyQEnt's certificates built in CoAR -- to its answer, then `muval`
  only when it gave none) for `qfl`, `pgcl` and `sgcl` (since 2026-11-11, the maintainer's choice that evening;
  `portfolio_muval_qfl_polyqent_deg1_muval.json`, with the external PolyQEnt as the first stage, was the default on
  2026-11-10 and is an option; `?Omega` queries included, since that file's omega-regular
  certificate is LexPMSM, the same as `muval_qfl_omega_lexpmsm_polyqent_deg1`), `pcsat.json` for `chc`/`pcsp` (and
  that class's other names), `sygus` and `ltsrel`, the configuration the top-level README's routing table names for each
  class MuVal does not take (`homcsat.json`, `mucyc.json` for `smt` and `btor2`, `trecs.json`,
  `optpcsat_nc_pcsat_improver.json`, `rcaml.json`, `muval_hfl.json` for `hfl`, `muval_qhfl.json`, `athena.json`, `printer.json` for `xmltype`), and
  `muval.json` for the others (`main.ml`'s `default_config_file`, whose comment states the mapping). Without the PCSat fallback, `-c muval_qfl_polyqent_deg1.json`. For `pqe` (a PQE system in
  PolyQEnt's input language, solved on its own) the default is `pqe.json`, the same native encoder;
  `-c polyqent_deg1.json` runs the external PolyQEnt on the same input.
- **Temporal semantics** (`muval_ultimate_ltl.json`, `muval_tl_*.json`): `muval.json` with `temporal_semantics` set,
  the reading of a temporal property for `-p cltl`, `-p cctl`, `-p ltsbuchi`/`ltsexbuchi` and `-p ltsmucal`.
  `muval_ultimate_ltl.json` is Ultimate Automizer's LTL reading (globals only,
  atoms after each step, from `main`'s entry, `abort` cuts the path); each `muval_tl_<value>.json` sets one other
  value, named by its content (`terminating_no_run`: T2's CTL\* reading and `ltsbuchi`'s before 2026-11-15;
  `final_state_false`: FuncTion's; `blocked_stutter`: the SV-COMP rules' `__VERIFIER_assume` (the C modes'
  alternative; `blocked_no_run` is `ltsmucal`'s); `muval_t2_ctl.json`: T2's checks at START's targets; `some_initial_state`:
  the four `pldi2013ctl` labels of F5; `main_entry`, `abort_no_run`; `rejected_input_error_no_run`: RERS 2012's reading
  of a rejected input, for `-p cltl`). The defaults are CoAR's reading (T2's CTL
  reading, LTL-VerP's).
- **One feature added** (`muval_with_exclguards.json`, `muval_with_one_relation_per_block.json`): `muval.json` with
  one solving feature turned on that the defaults leave off, for comparison against the default -- the exact factoring
  of a disjunction whose guards are pairwise exclusive or equal, before the clausal form (`guarded_disjunctions` =
  `Factor_exclusive_guards`), and one ranking relation per maximal block of consecutive least fixpoints rather than one
  per predicate (`one_relation_per_block` in `Wf_reduction`). Neither is a paper configuration or an ablation
  (`ablation/` holds a base minus an optimisation).
- **Frontend choices** (`frontend`, a member of the MuVal, MuCyc, MuStrat, Mu2CHC, PCSat, SPACER and Printer
  configurations): how the input is read before it is solved -- `t2_block_reading`, `c_wide_nondets`,
  `omega_translation`, `omega_equations`, `rel_choice`, `rel_variables`, `btor2_unwitnessed` and `llvmfront` (the LLVM IR
  frontend's file of `config/llvmfront/`); README.md's "Frontend choices in the configuration" has their values and
  defaults. They were command-line flags; each flag is refused with its member. A file that states one is the base
  configuration with that member, named by it: `muval_t2_simultaneous.json` (LTL-VerP's simultaneous block reading),
  `spacer_btor2_withheld.json` and `mucyc_btor2_withheld.json` (`script/hwmcc/bin/`'s), and
  `<base>_llvmfront_<file>.json` (`muval_yesno`, `muval_yesno_direct`, `printer`, `pcsat`, `pcsat_wopp` with the
  `config/llvmfront/<file>.json` the SV-COMP and termCOMP wrappers pass). `script/solver_config_with.sh`
  writes such a copy for a measurement rather than adding a file here. In a portfolio each stage states its own.
- **`_popl27`** (`muval_ppm_popl27.json`, `muval_popl27.json`, `mustrat_popl27.json`): pinned for the
  POPL 2027 paper's runs. `mustrat_popl27.json` (and its `dbg_` twin) is a symbolic link to `mustrat_cav27.json` (since
  2026-11-30: one MuStrat paper configuration for both papers; the `_cav27` entry below says what it holds; the POPL 2027 camera-ready MuStrat row was taken at `e933a69ec4`, before the check-loop acceleration and the vertex reading became default-on, and `ablation/mustrat_cav27_no_acceleration.json` reproduces that configuration). Such a file is not frozen: it follows the defaults except where a field would bring in a solving
  method the paper does not describe (a probe, a portfolio with Houdini; maintainer, 2026-11-25 04:30 JST). The file writes the paper's method explicitly (for `muval_ppm_popl27`,
  SCC-wise parity relations and alternation-depth priorities, with a self-calling loop head
  that shares its loop-hierarchy node one level below it, `loop_levels_self_loops`, the code default since 2026-11-24) and pins off any step that could decide
  an answer without that method, such as the ground-query solve before the reduction and the bounded lasso search
  before the race (`"lasso_race": ["No_lasso_race"]`, the code default being `Lasso_path_first` since 2026-11-24). Internal search
  defaults (how templates grow, the PCSat chain) still follow the code. The `muval_popl27*` files state
  `Wf_reduction { record_on_head = false }`: the reduction is the paper's method, and the code default
  (`true` since 2026-11-22) keeps the ranking copies on a component's head, which is not the encoding the paper
  describes.
  The two MuVal files (their `dbg_` twins and the `muval_ppm_popl27_no_*` ablation arms too) take their PCSat solver
  from `pcsat_muval_popl27.json`, a copy of `pcsat_muval.json` that differs only in `"complement_to_horn": false`: renaming unknowns to their complements so that a problem with a
  disjunctive head becomes a Horn one (the code default since 2026-11-25) opens another way of solving, through the
  recursive-function reconstruction of the Horn form, which the paper does not describe.  A field later added to
  `pcsat_muval.json` is added to its `_popl27` copy too.
  `pcsat_mustrat.json` takes PCSat's coordinator `tbq_ar_fixpoint_pin_substitution_fnop.json` (since 2026-11-28): the
  validator leaves a violated clause's functional-witness results open (`nce_fixpoint_fnopen.json`) and the template
  synthesizer reads such an example by the one-point rule, also beside closed atoms
  (`tbq_ar_fixpoint_pin_substitution_fnop.json`); the MuStrat paper configuration takes it too, PCSat being a black-box
  backend of MuStrat's (2026-11-30).
- **`_cav27`** (`mustrat_cav27.json`, `mustrat_cav27_relative_completeness.json`, their `dbg_` twins, and the
  `ablation/mustrat_cav27_no_*` arms): the one MuStrat paper configuration, for the CAV 2027 MuStrat paper and the
  POPL 2027 paper alike (since 2026-11-30; `mustrat_popl27.json` is a link to it), under the same rule as `_popl27`:
  nothing markedly different from the paper's method, such as a portfolio or a step that answers without the method,
  is included (maintainer, 2026-11-30 01:32 JST). `mustrat_cav27.json` is `mustrat.json` with two changes: the
  ground-query solve before the strategy loop off (`"ground_query_solve": ["No_ground_solve"]`; an explicit-state
  parity-game solve of the ground part answers the whole input alone), the verdict-only Spacer raced on a
  strategy-free side's check off (`"strategy_free_race_direct_solver": null`; a portfolio whose win carries no
  certificate). The repair of the checked side's own ranking (`own_ranking_repair`; a channel the papers' procedure
  does not have, under which the progress argument's Gate step fails) is off by the code's default since 2026-11-30,
  so the pin no longer states it. Its PCSat solver is the tool's
  own `pcsat_mustrat.json`: PCSat is taken as a black-box backend, so its probes, the complement-to-Horn renaming and
  the functional-witness chain are as the tool has them. Everything else follows `mustrat.json` and the code; in
  particular the acceleration of the strategy check's loops (`accelerate_check_loops` and the extended, non-constant-step
  and vertex-reading fields under it), a contribution of the CAV 2027 paper, is on by the code's default since
  2026-11-30, and `ablation/mustrat_cav27_no_acceleration.json` is the pin with it off.
  `mustrat_cav27_relative_completeness.json` is the pin with `"relative_completeness": ["Unbounded"]` (it adds a
  mechanism, so it is named by content and not kept in `ablation/`). The strategy-free direct race ablation has no
  `_cav27` arm: with the race off in the pin, that arm would be the pin itself. A field later added to `mustrat.json`
  is added to the `_cav27` files too.
- **`mustrat_guard_mkdeterm*`** (`mustrat_guard_mkdeterm.json`, `mustrat_guard_mkdeterm_spacer.json`,
  `mustrat_guard_mkdeterm_regions.json`; renamed 2026-11-28 from `mustrat_cav24`, `mustrat_cav24_spacer`,
  `mustrat_cav24reg`): not paper pins but MuStrat with the determinization of Murphy and Kincaid (CAV 2024, Section 6)
  as the guard step (`"refine_guards": ["Mk_determinize"]`, formerly `Cav24_sound`, which is still read), with the losing
  relations solved by forward propagation, by Spacer (`_spacer`) or with symbolic label regions (`_regions`), and the plain
  query-erasing optimizer. They follow the defaults and take their PCSat solver from `pcsat_mustrat_guard_mkdeterm.json`
  (their `dbg_` twins from `dbg_pcsat_mustrat_guard_mkdeterm.json`; formerly `pcsat_mustrat_cav24`), a copy of
  `pcsat_mustrat.json` whose coordinator is `tbq_ar_fixpoint_pin_substitution.json`, without the functional-witness
  one-point reading above. A field later added to `pcsat_mustrat.json` is added to this copy too.
- **`_pldi27`** (`mucyc_stochastic_horn_pldi27.json`, `mucyc_stochastic_horn_weakest_pldi27.json`): pinned for the
  PLDI 2027 probabilistic-CHC paper's runs, the same rule as `_popl27`: the lower (Kleene) iteration raced beside the
  refinement search is off, since it refutes by the bounded evaluation the paper uses as its baseline; the interpolant
  portfolio and the one-step initialisation of unfolded nodes (`stochastic_horn_tighten`, within the paper's trace
  condition) follow the code and are stated in the paper's implementation section. Since 2026-11-13 both set
  `stochastic_horn_template_regions` (the lemma proposal reads draws over regions; decided 2026-11-13) and `stochastic_horn_cancel`
  (density cancellation before integration; a judgement call on the paper's integration rule, same entry date).
  The same paper's template baseline, MuVal^{QFL} with the PLDI 2026 Farkas encoding, runs
  `muval_qfl_native_deg1_pldi27.json`: `muval_qfl_native_deg1.json` (the default `qfl` portfolio's first stage) with
  the solving methods the PLDI 2026 paper does not describe turned off -- the lifting of an argument-conditioned
  if-then-else out of an arithmetic operand before templating (`lift_arith_ites` of the three templates) and the
  restriction of the lower-bound obligations to a reachable-state invariant (`lb_on_invariant`); it follows the
  code otherwise (since 2026-11-26).

- **`_pldi27`** (U-CHC: `mucyc_uchc_pldi27.json`): pinned for the PLDI 2027 U-CHC paper's column: `mucyc_uchc.json`
  with what the paper cannot explain turned off -- the ground-query solve (a separate parity-game solve before the
  procedure) -- and what it can explain as IC3/PDR practice kept on: relative induction, monotone frames, propagation,
  the lose/win cubes and regions (cube generalisation), and since 2026-11-12 night `uchc_constant_search` (inductive
  regions with constants of their own; decided 2026-11-12), and since 2026-11-13
  `uchc_flat_disjunction_naming` (a disjunction under a universal named by one predicate rather than a chain; the same
  least solution, fewer levels per move; decided 2026-11-13), which `mucyc_uchc.json` does not set yet;
  and since 2026-11-13 four fields off in the code (decided 2026-11-13): the term selection over an
  implicant of formulas above 2048 atoms, and the cube pairing's one-sided differences and sums; and
  `uchc_lose_generalise_ints` (the inductive generalisation of a losing state's integer cube; decided
  2026-11-13); and `uchc_drop_self_instances` (a clause instance whose premise is its own head
  state is dropped; every level is unchanged; decided 2026-11-13), which `mucyc_uchc.json` does not set;
  and since 2026-11-13 the four widenings of the constant search's template (`uchc_direction_pair_sums`,
  `uchc_threshold_halves`, `uchc_derived_region_facts`, `uchc_raise_single_faces`: more directions, thresholds and
  derived regions tried, each result still admitted only by the search's exact test; decided 2026-11-13);
  and `uchc_drop_empty_premises` (a clause with an unguarded premise over a predicate no clause can make non-empty is
  replaced by `false`; every level is unchanged; decided 2026-11-13); and
  `uchc_level_free_closure` (closure by the level-free frames; decided 2026-11-13).
  Since 2026-11-16 both this arm and `mucyc_uchc.json` set `uchc_win_first_choice` and `uchc_win_first_moves_only`:
  at a predicate naming the existential player's move, Refine tries a move already known to win first. This changes
  only the order of choices the procedure already allows (decided 2026-11-16).
  Since 2026-11-17 this arm alone sets `uchc_family_model_selections` to 4: a lose region's family also takes up to
  four premise instances selected from models of the region, which changes which lemmas are tried and never what one
  states (flipped 2026-11-17).
  The maintainer's rule, 2026-11-12: methods
  foreign to the paper off, explainable refinements on. `mucyc_uchc.json` is the column of CoAR's default.
  portfolio, its CPU time slices (`stochastic_horn_portfolio_cpu_slice`, 0.25 s by default since 2026-11-12) and the
  one-step initialisation of unfolded nodes (`stochastic_horn_tighten`, within the paper's trace condition) follow the
  code and are stated in the paper's implementation section.
  condition) follow the code and are stated in the paper's implementation section. The callee-structure tightening
  and the water-level budget (`stochastic_horn_tighten_callee_structure`, `stochastic_horn_budget`) are off in the
  code and set only in `mucyc_stochastic_horn.json` (the default portfolio; decided 2026-11-12), so the
  `_pldi27` files and the single-leaf configurations run without them. The density cancellation, the bracketed
  constant roots and the lower iteration's Park-induction candidates (`stochastic_horn_cancel`,
  `stochastic_horn_bracket`, `stochastic_horn_lower_candidates`) are off in the code and set in
  `mucyc_stochastic_horn.json` and `mucyc_stochastic_horn_weakest.json` only (decided 2026-11-12).
  Since 2026-11-15 `mucyc_stochastic_horn_weakest.json` also sets the twelve stochastic Horn fields the `_pldi27` arms
  admitted (strict budgets, zero induction, closure of uncalled nodes, composed calls, the template regions, query cut,
  supremum draws and region ends, the late strict budget, the query lemma and its learnt form, box integration);
  `mucyc_stochastic_horn.json` does not (decided 2026-11-15).
- **`_bv`** (`muval_bv.json`, `muval_ppm_bv.json`, `muval_yesno_bv.json`,
  `mu2chc_bv.json`, `printer_bv.json`): the base with `"t2_integers": ["Bit_vector"]`, the bit-vector reading of a T2
  file (`-p ltsterm`, `ltsnterm`, `ltssafe`, `ltsnsafe`, `ltsbuchi`, `ltsexbuchi`, `ltsterminter`); every other field
  is the base's. The reading is this field, which MuVal, MuStrat, MuCyc, Mu2CHC and the printer carry (default
  `Mathematical`), and no longer a `-p` name: `ltstermbv` and the other `bv` names are removed. The width and signedness of a value whose width the
  file does not state are the reading's (`["Bit_vector", {"default_width": 32, "default_signed": true}]`, which
  `{}` means). The direct LLVM IR frontend reads
  the same choice from its own configuration (the file `frontend.llvmfront` names, field `integers`): `config/llvmfront/bv.json` and
  the `_bv`/`bv_` files beside it.
- **`ablation/<base>_no_<feature>`**: an ablation arm, the base with an optimisation removed. Ablation
  arms follow the defaults and are never A/B'd; `ablation/README.md` lists each with its base.
- **`athena[_llvm2lts][_mod|_bv|_auto].json`**: Athena's route from a C program to MuVal in one command (`-p cterm`,
  `-p csafe` and the other C problems of the README's "Athena inside CoAR"). `athena.json` is the code's defaults
  (route `Direct`, integers `Wrapping` with signed overflow `Undefined`, C's own reading; MuVal `muval_yesno.json`); `_mod` and `_bv` read integers modulo 2^N and
  as bit-vectors with signed overflow wrapping (`signed_overflow` `Wraps`), the Modulo Arithmetic and Bit-Vector modes
  of the Athena paper (FSE 2026) on Shi et al.'s FSE 2022 benchmark programs; `_auto` lets the rewriting choose per
  program; `_llvm2lts` takes the llvm2lts route (a T2 transition system) instead of the direct LLVM IR translation,
  the default until 2026-11-22. `athena_termcomp.json` is termCOMP's reading of C (termcomp-reference `c.tex`:
  unbounded integers, nondeterministic values in their type's range, declared-only functions without effect,
  `__VERIFIER_assume(0)` as `exit(0)`), `athena_termcomp_unconstrained.json` the same with unbounded nondeterministic
  values (the reading of some compared tools), `athena_svcomp.json` SV-COMP's (machine integers, declared-only
  functions declined, `__VERIFIER_assume(0)` looping); the README's "Which semantics" table maps each source to its
  configuration. `athena_termcomp_llvmfront.json` differs from `athena_termcomp.json` in that the reading is set in the LLVM frontend's file
  (`llvmfront/termcomp.json`) and the solver is an older MuVal configuration (`muval_yesno_direct.json`); it exists for re-running the earlier C-termination measurements, and
  `athena_direct_three_valued[_progress].json` the three-valued reading of undefined behaviour. The SV-COMP and
  termCOMP wrappers write their own Athena configuration per task.
- **`svcomp/muval_athena_<property>[_witness]`**: the MuVal configuration the SV-COMP wrapper
  (`script/svcomp/helpers/solver_llvm2lts.sh`) runs for one property (`unreach_call`, `termination`, `no_overflow`,
  `valid_memsafety`, `valid_memcleanup`, `no_data_race`), `_witness` when a witness is asked for, so that a setting
  tuned for one property reaches no other. Each started as a copy of `muval_yesno.json` (`_witness`:
  `muval_yesno_witness.json`); every `_witness` file adds `certificate_budget_s` 60 and `certificate_cpu_deadline_s` 780
  (the certificate is cut to what is left of 780 s of processor time, below the competition's 900 s). Unreach-call's and
  no-overflow's files set `definitional_binders_subst` (the wrapper names conditional values for them), termination's
  set `havoc_summaries`, and termination's `_witness` also `certificate_repair_rounds` 1 and
  `certificate_ranking_repair`. Termination's two files solve with the
  `_mod2_readback` PCSat chain (`pcsat_muval_mod2_readback.json`, `pcsat_fixpoint_witness_mod2_readback.json`: the
  array template's parity qualifiers and the qualifier generator's `families.store_readbacks`; its coordinator's
  validator `nce_fixpoint_stored_values.json` and resolver `smt_fixpoint_stored_values.json` re-ask a model that
  stores 0 from a free variable with that variable nonzero)
  and cap the optimizer's pass-through inlining at 100 (`config/muclp/optimizer/enable_passthrough_cap_100.json`).
  Unreach-call's two files solve with the `_steps` chain (`svcomp/pcsat_muval_fp_steps.json`,
  `svcomp/pcsat_fixpoint_witness_fp_steps.json`: `families.offset_modulus` 8, `stride_related`,
  `arg_transpositions` `Paired_transpositions`, `store_readbacks`, `stride_zero_residue`, and the three families of the
  `_sums` chain below).
  The `_steps` and `_sums` coordinators validate with `config/pcsat/validator/nce_fixpoint_t10.json` (each validation
  question 10 s), and the three SV-COMP synthesizers (`tbq_ar_fixpoint_steps`, `_sums`, `_mod2_readback`) set
  `restart_threshold` null.
  No-overflow's two files solve with the `_sums` chain (`svcomp/pcsat_muval_fp_sums.json`,
  `svcomp/pcsat_fixpoint_witness_fp_sums.json`: `families.conserved_sums`, `conserved_differences` and `counter_sums`;
  its preprocessor is `enable_fixpoint_cnfdeftrig.json`).
  The files of unreach-call, no-overflow, valid-memsafety and valid-memcleanup also set MuVal's `path_search` (a bounded search for a violation path,
  10 s, before solving).
  Every file's PCSat chains (both sides) set `z3.fp_fresh_context`: the other files name
  `svcomp/pcsat_muval_fp.json` and `svcomp/pcsat_fixpoint_witness_fp.json`, copies of the shared `pcsat_muval.json`
  and `pcsat_fixpoint_witness.json` with that field, and the `_steps`, `_sums` and `_mod2` chains carry it themselves.
- **Any other feature suffix**: a pinned feature set, or a component chain (`_tb_ar`, `_fixpoint`,
  ...), or an experiment arm of a past measurement. A name does not spell a default: `tbq_ar` is
  PCSat's default chain, so `pcsat_<feature>` is the default with that feature (`pcsat_nocell_mod2`),
  and `pcsat_tbq_*` without `_ar` is the non-default scalar-template chain. `_yesno` is MuVal's
  yes/no output with no iteration count (`muval_yesno`). MuVal's and MuStrat's inner PCSat defaults are
  `pcsat_muval` and `pcsat_mustrat`.
- **`_tla`** (`muval_tla.json`, its inner `pcsat_muval_tla.json`, and their `dbg_` twins): MuVal for the muCLP problems
  the TLA+ frontend builds, with the array, law and uninterpreted-symbol features built for Thrust turned on: the inner
  PCSat chain is `pcsat_thrust.json`'s (preprocessor `enable_thrust_beside_domains`, which is `enable_thrust` with
  `refute_by_unfolding.beside_domains` on, so the unfolding refutation runs inside MuVal's domains and asks its
  questions in process; coordinator `tbq_ar_step_preimages_single_index_wf_split`, which is `tbq_ar_step_preimages` with
  the synthesizer `tbq_ar_cellguard_wide_step_preimages_wf_split` (its qualifier `tb_cell_step_preimages_wf_split` turns
  on `families.wf_split_universals`, bounded universals split at a position as piece guards of a well-founded unknown) and the
  validator `nce_thrust_single_index` (`nce_thrust` with Houdini's `candidates.single_index_clauses` at 1024, the
  clauses over the cells at one index and the scalars) and the resolver `smt_precheck_skip` (the graph resolver with
  `refutation_precheck` `Skip_hopeless_calls`: a refute or prove step none of whose resolvents can contradict the
  decided examples is skipped unbuilt, the same answer), its probes,
  recursive-function and z3 options) with MuVal's witness recording off, as `pcsat_muval.json` has it; MuVal's `task` is
  `Parallel` (primal and dual in parallel, no exchange of partial solutions), so `dual_witness_refutation`, which only
  the exchanging `ParallelExc` reads, is inert there; `qelim.keep_pure_exists` is on, so an existential that applies
  no predicate (a universal in the premise of an initial condition) stays a quantified part of its clause instead of
  becoming a Skolem witness unknown, which would keep PCSat's Houdini pre-pass from running;
  `universal_clause_candidates` is 4096, so each greatest fixpoint's primal is offered generated universal clauses
  (at most three literals over at most two indices of a set parameter) after its declared candidates, which the Houdini
  pre-pass reads (the code default is 0); every other field is `muval.json`'s. Not the default of any `-p`;
  `muval.json` is unchanged.
- **`mucyc_qsat_<return>_<model>`**: MuCyc's QSMT search with the backtracking named by the level a
  lemma returns to (`backtrack_strategy`: `chronological`, `deepest_own`, `deepest_own_projected`,
  `deepest_own_projected_repeatedly`, `deepest_any`) and the model the search resumes with there
  (`frames.model_after_lemma`: `reset`, the empty model; `entry_model`, the model that level was entered
  with; `keep_outer_levels`, the latest model restricted to the levels outside the one returned to).
  Every pair of the five returns and three models has a file except the default pair. Each states both fields even where one is the default, so that a change of MuCyc's default cannot
  reach it; the CAV 2026 artifact compares two of them (`mucyc_qsat_deepest_own_projected_repeatedly_reset`
  against `mucyc_qsat_deepest_own_reset`). MuCyc's default pair, `Deepest_any_variable` + `Entry_model`, is
  `mucyc.json` itself and has no arm of its own.
- **Pinned competition configurations** (the Athena configurations the competition wrappers under
  `script/svcomp/` and `script/termcomp/` write, and the `config/llvmfront/*.json` files they name)
  state every field of the integer reading, defaults included, so that a change of CoAR's defaults
  reaches no competition run; like the `_popl27` files they are an exception to "a file states only
  what differs" (decided 2026-11-03).
- **`portfolio_<engine>_<engine>...`**: a sequential portfolio (`["Portfolio", {"stages": [...]}]`): the
  named entry configurations run one after another, each in a forked copy with its own `time_limit_s`
  (none: to the end of the run), and the first definite answer (`valid`, `invalid`, `sat`, `unsat`,
  `YES`, `NO`) is printed. `portfolio_muval_ppm_mustrat_muval_ppm` (the default
  since 2026-11-06) runs `muval_ppm` for 10 s, then `mustrat` for 60 s, then `muval_ppm`;
  `portfolio_mustrat_muval_ppm` (the default from 2026-11-05 to 2026-11-06, kept for the record) runs `mustrat`
  for 60 s, then `muval_ppm`. `portfolio_muval_qfl_native_deg1_muval` (the `qfl`/`pgcl`/`sgcl` default since
  2026-11-11) runs MuVal's QFL solver with CoAR's native PQE encoder with no limit of its own, then `muval` (PCSat)
  when that printed no definite answer; `portfolio_muval_qfl_polyqent_deg1_muval` does the same with the external
  PolyQEnt as the first stage's back end (an option). None is a paper row.
- **`dbg_` prefix**: the traced copy of the file without the prefix (tracing and the self-checks on,
  nothing else changed).

## Files that start an external program

A configuration is **in-process** when a run of it starts no other executable: everything it does is CoAR's
OCaml code and the Z3 and Apron libraries linked into `main.exe`. Every entry file here is in-process except
those below, which need the program named beside them (README.md's "External tools (optional)" says where each
is looked for); the image of the root `Dockerfile` contains none of these programs. A `dbg_` file needs what the
file without the prefix needs.

- **Hoice** (`hoice`): `hoice.json`, `rcaml_hoice.json`, and the Mu2CHC files `mu2chc.json`, `mu2chc_bv.json`
  and `portfolio_mu2chc_muval.json` (its first stage): Mu2CHC hands every Horn clause set it builds to Hoice.
- **HorSat2** (`horsat2`): `horsat2.json`, `horsat2_ce.json`, `effcaml.json`, and `homcsat.json` (HOMCSat's
  `solver` field, `horsat2.json` by default), `horsat2_lazy.json` (HorSat2's `-lazy`) and `homcsat_lazy.json`
  (HOMCSat's defaults on it; an experiment arm, not a default). The `printer*.json` files name `horsat2.json` in `homc_sat` but only
  translate to a HOMC problem; they start nothing.
- **TRecS** (`trecs`): `trecs.json`, `effcaml_trecs.json`.
- **PolyQEnt** (`polyqent`, with `polyqent_z3`): every file that selects the PolyQEnt back end with its default
  `backend`, `External`: `polyqent.json`, `polyqent_deg1.json` to `_deg3`, `polyqent_opt_deg1.json` to `_deg3`,
  `polyqent_templ.json` and `rcaml_polyqent_templ.json` (the `polyqent` field of `PolyQEntTempl`),
  `rcaml_polyqent.json`, every `muval_qfl_*polyqent*.json` (43 files), and
  `portfolio_muval_qfl_polyqent_deg1_muval.json` (its first stage). `muval_qfl_polyqent_optimathsat_deg0.json` and
  `_deg1` also need **OptiMathSAT** (`optimathsat`; `qfl.dist_bound.use_optimathsat`). The
  `polyqent-config-*.json` files are PolyQEnt's own option files and `mip_*_default.json` the MIP solvers'; neither
  is an entry configuration.
- **clang 19** (Athena's `clang` field, `clang-19` on `PATH` by default): every `athena*.json` (15 files), which
  also need a `main.exe` built with LLVM 19's OCaml bindings and Frama-C (README.md's "Athena inside CoAR").

**Optional calls.** The files below ask a program only on a path that declines without it: the question is
then left as the in-process solvers left it, so an answer can be lost but never changed.
`mucyc_stochastic_horn.json` and `mucyc_stochastic_horn_pldi27.json` (MathSAT, `mathsat`: the default
`stochastic_horn_interpolant`, `Portfolio_with_mathsat_interpolant`, runs a third search on MathSAT's
interpolants); `mucyc_stochastic_horn_mathsat.json` (MathSAT), `mucyc_stochastic_horn_cvc5.json` (cvc5),
`mucyc_stochastic_horn_yices.json` (`yices-smt2`); `mucyc_or_mbp1_bv_bwz.json` (`bitwuzla`, the `Bitwuzla_bv`
member of `interpolant_leaves`); `pqe_race_mathsat.json` (MathSAT, `native_smt` `Race_mathsat`);
`pqe_native_then_external_deg1.json` (PolyQEnt when the native encoder gives no answer, `backend`
`Native_then_external`); `pcsat_thrust.json`, `pcsat_muval_tla.json` and `muval_tla.json` (cvc5, Houdini's `cvc5_arrays_exp_ms`); and `pcsat_tbq_cell_check.json`
and every `dbg_` file whose PCSat sets `check_solution` (cvc5 and the `z3` executable, asked again about a
constraint the re-check left undecided). Two such calls are on at the code's defaults in **every** configuration
that runs PCSat, which is most of them: cvc5 for a sequence question Z3 left undecided (`external.cvc5_retry` of
the zero-unknown configuration) and for a clause with a floating-point symbol (the validator's `fp_cvc5_race`),
and the `z3` executable for the real relaxation of a floating-point clause (`fp_relaxation_ms`).

Some inputs call a program whatever the file: `ltl3ba` for `-p cltl` and for `-p ltsmucal`'s `(ltl ...)`
(`muval_ltl_universal.json`, `automaton.route` `Universal_deterministic`, asks Spot's `ltl2tgba` first), and
Spot's `ltl2tgba`/`autfilt` for the `?Omega` queries of `-p pgcl` and `-p ltsmucal`'s HOA automata.
