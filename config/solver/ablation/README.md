# Ablation configurations

Each configuration here is a base configuration with one or more optimisations removed, for the
ablation studies of the papers. A name reads `<base>_no_<what is removed>`; when the base is a
paper's configuration the paper name is used (`muval_ppm_popl27_no_scc`). Run them from the
repository root like any other solver configuration, for example

```bash
./_build/default/main.exe -c ./config/solver/ablation/muval_ppm_popl27_no_scc.json -p muclp <input>
```

Nested configuration files are named relative to the repository root (`./config/...`), so a file
here reads the same nested files it would read from `config/solver/`.

Rules:

- An ablation configuration states the switch it removes and whatever its base pins; every other
  field follows CoAR's defaults, so it moves with its base when a default changes.
- An ablation configuration loads exactly as its base except in the fields it removes (or adds): when the
  base takes a field, or a nested file of the base does, the arm and its nested files take it in the same
  change. `script/check_ablation_parity.sh` compares the loaded records of every arm and its base (the base
  column below; `dbg_X` against `dbg_<base>`) and fails on any other difference; the fields each arm
  changes are declared in `script/check_ablation_parity.targets`. Run it on every change that touches `config/`
  or a `[@default]` in `lib/`: a moved code default is what separates an arm from its base when one of them states
  the field and the other follows the code.
- An arm is called unused only after every paper's evaluation has been read for it -- published, submitted and in
  preparation: result tables, run tables, artifact scripts, plan notes -- and after its history has been read
  (`git log --follow`; an arm may carry a paper's results under a former name). Say which papers were read and
  where the arm came from beside the claim.
- Ablation configurations are not A/B candidates and are never measured against the default to
  decide a default: they show what an optimisation contributes.
- `dbg_X.json` is the traced copy of `X.json` (tracing and self-checks on, nothing else changed).
- The last column ("used by") names the evaluation that runs the arm: a paper's ablation study, a smoke test that
  needs the mechanism off, or "no paper" for an arm no evaluation runs.

| configuration | base | removes | used by |
| --- | --- | --- | --- |
| `muval_ppm_popl27_no_scc` | `muval_ppm_popl27` | SCC-wise parity relations (`use_scc`) | POPL 2027, Table 1 |
| `muval_ppm_popl27_no_ad` | `muval_ppm_popl27` | priority reassignment by alternation depth (`alternation_depth`) | POPL 2027, Table 1 |
| `muval_ppm_popl27_no_scc_ad` | `muval_ppm_popl27` | both of the above | POPL 2027, Table 1 |
| `muval_no_optimizer` | `muval` | the muCLP optimizer (`disable.json`) | smoke test |
| `rcaml_no_run_search_first` | `rcaml` | the search of a failing run before the constraints are solved (`run_search_first`): an answer then comes from the constraints, which is what a check of the constraint generator needs | smoke test |
| `pcsat_no_inner_skolem` | `pcsat` | the raced inner-Skolemisation probe (`probes.inner_skolem`) | ablation of the dependency-quantified constraint solving extensions |
| `pcsat_no_tot_elim` | `pcsat` | solving away `Tot` predicates before the loop (`eliminate_tot_preds` in `coordinator/tbq_ar_no_tot_elim.json`) | ablation of the dependency-quantified constraint solving extensions |
| `pcsat_no_fn_elim` | `pcsat` | solving away one-sided `FN` predicates before the loop (`eliminate_fn_preds` in `coordinator/tbq_ar_no_fn_elim.json`; totality elimination goes with it, since it is read only under this switch) | ablation of the dependency-quantified constraint solving extensions |
| `pcsat_no_parametric_examples` | `pcsat` | parametric counterexamples, in the validator and in the graph resolver alike (`parametric_examples` in `validator/nce_no_parametric_examples.json` and `resolver/smt_no_parametric_examples.json`) | ablation of the dependency-quantified constraint solving extensions |
| `muval_qfl_native_deg1_no_stochastic_invariant` | `muval_qfl_native_deg1` | the almost-sure procedure's quantitative step (`templates.omega_regular.stochastic_invariant_step`) and the refutation by the negation (`refute_by_negation`, so `negation_schedule` is `Bound_then_negation`), with `unit_backend` `Almost_sure_only` so that a least-fixpoint system takes the same procedure: the value-1 progress measures alone, the procedure of the almost-sure query before it became the bound `F e >= 1` | the almost-sure procedure before the quantitative step (comparison) |
| `mustrat_no_strategy_free_direct_race` | `mustrat` | the copy that asks a side with no strategy unknown its whole check of a verdict-only Spacer reading the printed clauses back through Z3's HORN front end (`strategy_free_race_direct_solver` = `null`) | ablation of MuStrat's refinement heuristics |
| `pcsat_no_fn_totality_consequences` | `pcsat` | the totality consequences of `FN` predicates and the functional reading that refutes a clause by instantiating its universal maps (`fn_totality_consequences` in `preprocessor/enable_no_fn_totality_consequences.json`) | ablation of the dependency-quantified constraint solving extensions |
| `mustrat_no_grounded_heuristics` | `mustrat` | MuStrat's grounded refinement heuristics together: term selection (`refine_terms = Terms_pcsat`, `refine_counter_play = Ground`), certified wins (`untransitive_win = Inconclusive`, `copy_blind_on_timeout` off), chain-pair regions (`generalise_chain_pairs`, `chain_pair_regions_by_mbp` off), LP and multiphase candidates (`chain_pair_region_multiphase_depth = 1`, `chain_pair_lex_candidate_depth = 0`) and joint term alternatives (`joint_term_alternatives` off). Not the bare core: the disjoined well-founded pieces that re-synthesis falls back to when a key's demand is cyclic have no switch and are still proposed; under `Inconclusive` a win that uses them answers only when its rankings are proved transitive | ablation of MuStrat's refinement heuristics |
| `mustrat_no_regions` | `mustrat` | chain-pair regions (`generalise_chain_pairs`, `chain_pair_regions_by_mbp`); the multiphase candidate, read only over regions, goes with them | ablation of MuStrat's refinement heuristics |
| `mustrat_no_lp_candidates` | `mustrat` | the LP and multiphase ranking candidates (`chain_pair_region_multiphase_depth = 1`, `chain_pair_lex_candidate_depth = 0`) | ablation of MuStrat's refinement heuristics |
| `mustrat_no_joint_term_alternatives` | `mustrat` | joint term alternatives (`joint_term_alternatives`) | ablation of MuStrat's refinement heuristics |
| `mustrat_cav27_no_grounded_heuristics` | `mustrat_cav27` | the same fields as `mustrat_no_grounded_heuristics`: MuStrat's grounded refinement heuristics together (term selection, certified wins, chain-pair regions, LP and multiphase candidates, joint term alternatives); the same residue (the disjoined well-founded pieces have no switch) | CAV 2027 MuStrat paper, Table 4 (the arm of the same name without `_cav27`, rebased on the paper pin `mustrat_cav27`; the pin's fields: the `_cav27` entry of `config/solver/README.md`) |
| `mustrat_cav27_no_regions` | `mustrat_cav27` | chain-pair regions (`generalise_chain_pairs`, `chain_pair_regions_by_mbp`); the multiphase candidate goes with them | CAV 2027 MuStrat paper, Table 4 (the arm of the same name without `_cav27`, rebased on the paper pin `mustrat_cav27`; the pin's fields: the `_cav27` entry of `config/solver/README.md`) |
| `mustrat_cav27_no_lp_candidates` | `mustrat_cav27` | the LP and multiphase ranking candidates (`chain_pair_region_multiphase_depth = 1`, `chain_pair_lex_candidate_depth = 0`) | CAV 2027 MuStrat paper, Table 4 (the arm of the same name without `_cav27`, rebased on the paper pin `mustrat_cav27`; the pin's fields: the `_cav27` entry of `config/solver/README.md`) |
| `mustrat_cav27_no_joint_term_alternatives` | `mustrat_cav27` | joint term alternatives (`joint_term_alternatives`) | CAV 2027 MuStrat paper, Table 4 (the arm of the same name without `_cav27`, rebased on the paper pin `mustrat_cav27`; the pin's fields: the `_cav27` entry of `config/solver/README.md`) |
| `mustrat_cav27_no_acceleration` | `mustrat_cav27` | the acceleration of the strategy check's loops (`accelerate_check_loops`; the extended, non-constant-step and vertex-reading fields are read only under it and go with it): every check is asked as it is, and a check whose every refutation runs a loop many times is refuted only through those iterations | CAV 2027 MuStrat paper, ablation of the check-loop acceleration (default on since 2026-11-30; the pin's fields: the `_cav27` entry of `config/solver/README.md`) |
| `pqe_no_putinar` | `pqe` | the Putinar stages (`native_putinar` 0: no sum-of-squares multiplier per premise atom) | smoke test |


Some arms **add** a mechanism rather than remove one, for the same per-extension comparison (`<base>_with_<what is added>`):

| configuration | base | adds | used by |
| --- | --- | --- | --- |
| `pcsat_with_fn_one_point` | `pcsat` | the one-point reading of `FN` predicates (synthesizer `tbq_ar_cellguard_wide_fnop.json`, validator `nce_fnopen.json`), totality elimination kept on | ablation of the dependency-quantified constraint solving extensions |

## The PLDI 2027 submissions' arms

Each arm is the paper configuration with the fields of one or two groups switched off, as the papers' run scripts
grouped them: **"PDR"** or **"induction"** is IC3/PDR practice (relative induction, monotone frames, propagation,
cube generalisation); **"heuristics"** is the procedure's own heuristics, the mechanisms the paper's procedure does not
need and that CoAR adds to it. The paper's "Full" (stochastic Horn: "default") column is the base itself, and
every arm is labelled as a subtraction from it: the label says what is off; the submitted paper's label is in parentheses.

| configuration | base | what is off | fields switched off | used by |
| --- | --- | --- | --- | --- |
| `mucyc_stochastic_horn_pldi27_no_induction_no_heuristics` | `mucyc_stochastic_horn_pldi27` | the bare procedure: zero induction, the strict budget, the restriction of the frame comparison to called predicates, template lemmas and tightening are all off, and only the strongest interpolant is computed | `stochastic_horn_zero_induct`, `_budget_strict`, `_closure_uncalled`, `_template`, `_template_lower`, `_template_regions`, `_tighten`, `_tighten_calls`; `stochastic_horn_interpolant` = `Strongest_interpolant` | PLDI 2027 stochastic Horn clauses, Table 1 "−heur.−ind." (submitted as "proc."; paper source 06-evaluation.tex:85-90,97,152-158); the base's fields: the `_pldi27` (probabilistic-CHC) entry of `config/solver/README.md` |
| `mucyc_stochastic_horn_pldi27_no_heuristics` | `mucyc_stochastic_horn_pldi27` | the same with zero induction (relative induction of 0-obligations into zero lemmas) kept | as above without `stochastic_horn_zero_induct` | PLDI 2027 stochastic Horn clauses, Table 1 "−heur." (submitted as "+ind."; paper source 06-evaluation.tex:85-90,97,152-158); the base's fields: the `_pldi27` (probabilistic-CHC) entry of `config/solver/README.md` |
| `mucyc_stochastic_horn_pldi27_no_template_lemmas` | `mucyc_stochastic_horn_pldi27` | template lemmas only (the piecewise-affine bounds fitted to counterexamples to induction); `_template_lower`, `_template_regions`, `_template_sup_draws` and `_template_region_ends` act only under it | `stochastic_horn_template` | PLDI 2027 stochastic Horn clauses, Table 1 "−lem." (a part of "−heur."; paper source 06-evaluation.tex:85-90,97,152-158); the base's fields: the `_pldi27` (probabilistic-CHC) entry of `config/solver/README.md` |
| `mucyc_uchc_pldi27_no_pdr_no_heuristics` | `mucyc_uchc_pldi27` | the refinement procedure alone: PDR side off (relative induction, monotone frames, propagation, losing and winning cubes, losing real regions, losing integer-cube generalisation) and generalisation side off (constant search and its four template widenings, clause-atom faces and terms, implicant selection, one-sided pairs and pair sums, shifted directions, dropped self-instances, level-free closure) | `uchc_relative_induction`, `_monotone_frames`, `_propagation`, `_lose_cubes`, `_win_cubes`, `_lose_real_regions`, `_lose_generalise_ints`; and the fields of the next row | PLDI 2027 universal CHC, "−gen.−PDR" (submitted as "Refine"; paper source 07-evaluation.tex:69-76,171-173,186). The printed rows merge three runs, each against its own commit's base (139b383c4f; a rerun of 44 files at 2c478e8e5f; a rerun of 217 files and all of SimSat at 80840a458b): the first left `uchc_direction_pair_sums`, `_threshold_halves`, `_derived_region_facts` and `_raise_single_faces` on (its base did not set them), and all three ran without `uchc_level_free_closure` (admitted after them). This file is the arm against the base in this tree; the base's fields: the `_pldi27` (U-CHC) entry of `config/solver/README.md` |
| `mucyc_uchc_pldi27_no_heuristics` | `mucyc_uchc_pldi27` | the generalisation side only (as above); the PDR side kept | `uchc_constant_search`, `_direction_pair_sums`, `_threshold_halves`, `_derived_region_facts`, `_raise_single_faces`, `_clause_atom_faces`, `_clause_atom_terms`, `_select_implicant`, `_pair_one_side`, `_pair_sums`, `_shifted_directions`, `_drop_self_instances`, `_level_free_closure` | PLDI 2027 universal CHC, "−gen." (submitted as "+PDR"; paper source 07-evaluation.tex:69-76,171-173,186); history as in the row above; the base's fields: the `_pldi27` (U-CHC) entry of `config/solver/README.md` |

Fields admitted to `mucyc_stochastic_horn_pldi27` after its run (`stochastic_horn_template_sup_draws`,
`_template_region_ends`, `_query_lemma`, `_query_lemma_learnt`, `_box_integrate`) belong to no group and stay on in
its arms, as do `uchc_drop_empty_premises`, `uchc_win_first_choice`, `uchc_win_first_moves_only` and
`uchc_family_model_selections` in the universal CHC arms. The papers' line numbers are those of the submitted
sources (stochastic Horn affb867, universal CHC 897fbaf).

Arms the stochastic Horn final run measured but the submitted paper does not print have no file here (not used by a
paper): the single-component arms without the strict budget (R3P), with the strongest interpolant only (R3IS),
without tightening (R3NT) and with every predicate compared (R3NC), and the ladder from
`mucyc_stochastic_horn_weakest_pldi27` (WK itself is a configuration, not an arm; WxBC, WxC). The scripts' arm
`refine` (the old `mucyc_uchc.json`) is not the universal CHC paper's "Refine" ("−gen.−PDR" above).
