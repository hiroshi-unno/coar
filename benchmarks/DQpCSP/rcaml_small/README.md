# RCaml-generated small DQpCSP instances (the explicit-instantiation form; a tracked cache)

**What they are.** For a program whose universal-interface instance is in `benchmarks/DQpfwCSP/rcaml_generated/`,
the same question with each use's instantiation made explicit, in the shape of the hand-written instances of
`benchmarks/DQpCSP/arm/`: every interface `(forall a. X(a) => K(c, a)) /\ P'(X, y) => Q(c, y)` becomes
`P'(lambda a. s(K)(c, a), y) => Q(c, y)` for an assignment `s` of formulas to the clients' predicates; a client
predicate used only by assertions is resolved into them; every other client predicate is replaced by `s` of it; and
only the clauses that mention a dependent unknown are kept, each dependent unknown taking its universals as explicit
array arguments (`declare-dep-exists-fun P () ((Array ..) ..) Bool`). The clauses dropped were checked valid by Z3
under `s` when the instance was made. The result is DQpCSP (no witness obligation). An instance is named
`<whole instance's name>_small_<label>.smt2`.

**Which `s`** (the manifest's last column says, `sigma=`): the least model of the clients' predicates (`sigma=lfp`, the
exact behaviour of what each client passes) when it is computed; otherwise a model of the specialised Horn system
(each predicate of a definition checked once copied at the instances it is used with), found by Z3's Horn engine
(`sigma=spec`). Under the conditions the transformation checks (every kept clause has at most one unknown in its head,
a dependent one, and every universal in a body: `he=ok`), a solution of the small instance gives one of the whole
instance, for every `s`; with the least model the converse holds too, so the small instance then carries the
program's verdict as the whole instance does.

**Labels** (the manifest, `manifest.tsv` here, gives each one's evidence): `unsat` when the whole instance is labelled
`unsat` (by a violating run of the program replayed in native OCaml, a functor's witness bundle or a re-verified
refutation of the specialised system) and `he=ok` (any `s`); `sat` when the whole instance is
labelled `sat` and `s` is the least model, or when PCSat's solution of the small instance is re-verified clause by
clause, or when `s` comes from a model of the specialised system that Z3 re-verifies clause by clause (which shows the
whole instance and the small one satisfiable); otherwise `unlabelled`. A solver's own `unsat` is recorded and is not
a label; `spec=unsat` (the specialised system has no model) is recorded too: it means the whole instance is
unsatisfiable, the incompleteness of the encoding on that program when the program is safe.

**A cache, not a hand-kept set.** The instances are tracked only because their labels cost a PCSat run each and PCSat's
answers move between runs. The whole instances transformed are listed by stem in `script/fetch/rcaml-dq.small` (with
`sigma=spec` where the least model is not computed in reasonable time).
**Is it current?** `script/check_rcaml_dq_derived.sh --small-only` re-derives every listed small form from today's
cached whole instance (Python and Z3 alone, no `main.exe`) and reports each one that changed, disappeared or is new,
and each label carried from a whole instance whose label has since changed (`STALE-LABEL`); it ends with a `DONE` line.
**How to regenerate.** `script/gen_rcaml_dq_derived.sh small [LIST]` runs
`script/gen_rcaml_dq_corpus.py --solve-secs 90 --small-sigma <sigma> --small-of benchmarks/DQpfwCSP/rcaml_generated/manifest.tsv`
on the cached whole instances of the stems LIST names (default: all of `script/fetch/rcaml-dq.small`) and replaces
their files and manifest rows here. Regenerate `rcaml_generated` first (`script/gen_rcaml_dq.sh`): a small form is
derived from the whole instance's file and label.

**Against the hand-written files.** `arm_counterparts.tsv` here gives, for each of the 34 hand-written instances of
`benchmarks/DQpCSP/arm/` and `benchmarks/DQpfwCSP/arm/`, its generated counterpart (or none, with the reason), the
counterpart's label and its evidence.
