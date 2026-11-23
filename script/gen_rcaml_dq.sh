#!/bin/bash
# Regenerate the tracked cache of dependency-quantified instances RCaml's universal-interface encoding prints for the
# OCaml programs of this tree: benchmarks/DQpCSP/rcaml_generated and benchmarks/DQpfwCSP/rcaml_generated, each
# instance named <program path, non-alphanumerics as _>_<label>.smt2 with the label sat, unsat or unlabelled, and the
# generator's manifest (benchmarks/DQpfwCSP/rcaml_generated/manifest.tsv: per instance its program, class, label and
# the evidence for the label).  script/fetch_benchmarks.sh rcaml-dq runs this on an absent cache.
#
#   script/gen_rcaml_dq.sh [DIR]                     the whole cache, into directories with no instance and no
#                                                    manifest (a README there is kept; DIR is the DQpfwCSP
#                                                    one, default benchmarks/DQpfwCSP/rcaml_generated; the DQpCSP
#                                                    instances go beside it, DIR/../../DQpCSP/rcaml_generated)
#   PROGRAMS=FILE script/gen_rcaml_dq.sh             only the programs FILE lists: their instances and manifest rows
#                                                    in the cache are replaced, nothing else is touched
#
# The cache is tracked because the labels are expensive: script/gen_rcaml_dq_corpus.py labels an instance only from
# evidence about it (a natively replayed violating run, a re-verified PCSat solution, or the program-verdict rule),
# which costs an RCaml run (RUN_SECS, default 60) and a PCSat run (SOLVE_SECS, default 90) per program, and PCSat's
# answers move between runs, so a regeneration need not give every label again.  The whole cache is about 1,150
# programs and an hour or more on four lanes; script/check_rcaml_dq_cache.sh finds, from the cheap dump alone, the
# programs whose instances changed, disappeared or are new, and those are the ones to give here as PROGRAMS.
# The programs of script/fetch/rcaml-dq.exclude are never given to the generator; a program listed in
# script/fetch/rcaml-dq.fu, or with full-universal instances in the manifest, is generated under that encoding too
# (gen_rcaml_dq_corpus.py --encoding fu, instance stems ending in _fu), and one listed in
# script/fetch/rcaml-dq.flowdeps, or with such instances in the manifest, under a functor's restricted dependency sets
# (--encoding flowdeps, stems ending in _flowdeps), and one listed in script/fetch/rcaml-dq.oppoly, or with such
# instances in the manifest, under per-operation predicate polymorphism (--encoding oppoly, stems ending in _oppoly),
# and one listed in script/fetch/rcaml-dq.oppolyrv, or with such instances in the manifest, under oppoly with the
# resumed value's type in the universal's scope (--encoding oppolyrv, stems ending in _oppolyrv).  SPEC_SECS, when
# set, is the generator's --spec-secs; DQSMALL_SPEC_CLI in the environment reaches the SPEC rule (the generator's
# docstring); the cached `_oppolyrv` sat labels were obtained with DQSMALL_SPEC_CLI=<z3 5.1.0> and SPEC_SECS=1800.
#
# JOBS (default 1) runs that many generator processes over a round-robin split of the programs.  COAR_RUNNER and
# COAR_RUNNER_SOLVE are passed to the generator (its docstring says how to run every call under a wrapper).  Needs main.exe
# built (BIN, default ./_build/default/main.exe) and python3; run from the repository root.  Exit 1 on a usage error
# or a failed generator (a label CONFLICT among them: the generator's exit status 1), else 0.
set -u
export LC_ALL=C
DIR=${1:-benchmarks/DQpfwCSP/rcaml_generated}
BIN=${BIN:-./_build/default/main.exe}
RUN_SECS=${RUN_SECS:-60}
SOLVE_SECS=${SOLVE_SECS:-90}
JOBS=${JOBS:-1}
die() { echo "gen_rcaml_dq: $*" >&2; exit 1; }
[ -x "$BIN" ] || die "no $BIN (build main.exe first)"
# the unsat labels replay a violating run in the `ocaml` toplevel (script/rcaml_replay.py); without it every program's
# labelling raises, so the whole run fails after the dumps (on an EC2 host: eval $(opam env --switch=5.4.0))
command -v ocaml > /dev/null || die "no ocaml on PATH (the replay of violating runs needs the toplevel)"
[ -f script/gen_rcaml_dq_corpus.py ] || die "run from the repository root"
[ "$DIR" = benchmarks/DQpfwCSP/rcaml_generated ] || die "the cache's place is fixed: benchmarks/DQpfwCSP/rcaml_generated, not $DIR"
tmp=$(mktemp -d) || exit 1; trap 'rm -rf "$tmp"' EXIT

if [ -n "${PROGRAMS:-}" ]; then
  [ -f "$PROGRAMS" ] || die "no $PROGRAMS"
  python3 -I script/rcaml_dq_cache.py programs --from "$PROGRAMS" "$tmp/programs" || die "cannot list the programs"
else
  for d in benchmarks/DQpCSP/rcaml_generated benchmarks/DQpfwCSP/rcaml_generated; do
    if [ -n "$(find "$d" -maxdepth 1 \( -name '*.smt2' -o -name manifest.tsv \) 2>/dev/null)" ]; then
      die "$d holds instances (give PROGRAMS= to regenerate part of the cache, or remove them to regenerate all of it)"
    fi
  done
  python3 -I script/rcaml_dq_cache.py programs --all "$tmp/programs" || die "cannot list the programs"
fi

dirs=()
for enc in ui fu flowdeps oppoly oppolyrv; do
  [ -s "$tmp/programs.$enc" ] || continue
  opt=(); [ $enc = ui ] || opt=(--encoding $enc)
  split -n r/"$JOBS" -d "$tmp/programs.$enc" "$tmp/chunk.$enc." || exit 1
  for c in "$tmp"/chunk.$enc.*; do
    [ -s "$c" ] || continue
    out="$tmp/gen.$(basename "$c")"; dirs+=("$out")
    python3 script/gen_rcaml_dq_corpus.py --bin "$BIN" --out "$out" --run-secs "$RUN_SECS" \
      --solve-secs "$SOLVE_SECS" ${SPEC_SECS:+--spec-secs "$SPEC_SECS"} ${opt[@]+"${opt[@]}"} $(cat "$c") > "$out.log" 2>&1 &
  done
done
fail=0
for p in $(jobs -p); do wait "$p" || fail=1; done
cat "$tmp"/programs.ui "$tmp"/programs.fu "$tmp"/programs.flowdeps "$tmp"/programs.oppoly "$tmp"/programs.oppolyrv \
  2> /dev/null | sort -u \
  > "$tmp/programs.all"
grep -h -E '^(CONFLICT|DISAGREE)' "${dirs[@]/%/.log}" 2>/dev/null
for d in "${dirs[@]}"; do tail -1 "$d.log"; done
[ $fail -eq 0 ] || die "a generator failed (a CONFLICT, or see its count line above); the cache is unchanged"
python3 -I script/rcaml_dq_cache.py merge "$tmp/programs.all" "${dirs[@]}" || die "merge failed"
echo "gen_rcaml_dq: DONE ($(wc -l < "$tmp/programs.all") programs)"
