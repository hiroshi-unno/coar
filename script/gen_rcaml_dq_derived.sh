#!/bin/bash
# Regenerate the two caches derived from RCaml's dumps beside rcaml_generated, in place:
#
#   script/gen_rcaml_dq_derived.sh small [LIST]   the small instances (benchmarks/DQpCSP/rcaml_small/ and its
#       manifest): `gen_rcaml_dq_corpus.py --small-of benchmarks/DQpfwCSP/rcaml_generated/manifest.tsv` on today's
#       cached whole instance of each stem LIST names (default script/fetch/rcaml-dq.small); each one's small form,
#       labelled by the generator's rules (the whole instance's label carried over, or PCSat's re-verified solution of
#       the small form), replaces the files and rows of that stem
#   script/gen_rcaml_dq_derived.sh ghost [LIST]   the ghost-parameter instances (benchmarks/{pfwnCSP,CHC}/rcaml_ghost/,
#       manifest benchmarks/pfwnCSP/rcaml_ghost/manifest.tsv): `gen_rcaml_dq_corpus.py --encoding ghost` on the
#       programs LIST names (default script/fetch/rcaml-dq.ghost), replacing those programs' files and rows
#
# The two are tracked only as a cache: their labels cost PCSat runs (and, for ghost, RCaml runs) and PCSat's answers
# move between runs.  script/check_rcaml_dq_derived.sh says which stems or programs to give here as LIST.  A small
# form depends on the whole instance's file and label, so regenerate rcaml_generated (script/gen_rcaml_dq.sh) first.
#
# Environment: BIN (default ./_build/default/main.exe), RUN_SECS (60), SOLVE_SECS (90), JOBS (1), and COAR_RUNNER /
# COAR_RUNNER_SOLVE as for the generator (the small transformation itself has no wall limit).  Run from the repository root; exit 1 when a generator run fails (a label
# CONFLICT among them), 2 on a usage error, else 0.  Ends with a `DONE` line.
set -u
export LC_ALL=C
what=${1:-}; list=${2:-}
BIN=${BIN:-./_build/default/main.exe}; RUN_SECS=${RUN_SECS:-60}; SOLVE_SECS=${SOLVE_SECS:-90}; JOBS=${JOBS:-1}
case $what in
small) list=${list:-script/fetch/rcaml-dq.small} ;;
ghost) list=${list:-script/fetch/rcaml-dq.ghost} ;;
*) sed -n '2,19p' "$0"; exit 2 ;;
esac
[ -f script/gen_rcaml_dq_corpus.py ] || { echo "gen_rcaml_dq_derived: run from the repository root" >&2; exit 2; }
[ -x "$BIN" ] || { echo "gen_rcaml_dq_derived: no $BIN" >&2; exit 2; }
tmp=$(mktemp -d) || exit 2; trap 'rm -rf "$tmp"' EXIT
grep -v '^#' "$list" | sed 's/#.*//;/^ *$/d' > "$tmp/keys"
if [ $what = small ]; then
  # a line is `STEM [sigma=lfp|spec|auto]`: the small form's instantiation (default auto: the least model, and a
  # model of SPEC when the least model does not converge); one chunk set per sigma
  for sg in auto lfp spec; do : > "$tmp/inputs.$sg"; done
  while read -r stem rest; do
    sg=auto; case "$rest" in *sigma=*) sg=${rest##*sigma=}; sg=${sg%% *} ;; esac
    f=$(ls benchmarks/DQpfwCSP/rcaml_generated/"$stem"_{sat,unsat,unlabelled,conflict}.smt2 2>/dev/null | head -1)
    if [ -n "$f" ]; then echo "$f" >> "$tmp/inputs.$sg"; else echo "gen_rcaml_dq_derived: no cached whole instance $stem"; fi
  done < "$tmp/keys"
  for sg in auto lfp spec; do split -n r/"$JOBS" -d "$tmp/inputs.$sg" "$tmp/chunk.$sg." || exit 2; done
  awk '{print $1}' "$tmp/keys" > "$tmp/keys1"; mv "$tmp/keys1" "$tmp/keys"
else
  split -n r/"$JOBS" -d "$tmp/keys" "$tmp/chunk." || exit 2
fi
dirs=()
for c in "$tmp"/chunk.*; do
  [ -s "$c" ] || continue
  out="$tmp/gen.$(basename "$c")"; dirs+=("$out")
  if [ $what = small ]; then
    sg=$(basename "$c" | cut -d. -f2)
    python3 script/gen_rcaml_dq_corpus.py --bin "$BIN" --out "$out" --solve-secs "$SOLVE_SECS" --small-sigma "$sg" \
      --small-of benchmarks/DQpfwCSP/rcaml_generated/manifest.tsv $(cat "$c") > "$out.log" 2>&1 &
  else
    python3 script/gen_rcaml_dq_corpus.py --bin "$BIN" --out "$out" --run-secs "$RUN_SECS" --solve-secs "$SOLVE_SECS" \
      --encoding ghost $(cat "$c") > "$out.log" 2>&1 &
  fi
done
fail=0
for p in $(jobs -p); do wait "$p" || fail=1; done
for d in "${dirs[@]}"; do grep -E '^(SMALL-REFUSED|CONFLICT|DUMP-FAILED|NOT-GENERATED)' "$d.log"; tail -1 "$d.log"; done
[ $fail -eq 0 ] || { echo "gen_rcaml_dq_derived: a generator run failed; the cache is unchanged"; echo "DONE rc=1"; exit 1; }
python3 -I script/rcaml_dq_cache.py --set $what merge "$tmp/keys" "${dirs[@]}" || { echo "DONE rc=1"; exit 1; }
echo "DONE rc=0"
