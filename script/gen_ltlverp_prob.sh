#!/usr/bin/env bash
# Regenerate benchmarks/QFL/omega_regular/ltlverp_prob: LTL-VerP's product transition systems (the FM 2024 corpus of
# Chatterjee, Goharshady, Goharshady, Karrabi and Zikelic) as probabilistic QFL problems, one file per
# program, property and noise variant.
#
#   script/gen_ltlverp_prob.sh [timeout_seconds]      (from the repository root; default 30 s per file)
#
# Needs ./_build/default/main.exe and the corpus (script/fetch_benchmarks.sh ltlverp).  Reads the four
# property directories RA, OV, RC, PR (the products with the automaton of the property, asked universally),
# not the -not ones.  For each .t2 file and each variant it runs the Printer route
#   main.exe -c config/solver/printer_lts_qfl_<variant>.json -p ltsbuchi <file>
# whose translation (QFL.LtsProb, its header is the definition) is: one equation per location, the
# outgoing transitions as a chain of conditionals in file order, the Buechi locations greatest fixpoints
# listed first, the others least fixpoints after them, and the query
#   forall xs. PRE => X_start xs >= 1.0
# Variants: loop (each step at a non-terminal program location skipped with probability 1/2), assign
# (every non-identity assignment perturbed by a uniform sample on [-1, 1]).  The normal-noise variant is
# not implemented (QFL has no binder for it), so it is not generated.
#
# Output: benchmarks/QFL/omega_regular/ltlverp_prob/<spec>/<program>.<variant>.qhes (the program's name without .c.t2),
# and benchmarks/QFL/omega_regular/ltlverp_prob/STATUS.tsv with one row per (spec, program, variant):
#   OK         written, and read back by -p qfl (with config/solver/printer.json, parse only)
#   REFUSED    the translation refused the file; the reason is the tool's own message
#   PARSEFAIL  written, but -p qfl could not read it back (the file is kept for inspection)
# A refusal is never dropped silently: every input appears in STATUS.tsv.
set -u
cd "$(dirname "$0")/.." || exit 2
T=${1:-30}
EXE=./_build/default/main.exe
IN=benchmarks/LTS/ltl/ltlverp
OUT=benchmarks/QFL/omega_regular/ltlverp_prob
[ -x "$EXE" ] || { echo "no $EXE: build main.exe first" >&2; exit 2; }
[ -d "$IN/RA" ] || { echo "no $IN: run script/fetch_benchmarks.sh ltlverp first" >&2; exit 2; }
mkdir -p "$OUT" || exit 2
STATUS=$OUT/STATUS.tsv
printf 'spec\tprogram\tvariant\tstatus\treason\n' > "$STATUS"
TMP=$(mktemp) || exit 2
trap 'rm -f "$TMP"' EXIT
for spec in RA OV RC PR; do
  mkdir -p "$OUT/$spec" || exit 2
  for f in "$IN/$spec"/*.t2; do
    prog=$(basename "$f" .t2); prog=${prog%.c}
    for v in loop assign; do
      dst=$OUT/$spec/$prog.$v.qhes
      timeout -s KILL "$T" "$EXE" -c "config/solver/printer_lts_qfl_$v.json" -p ltsbuchi "$f" > "$TMP" 2>&1 </dev/null
      rc=$?
      # A printed QFL problem separates its query from its equations by a line `where` (`s.t.` before the
      # printer changed; the reader takes both).  Checking for `s.t.` alone marked every file REFUSED.
      if [ $rc -ne 0 ] || ! grep -qE '^(s\.t\.|where)$' "$TMP"; then
        reason=$(grep -m1 -v '^\s*$' "$TMP" | tr '\t' ' ' | cut -c1-200)
        [ $rc -eq 137 ] && reason="timeout after ${T}s"
        rm -f "$dst"
        printf '%s\t%s\t%s\tREFUSED\t%s\n' "$spec" "$prog" "$v" "${reason:-exit $rc, no output}" >> "$STATUS"
        continue
      fi
      cp "$TMP" "$dst" || exit 2
      timeout -s KILL "$T" "$EXE" -c config/solver/printer.json -p qfl "$dst" > "$TMP" 2>&1 </dev/null
      rc=$?
      if [ $rc -eq 0 ] && grep -qE '^(s\.t\.|where)$' "$TMP"; then
        printf '%s\t%s\t%s\tOK\t\n' "$spec" "$prog" "$v" >> "$STATUS"
      else
        reason=$(grep -m1 -v '^\s*$' "$TMP" | tr '\t' ' ' | cut -c1-200)
        printf '%s\t%s\t%s\tPARSEFAIL\t%s\n' "$spec" "$prog" "$v" "${reason:-exit $rc}" >> "$STATUS"
      fi
    done
  done
done
echo "spec variant: OK REFUSED PARSEFAIL"
for spec in RA OV RC PR; do
  for v in loop assign; do
    n() { awk -F'\t' -v s="$spec" -v v="$v" -v k="$1" '$1==s && $3==v && $4==k' "$STATUS" | wc -l; }
    echo "$spec $v: $(n OK) $(n REFUSED) $(n PARSEFAIL)"
  done
done
echo "refusal reasons (count, reason):"
awk -F'\t' '$4=="REFUSED"{print $5}' "$STATUS" | sed -E 's/[0-9]+:[0-9]+//g' | sort | uniq -c | sort -rn
echo "DONE"
