#!/bin/bash
# Generate muCLP (.hes) from TimeSolver's examples, fetched at a pinned commit:
#
#   script/gen_muclp_timesolver.sh [OUT]     default OUT benchmarks/muCLP/timesolver
#
# Source: TimeSolver (https://github.com/jkeiren/TimeSolver, MIT licence), a model checker for timed automata against
# predicate equation systems (Zhang and Cleaveland, RTSS 2005; Fontana and Cleaveland, FORMATS 2014).  Its examples/
# directory holds 289 inputs (*.in): a timed automaton and a predicate equation system over its clocks and control
# variables.  examples/CorrectnessTestSuite/{Valid,Invalid}/ states the expected answer by directory; for 171 inputs
# the repository also keeps TimeSolver's own output (*.in.expectedout.gz), whose "Program Result" line is its answer.
#
# Each input is translated by script/timesolver2muclp.py (its docstring is the translation's contract) to
# OUT/<path under examples/ without .in>.hes, which begins with a comment giving the source, the MIT licence's text
# (which asks to be kept with copies), and both answers the source records.  OUT/src/<same path>.in keeps the input.
# OUT/MANIFEST.tsv lists per output: name, the directory's answer (Valid, Invalid or -), TimeSolver's recorded answer
# (or -), the translator's census notes, sha256 of the input and of the .hes.  Every output is compared with
# script/fetch/muclp-timesolver.pinned (name <TAB> sha256 of the .hes, or REFUSED); a difference, a missing or an
# extra output is listed and the script exits with status 3.  PIN_WRITE=FILE writes a pin from this run.
# Needs git and network access to github.com; python3.  Run from the repository root.
# Exit: 0 all as pinned (or no refusals, without a pin); 2 usage; 3 differs from the pin; 5 refusals not pinned.
set -u
export LC_ALL=C
[ $# -le 1 ] || { echo "usage: $0 [OUT]" >&2; exit 2; }
OUT=${1:-benchmarks/muCLP/timesolver}
PINNED=${PINNED:-script/fetch/muclp-timesolver.pinned}
TR=script/timesolver2muclp.py
COMMIT=5553ca650fc1ee8bebbfe19d678804272e69b83d
REPO=https://github.com/jkeiren/TimeSolver.git
die() { echo "gen_muclp_timesolver: $*" >&2; exit 1; }
[ -f "$TR" ] || die "no $TR (run from the repository root)"
if [ -d "$OUT" ] && [ -n "$(ls -A "$OUT" 2>/dev/null)" ]; then die "$OUT is not empty"; fi
mkdir -p "$OUT/src" || exit 1
work=$(mktemp -d) || exit 1
trap 'rm -rf "$work"' EXIT
body="$work/body"; : > "$body"
refused="$work/refused"; : > "$refused"

# the pinned commit, fetched alone; its id names its whole tree, so no per-file checksum is needed
git init -q "$work/ts" || die "git init"
git -C "$work/ts" fetch -q --depth 1 "$REPO" "$COMMIT" || die "cannot fetch $REPO at $COMMIT"
git -C "$work/ts" checkout -q FETCH_HEAD || die "cannot check out $COMMIT"
[ "$(git -C "$work/ts" rev-parse HEAD)" = "$COMMIT" ] || die "fetched commit is not $COMMIT"
lic="$work/ts/LICENSE.txt"
[ -f "$lic" ] || die "no LICENSE.txt at $COMMIT"

(cd "$work/ts/examples" && find . -name '*.in' | sed 's|^\./||' | sort) > "$work/list"
while IFS= read -r f; do
  name=${f%.in}
  case $f in
  CorrectnessTestSuite/Valid/*) dirans=Valid ;;
  CorrectnessTestSuite/Invalid/*) dirans=Invalid ;;
  *) dirans=- ;;
  esac
  rec=-
  if [ -f "$work/ts/examples/$f.expectedout.gz" ]; then
    rec=$(gzip -dc "$work/ts/examples/$f.expectedout.gz" | sed -n 's/.*Program Result:  \*\*\([A-Za-z]*\)\*\*.*/\1/p' | head -1)
    [ -n "$rec" ] || rec=-
  fi
  insha=$(sha256sum < "$work/ts/examples/$f" | cut -d' ' -f1)
  cat > "$work/h" <<EOF
Source: TimeSolver (https://github.com/jkeiren/TimeSolver), examples/$f at commit $COMMIT
   (sha256 $insha), a timed automaton and a predicate equation system (Zhang and Cleaveland, Fast on-the-fly
   parametric real-time model checking, RTSS 2005, https://doi.org/10.1109/RTSS.2005.22; Fontana and Cleaveland,
   The power of proofs: new algorithms for timed automata model checking, FORMATS 2014,
   https://doi.org/10.1007/978-3-319-10512-3_9).
Answer stated by the source's directory: $dirans.  Answer in TimeSolver's recorded output ($f.expectedout.gz): $rec.
   (valid = every initial state satisfies the START predicate; "-" = not stated.)
Licence: MIT (the repository's LICENSE.txt), whose text follows.
$(sed 's/^/   /' "$lic")
Changes: translated to muCLP by script/timesolver2muclp.py: one predicate per predicate variable over all control
   variables (int) and clocks (real), the equations in the input's order with their fixpoint signs; time
   quantifiers as real quantifiers over a delay guarded by the location invariant; transitions written out under
   \\AllAct and \\ExistAct; resets and assignments as substitutions; the initial states as the query.
EOF
  mkdir -p "$OUT/$(dirname "$name")" "$OUT/src/$(dirname "$name")" || exit 1
  if timeout "${TR_TIMEOUT:-600}" python3 -I "$TR" --report "$work/ts/examples/$f" --header "$work/h" \
       -o "$OUT/$name.hes" 2> "$work/err"; then
    cp "$work/ts/examples/$f" "$OUT/src/$f" || exit 1
    notes=$(sed -n 's/^note: //p' "$work/err" | tr '\n' ';' | sed 's/;$//')
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$name" "$dirans" "$rec" "$notes" "$insha" \
      "$(sha256sum < "$OUT/$name.hes" | cut -d' ' -f1)" >> "$body"
  else
    rm -f "$OUT/$name.hes"
    printf '%s\t%s\n' "$name" "$(tr '\n' ' ' < "$work/err" | cut -c1-300)" >> "$refused"
  fi
done < "$work/list"

n=$(wc -l < "$body")
{ echo "# muCLP generated from TimeSolver $COMMIT by script/gen_muclp_timesolver.sh"
  echo "# regenerate: script/fetch_benchmarks.sh ${FETCH_ENTRY:-<the entry that runs script/gen_muclp_timesolver.sh>}"
  echo "# name	directory_answer	recorded_answer	notes	sha256_in	sha256_hes"
  cat "$body"
  [ -s "$refused" ] && sed 's/^/# not translated: /' "$refused"; } > "$OUT/MANIFEST.tsv"
echo "$OUT: $n muCLP files written"
results="$work/results"
{ cut -f1,6 "$body"; cut -f1 "$refused" | sed 's/$/\tREFUSED/'; } | grep -v '^	' > "$results"
rc=0
if [ -s "$refused" ]; then
  echo "NOT TRANSLATED ($(wc -l < "$refused")):"; sed 's/^/  /' "$refused"; rc=5
fi
if [ -n "${PIN_WRITE:-}" ]; then
  { echo "# outputs of script/gen_muclp_timesolver.sh, pinned: name<TAB>sha256 of the .hes, or REFUSED"
    echo "# TimeSolver $COMMIT; from CoAR $(git rev-parse --short=10 HEAD 2>/dev/null)${PIN_NOTE:+, $PIN_NOTE}"
    sort "$results"; } > "$PIN_WRITE"
  echo "wrote the pin $PIN_WRITE ($n outputs, $(wc -l < "$results") names)"
fi
if [ -f "$PINNED" ]; then
  diffs=$(awk -F'\t' 'FILENAME == ARGV[1] { if ($0 !~ /^#/) pin[$1] = $2; next }
                      { got[$1] = $2; if (pin[$1] != $2) print $1 "\t" (($1 in pin) ? pin[$1] : "-") "\t" $2 }
                      END { for (n in pin) if (!(n in got)) print n "\t" pin[n] "\t-" }' "$PINNED" "$results")
  if [ -n "$diffs" ]; then
    echo "DIFFERS FROM THE PIN $PINNED ($(printf '%s\n' "$diffs" | wc -l) files; name, pinned, this run):"
    printf '%s\n' "$diffs" | sed 's/^/  /'
    exit 3
  fi
  echo "every output matches the pin $PINNED"
  [ $rc -eq 5 ] && rc=0
fi
exit $rc
