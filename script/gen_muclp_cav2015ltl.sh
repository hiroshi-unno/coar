#!/bin/bash
# Write the muCLP encodings of the RERS 2012 programs of the CAV 2015 LTL benchmarks (benchmarks/C/ltl/cav2015ltl/
# res2012/P14..P19, 300 programs, each a C program with one `//@ ltl invariant` property), as CoAR's C LTL frontend
# gives them:
#   benchmarks/C/ltl/cav2015ltl/res2012/<P>/<name>.c  ->  OUT/res2012/<P>/<name>.c.hes
# The other 41 programs of that corpus (coolant, decision-predicates) have tracked encodings made by an older printer,
# benchmarks/muCLP/popl2023mod/cav2015ltl-hes, and are not written here.
#
#   script/gen_muclp_cav2015ltl.sh [OUT]   generate into OUT (default benchmarks/muCLP/cav2015ltl, which is ignored);
#                                          script/fetch_benchmarks.sh muclp-cav2015ltl runs this
#
# Needs main.exe built (BIN, default ./_build/default/main.exe) and the corpus fetched (script/fetch_benchmarks.sh
# cav2015ltl, which this script runs when the corpus is absent; it needs the network); run from the repository root.
# Each encoding is
#   main.exe -c ./config/solver/printer.json -p cltl <source> > OUT/<path>.hes
# under `timeout GEN_TIMEOUT` (default 900 s; the slowest file printed in about 120 s on 2026-10-21), and is read back
# once with -p muclp under the same printer config.  A source the frontend refuses, or that does not print within the
# limit, is recorded in OUT/REFUSED.tsv (path, REFUSED or TIMEOUT, the first line of the error) and gets no .hes.
# JOBS (default 1) sources are printed at once.
# OUT/MANIFEST.tsv records the CoAR commit and, per source, the sha256 of source and output.  Every result is compared
# with script/fetch/muclp-cav2015ltl.pinned (source path <TAB> sha256 of the output, or REFUSED or TIMEOUT); a
# difference, a missing or an extra result is listed and the script exits with status 3 (the files are still placed),
# so a frontend change that alters an encoding is seen.  PIN_WRITE=FILE writes a pin from this run instead; a new pin
# is a decision, taken when the frontend changes an encoding on purpose.
set -u
export LC_ALL=C
OUT=${1:-benchmarks/muCLP/cav2015ltl}
BIN=${BIN:-./_build/default/main.exe}
SRC=benchmarks/C/ltl/cav2015ltl
PINNED=${PINNED:-script/fetch/muclp-cav2015ltl.pinned}
GEN_TIMEOUT=${GEN_TIMEOUT:-900}
JOBS=${JOBS:-1}
die() { echo "gen_muclp_cav2015ltl: $*" >&2; exit 1; }
[ -x "$BIN" ] || die "no $BIN (build main.exe first)"
if [ ! -d "$SRC/res2012" ]; then
  script/fetch_benchmarks.sh cav2015ltl || die "could not fetch $SRC"
fi
[ -d "$SRC/res2012" ] || die "no $SRC/res2012"
if [ -d "$OUT" ] && [ -n "$(ls -A "$OUT" 2>/dev/null)" ]; then die "$OUT is not empty"; fi
mkdir -p "$OUT" || exit 1
work=$(mktemp -d) || exit 1; trap 'rm -rf "$work"' EXIT
find "$SRC/res2012" -name '*.c' | sort > "$work/sources"
[ -s "$work/sources" ] || die "no sources under $SRC/res2012"

# one source: print it, read the print back, and write one result line to $work/rows/<n>
one() {
  local f=$1 rel out err rc
  rel=${f#"$SRC"/}; out=$OUT/$rel.hes; err=$work/err.$$.$RANDOM
  mkdir -p "$(dirname "$out")" || return 1
  timeout -s TERM -k 30 "$GEN_TIMEOUT" "$BIN" -c ./config/solver/printer.json -p cltl "$f" > "$out" 2> "$err"
  rc=$?
  if [ $rc -eq 124 ] || [ $rc -eq 137 ]; then
    rm -f "$out"; printf '%s\tTIMEOUT\tno output within %s s\n' "$f" "$GEN_TIMEOUT"
  elif [ $rc -ne 0 ] || [ ! -s "$out" ]; then
    rm -f "$out"; printf '%s\tREFUSED\texit status %s: %s\n' "$f" "$rc" "$(grep -m1 . "$err" | cut -c1-200)"
  elif ! "$BIN" -c ./config/solver/printer.json -p muclp "$out" > /dev/null 2> "$err"; then
    rm -f "$out"; printf '%s\tREFUSED\tthe muCLP reader refused the print: %s\n' "$f" "$(grep -m1 . "$err" | cut -c1-200)"
  else
    printf '%s\t%s\t%s\n' "$f" "$(sha256sum < "$f" | cut -d' ' -f1)" "$(sha256sum < "$out" | cut -d' ' -f1)"
  fi
  rm -f "$err"
}
export -f one; export SRC OUT BIN GEN_TIMEOUT work
xargs -a "$work/sources" -d '\n' -P "$JOBS" -I{} bash -c 'one "$1"' _ {} > "$work/rows" || die "a worker failed"
awk -F'\t' 'NF == 3 && $2 != "TIMEOUT" && $2 != "REFUSED"' "$work/rows" | sort > "$work/body"
awk -F'\t' '$2 == "TIMEOUT" || $2 == "REFUSED"' "$work/rows" | sort > "$OUT/REFUSED.tsv"
[ -s "$OUT/REFUSED.tsv" ] || rm -f "$OUT/REFUSED.tsv"
{ echo "# muCLP encodings of benchmarks/C/ltl/cav2015ltl/res2012, CoAR's C LTL frontend (script/gen_muclp_cav2015ltl.sh)"
  echo "# regenerate: script/fetch_benchmarks.sh ${FETCH_ENTRY:-<the entry that runs script/gen_muclp_cav2015ltl.sh>}"
  echo "# command: main.exe -c ./config/solver/printer.json -p cltl <source>"
  echo "# source_path	sha256_source	sha256_output"
  cat "$work/body"; } > "$OUT/MANIFEST.tsv"
nref=$( [ -f "$OUT/REFUSED.tsv" ] && wc -l < "$OUT/REFUSED.tsv" || echo 0)
echo "$OUT: $(wc -l < "$work/body") muCLP encodings written, $nref sources not encoded (REFUSED.tsv), of $(wc -l < "$work/sources")"
# what this run made of each source: the output's sha256, or REFUSED or TIMEOUT
{ cut -f1,3 "$work/body"; [ -f "$OUT/REFUSED.tsv" ] && cut -f1,2 "$OUT/REFUSED.tsv"; } | sort > "$work/results"
if [ -n "${PIN_WRITE:-}" ]; then
  { echo "# outputs of script/gen_muclp_cav2015ltl.sh, pinned: source_path<TAB>sha256 of the output, or REFUSED or TIMEOUT"
    echo "# rewritten by a run with PIN_WRITE=<this file>; every regeneration compares its outputs with it"
    [ -n "${PIN_NOTE:-}" ] && echo "# note: $PIN_NOTE"
    cat "$work/results"; } > "$PIN_WRITE"
  echo "wrote the pin $PIN_WRITE ($(wc -l < "$work/results") sources)"
fi
if [ -f "$PINNED" ]; then
  diffs=$(join -t $'\t' -a1 -a2 -e - -o 0,1.2,2.2 <(grep -v '^#' "$PINNED" | sort) "$work/results" | awk -F'\t' '$2 != $3')
  if [ -n "$diffs" ]; then
    echo "DIFFERS FROM THE PIN $PINNED ($(printf '%s\n' "$diffs" | wc -l) sources; pinned, this run):"
    printf '%s\n' "$diffs" | awk -F'\t' '{ print "  " $1 "  " $2 "  " $3 }'
    exit 3
  fi
  echo "every result matches the pin $PINNED"
else
  echo "no pin at $PINNED: outputs not compared"
fi
