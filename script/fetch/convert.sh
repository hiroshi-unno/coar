#!/bin/bash
# Run one of this repository's corpus converters on corpora that script/fetch_benchmarks.sh places, as the GEN of a
# `generate` entry, so that a converted set is made by the fetch script and checked against a manifest like any other.
#
#   script/fetch/convert.sh SOURCES CONVERTER [ARG...] DEST
#
# SOURCES is a comma-separated list of fetch entries the converter reads.  Each is placed first by
# `script/fetch_benchmarks.sh NAME`, which fetches and checks an absent corpus and leaves a present one alone.
# CONVERTER (a Python script under script/) is then run as `$PYTHON -I CONVERTER ARG...` (PYTHON defaults to python3;
# four of the converters need Python 3.8 or later), where an ARG that is exactly @OUT stands for DEST.  A converter
# that takes no @OUT writes to a fixed directory of its own, which must be DEST.
# The converter must write DEST and nothing else; the entry's manifest pins every file in it (the fetch script checks
# that after this returns).  Run from the repository root.  Exit 0 when the converter succeeded and DEST is non-empty.
set -u
[ $# -ge 3 ] || { echo "usage: $0 SOURCES CONVERTER [ARG...] DEST" >&2; exit 2; }
srcs=$1; conv=$2; shift 2
dest=${!#}
args=()
while [ $# -gt 1 ]; do
  if [ "$1" = @OUT ]; then args+=("$dest"); else args+=("$1"); fi
  shift
done
[ -f "$conv" ] || { echo "   convert: no converter $conv" >&2; exit 2; }
for s in ${srcs//,/ }; do
  bash script/fetch_benchmarks.sh "$s" || { echo "   convert: cannot place the source corpus $s" >&2; exit 1; }
done
echo "   converting with $conv"
"${PYTHON:-python3}" -I "$conv" ${args[@]+"${args[@]}"} || { echo "   convert: $conv failed" >&2; exit 1; }
[ -d "$dest" ] && [ -n "$(ls -A "$dest" 2>/dev/null)" ] || { echo "   convert: $conv wrote nothing to $dest" >&2; exit 1; }
