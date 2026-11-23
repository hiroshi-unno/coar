#!/bin/bash
# Write the 90 CNF formulas of benchmarks/SAT/petite with the generator that wrote them: cnfgen 0.7.1 (Massimo Lauria,
# https://massimolauria.github.io/cnfgen; the ordering principle `op`, its total variant `op -t` and the graph
# ordering principle `gop` on complete graphs) on networkx 2.2, under Python 2.7, which that cnfgen needs.
#
#   script/gen_sat_petite.sh [OUT]   generate into OUT (default benchmarks/SAT/petite, which is ignored);
#                                    script/fetch_benchmarks.sh sat-petite runs this and checks the manifest
#
# script/fetch/sat-petite.manifest gives, per file, cnfgen's arguments (the file records them in its own
# `c COMMAND LINE:` header line), the destination and the sha256.  An argument list ending in ` | sed s/-2/2/g` is
# a `-alt` file: the same output with every `-2` replaced by `2`, which flips the polarity of every literal whose
# text starts with -2 (variables 2 and 20-29, ...) and also turns the header's `2012-2016` into `20122016`.  That
# post-processing is not recorded anywhere; it is inferred, and it reproduces all 54 -alt files byte for byte.
# The three packages are downloaded from PyPI as source archives pinned by sha256 and are only unpacked, never
# installed.  Needs curl, tar, unzip and PYTHON2 (default python2); run from the repository root.
set -u
export LC_ALL=C
OUT=${1:-benchmarks/SAT/petite}
PY=${PYTHON2:-python2}
MANIFEST=script/fetch/sat-petite.manifest
die() { echo "gen_sat_petite: $*" >&2; exit 1; }
command -v "$PY" >/dev/null 2>&1 || die "no $PY (cnfgen 0.7.1 runs under Python 2.7 only; set PYTHON2)"
"$PY" -c 'import sys; sys.exit(sys.version_info[0] != 2)' || die "$PY is not a Python 2"
[ -f "$MANIFEST" ] || die "no $MANIFEST (run from the repository root)"
if [ -d "$OUT" ] && [ -n "$(ls -A "$OUT" 2>/dev/null)" ]; then die "$OUT is not empty"; fi
tmp=$(mktemp -d) || exit 1; trap 'rm -rf "$tmp"' EXIT
while read -r url sum; do
  f="$tmp/$(basename "$url")"
  curl -sSL --fail --retry 3 --retry-delay 5 -o "$f" "$url" || die "cannot download $url"
  [ "$(sha256sum < "$f" | cut -d' ' -f1)" = "$sum" ] || die "$url has not the sha256 $sum"
  case $f in *.zip) unzip -q "$f" -d "$tmp" ;; *) tar -xzf "$f" -C "$tmp" ;; esac || die "cannot unpack $f"
done <<'EOF'
https://files.pythonhosted.org/packages/69/77/cc550fb40563ea69341ae17f2a0021f584259b5e885c493fdff570f619e8/CNFgen-0.7.1.tar.gz 1309aa159eeeaa77eaa5db1f0ec20b84f9d05b1232add94fc31f87fecf4d3252
https://files.pythonhosted.org/packages/f3/f4/7e20ef40b118478191cec0b58c3192f822cace858c19505c7670961b76b2/networkx-2.2.zip 45e56f7ab6fe81652fb4bc9f44faddb0e9025f469f602df14e3b2551c2ea5c8b
https://files.pythonhosted.org/packages/da/93/84fa12f2dc341f8cf5f022ee09e109961055749df2d0c75c5f98746cfe6c/decorator-4.4.2.tar.gz e3a62f0520172440ca0dcc823749319382e377f37f140a0b99ef45fecb84bfe7
EOF
# The packages' own directories, first on the path: nothing installed on the host is read in their place.
export PYTHONPATH="$tmp/CNFgen-0.7.1:$tmp/networkx-2.2:$tmp/decorator-4.4.2/src"
mkdir -p "$OUT" || exit 1
n=0
while IFS=$'\t' read -r args dst _; do
  alt=; case $args in *' | sed s/-2/2/g') alt=1; args=${args% | sed s/-2/2/g} ;; esac
  out="$OUT/$(basename "$dst")"
  # sys.argv[0] is what cnfgen writes after `COMMAND LINE:`, so it is set to the command's name.
  # shellcheck disable=SC2086  # the arguments are words
  "$PY" -c 'import sys; sys.argv[0] = "cnfgen"
from cnfformula.cnfgen import command_line_utility
command_line_utility(sys.argv)' $args > "$out" || die "cnfgen $args failed"
  [ -z "$alt" ] || sed -i 's/-2/2/g' "$out" || die "sed on $out failed"
  n=$((n + 1))
done < <(grep -vE '^\s*(#|$)' "$MANIFEST")
echo "$OUT: $n formulas written"
