#!/bin/bash
# Generate muCLP (.hes) from published PBES benchmark sets, fetched from their own pinned sources:
#
#   script/gen_muclp_pbes.sh mcrl2-examples   [OUT]   mCRL2's examples/pbes/ (Boost Software License 1.0), at a pinned
#                                                     commit; default OUT benchmarks/muCLP/mcrl2-examples
#   script/gen_muclp_pbes.sh pbes-quotienting [OUT]   Neele, Willemse and Groote's benchmarks of PBES quotienting
#                                                     (FACS 2018, SCP 2020), Zenodo record 3528142 (CC BY 4.0);
#                                                     default OUT benchmarks/muCLP/pbes-quotienting
#   script/gen_muclp_pbes.sh mcrl2-tests      [OUT]   the textual PBESs of mCRL2's regression tests (tests/regression,
#                                                     Boost Software License 1.0), at the same pinned commit
#   script/gen_muclp_pbes.sh merc-pbes        [OUT]   the textual PBESs of MERCorg/benchmarks-pbes (Boost Software
#                                                     License 1.0), at a pinned commit
#   script/gen_muclp_pbes.sh mcrl2-models     [OUT]   PBESs made by mCRL2 from the specifications and modal formulas
#                                                     of mCRL2's examples/ and tests/regression/, at the same commit
#   script/gen_muclp_pbes.sh pbes-artifacts   [OUT]   PBESs made by mCRL2 from the specifications and formulas of
#                                                     the published artifacts of PBES papers (Zenodo, GitHub)
# The sources of the last four are listed in script/fetch/muclp-<set>.sources (a file and its sha256) or
# script/fetch/muclp-<set>.pairs (one PBES per line: name, directory, answer, the mCRL2 commands that make it).
#
# script/fetch_benchmarks.sh muclp-<set> runs this for each set.  Run from the repository root.
#
# How each file is made.  A source that is already a PBES in mCRL2's textual format (the examples, and the archive's
# mccarthy, takeuchi and trading) is translated by script/pbes2muclp.py as it is.  A source given as an mCRL2
# specification and a modal mu-calculus formula is first turned into a PBES by mCRL2 itself, with the commands of the
# archive's own run script for that family (mcrl22lps, lps2pbes or lpsbisim2pbes, and the pbesinst/pbesrewr/
# pbesconstelm/pbesparelm steps the script applies), printed with pbespp, and then translated; the commands are
# written into each output's header.  Those need mCRL2's command-line tools: MCRL2_BIN names their directory (default:
# found on PATH).  Without them, those files are not generated and are listed, and the script exits with status 4
# after placing the others.  mCRL2 built from source (tools/release and tools/experimental, no GUI): the pins of
# mcrl2-examples and pbes-quotienting were made with 202507.0 and accept 202607.0's outputs too (each output's header
# names the version, and 202607.0 prints six of those PBESs with other variable names, summand orders or
# parentheses), the other four sets' pins with 202607.0; another version may print an equal PBES differently, which
# the pin then reports.
#
# Each output OUT/<name>.hes begins with a comment giving its source, its licence and attribution, how it was made,
# and the answer the source reports for its initial instance (or "not reported").  OUT/pbes/<name>.txt keeps the
# textual PBES that was translated, so the translation can be read against it.  OUT/MANIFEST.tsv lists per output:
# name, source path, expected answer, sha256 of the textual PBES and of the .hes.  Every output is compared with
# script/fetch/muclp-<set>.pinned (name <TAB> sha256 of the .hes, or REFUSED or TOOLARGE for a name the translator
# or mCRL2 refuses or a size limit leaves out); a difference, a missing or an extra output is listed and the script
# exits with status 3 (the files are still placed).  PIN_WRITE=FILE writes a pin from this run.
# GEN_CHECK_ONLY=1 generates nothing: it compares an OUT placed earlier (a copy from script/gen_cache.py, which
# script/fetch_benchmarks.sh checks this way before using it) with the pin -- each OUT/<name>.hes by its sha256, and the
# names its MANIFEST.tsv lists as not translated or too large -- and exits 0 when they agree (or there is no pin), 3 when
# they differ, 1 when OUT has no MANIFEST.tsv.
# Exit: 0 all as pinned (or no refusals, without a pin); 2 usage; 3 differs from the pin; 4 no mCRL2 for some
# names; 5 refusals and no pin to say they are expected.
set -u
export LC_ALL=C
WHICH=${1:-}
case $WHICH in
mcrl2-examples | pbes-quotienting | mcrl2-tests | merc-pbes | mcrl2-models | pbes-artifacts) ;;
*) echo "usage: $0 mcrl2-examples|pbes-quotienting|mcrl2-tests|merc-pbes|mcrl2-models|pbes-artifacts [OUT]" >&2; exit 2 ;;
esac
OUT=${2:-benchmarks/muCLP/$WHICH}
PINNED=${PINNED:-script/fetch/muclp-$WHICH.pinned}
TR=script/pbes2muclp.py
die() { echo "gen_muclp_pbes: $*" >&2; exit 1; }

# pin_diffs MISSING RESULTS: one line `name<TAB>pinned<TAB>this run` per name whose result is not one the pin accepts,
# or that the pin names and RESULTS lacks (unless MISSING lists it: not generated for want of mCRL2, reported apart).
# RESULTS lines are `name<TAB>sha256 of the .hes`, or REFUSED or TOOLARGE.  A name may be pinned to several accepted
# values, one line each.
pin_diffs() {
  awk -F'\t' 'FILENAME == ARGV[1] { if ($0 !~ /^#/) { ok[$1 "\t" $2] = 1; pin[$1] = pin[$1] (pin[$1] ? "|" : "") $2 }; next }
              FILENAME == ARGV[2] { skip[$1] = 1; next }
              { got[$1] = $2; if (!(($1 "\t" $2) in ok)) print $1 "\t" (pin[$1] ? pin[$1] : "-") "\t" $2 }
              END { for (n in pin) if (!(n in got) && !(n in skip)) print n "\t" pin[n] "\t-" }' \
      "$PINNED" "$1" "$2"
}

if [ -n "${GEN_CHECK_ONLY:-}" ]; then
  [ -f "$OUT/MANIFEST.tsv" ] || die "$OUT/MANIFEST.tsv is missing: not an output of this script"
  if [ ! -f "$PINNED" ]; then echo "no pin $PINNED: nothing to check $OUT against"; exit 0; fi
  work=$(mktemp -d) || exit 1
  trap 'rm -rf "$work"' EXIT
  : > "$work/none"
  # the results as a generation reports them, read from what is placed: every top-level .hes by its content (so an
  # altered, missing or extra file shows), and the refusals and size exclusions its MANIFEST.tsv records
  { for f in "$OUT"/*.hes; do
      [ -f "$f" ] && printf '%s\t%s\n' "$(basename "$f" .hes)" "$(sha256sum < "$f" | cut -d' ' -f1)"
    done
    sed -n 's/^# not translated or not generated: //p' "$OUT/MANIFEST.tsv" | cut -f1 | sed 's/$/\tREFUSED/'
    sed -n 's/^# too large: //p' "$OUT/MANIFEST.tsv" | cut -f1 | sed 's/$/\tTOOLARGE/'; } |
    grep -v '^	' > "$work/results"
  diffs=$(pin_diffs "$work/none" "$work/results")
  if [ -n "$diffs" ]; then
    echo "$OUT DIFFERS FROM THE PIN $PINNED ($(printf '%s\n' "$diffs" | wc -l) files; name, pinned, placed):"
    printf '%s\n' "$diffs" | sed 's/^/  /'
    exit 3
  fi
  echo "$OUT: every placed output matches the pin $PINNED ($(wc -l < "$work/results") names)"
  exit 0
fi

[ -f "$TR" ] || die "no $TR (run from the repository root)"
if [ -d "$OUT" ] && [ -n "$(ls -A "$OUT" 2>/dev/null)" ]; then die "$OUT is not empty"; fi
mkdir -p "$OUT/pbes" || exit 1
work=$(mktemp -d) || exit 1
trap 'rm -rf "$work"' EXIT
body="$work/body"; : > "$body"
missing="$work/missing"; : > "$missing"
refused="$work/refused"; : > "$refused"
toolarge="$work/toolarge"; : > "$toolarge"
# Size limits (bytes; 0 = none).  A PBES text above TXT_LIMIT is not translated and an output above HES_LIMIT is not
# placed; both are listed as too large and pinned as such.  The defaults and why are in the comment at HES_LIMIT_DEFAULT.
# Both 256 MiB, a guard against a runaway input or output rather than a judgement of usefulness: the outputs are made
# at fetch time and never tracked, so their size costs only the local disk.  The largest PBES text of the six sets is
# 25 MB (MERC's tictactoe_0) and the largest output 184 MB (Lann's ring after pbesinst,
# por.lann.5.what_comes_out_must_be_what_went_in).
TXT_LIMIT=${TXT_LIMIT:-268435456}
HES_LIMIT_DEFAULT=268435456
HES_LIMIT=${HES_LIMIT:-$HES_LIMIT_DEFAULT}

MCRL2_COMMIT=2f268707358dd01add3f82001032f0b476922ec9
ZENODO_URL="https://zenodo.org/records/3528142/files/pbes_quotienting_experiments.tar.gz?download=1"
ZENODO_SHA256=2cc3635b7a37f1e25c7ab27fa01b989b4dae729b22d1ba129386244326a22151

fetch() { # URL DEST SHA256
  curl -sSL --fail --retry 3 --retry-delay 5 --retry-all-errors -o "$2" "$1" || die "cannot fetch $1"
  local got; got=$(sha256sum < "$2" | cut -d' ' -f1)
  [ "$got" = "$3" ] || die "$1: sha256 $got, pinned $3"
}

tool() { # the path of an mCRL2 tool, or nothing
  if [ -n "${MCRL2_BIN:-}" ]; then [ -x "$MCRL2_BIN/$1" ] && echo "$MCRL2_BIN/$1"; else command -v "$1"; fi
}
have_mcrl2() { [ -n "$(tool lps2pbes)" ] && [ -n "$(tool mcrl22lps)" ] && [ -n "$(tool pbespp)" ]; }

# emit NAME SOURCE_PATH EXPECTED HEADER_FILE PBES_TEXT
emit() {
  local name=$1 src=$2 exp=$3 hdr=$4 txt=$5 sz
  sz=$(wc -c < "$txt")
  if [ "$TXT_LIMIT" -gt 0 ] && [ "$sz" -gt "$TXT_LIMIT" ]; then
    printf '%s\t%s\n' "$name" "PBES text of $sz bytes (TXT_LIMIT $TXT_LIMIT)" >> "$toolarge"; return 1
  fi
  cp "$txt" "$OUT/pbes/$name.txt" || exit 1
  if grep -q '^glob' "$txt"; then
    { cat "$hdr"; echo "   Global variables (glob) are replaced by a representative value of their sort (false, 0, 1 for Pos, a
   struct's first constructor), as mCRL2's own solvers do before instantiating."; } > "$work/hg"; hdr="$work/hg"
  fi
  if timeout "${TR_TIMEOUT:-600}" python3 -I "$TR" "$txt" --header "$hdr" -o "$OUT/$name.hes" 2> "$work/err"; then
    sz=$(wc -c < "$OUT/$name.hes")
    if [ "$HES_LIMIT" -gt 0 ] && [ "$sz" -gt "$HES_LIMIT" ]; then
      rm -f "$OUT/$name.hes" "$OUT/pbes/$name.txt"
      printf '%s\t%s\n' "$name" "muCLP output of $sz bytes (HES_LIMIT $HES_LIMIT)" >> "$toolarge"; return 1
    fi
    printf '%s\t%s\t%s\t%s\t%s\n' "$name" "$src" "$exp" "$(sha256sum < "$txt" | cut -d' ' -f1)" \
      "$(sha256sum < "$OUT/$name.hes" | cut -d' ' -f1)" >> "$body"
  else
    rm -f "$OUT/$name.hes" "$OUT/pbes/$name.txt"
    printf '%s\t%s\n' "$name" "$(tr '\n' ' ' < "$work/err" | cut -c1-300)" >> "$refused"
    return 1
  fi
}

LIC_BOOST="Licence: Boost Software License 1.0 (mCRL2's COPYING), whose text follows.
   Copyright (C) 2005-2026 Eindhoven University of Technology (mCRL2's README).

   Boost Software License - Version 1.0 - August 17th, 2003

   Permission is hereby granted, free of charge, to any person or organization
   obtaining a copy of the software and accompanying documentation covered by
   this license (the \"Software\") to use, reproduce, display, distribute,
   execute, and transmit the Software, and to prepare derivative works of the
   Software, and to permit third-parties to whom the Software is furnished to
   do so, all subject to the following:

   The copyright notices in the Software and this entire statement, including
   the above license grant, this restriction and the following disclaimer,
   must be included in all copies of the Software, in whole or in part, and
   all derivative works of the Software, unless such copies or derivative
   works are solely in the form of machine-executable object code generated by
   a source language processor.

   THE SOFTWARE IS PROVIDED \"AS IS\", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
   FITNESS FOR A PARTICULAR PURPOSE, TITLE AND NON-INFRINGEMENT. IN NO EVENT
   SHALL THE COPYRIGHT HOLDERS OR ANYONE DISTRIBUTING THE SOFTWARE BE LIABLE
   FOR ANY DAMAGES OR OTHER LIABILITY, WHETHER IN CONTRACT, TORT OR OTHERWISE,
   ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
   DEALINGS IN THE SOFTWARE."

LIC_BOOST_REPO="Licence: Boost Software License 1.0 (the repository's LICENSE), whose text follows.
$(printf '%s\n' "$LIC_BOOST" | tail -n +3)"

CHANGES="Changes: translated to muCLP by script/pbes2muclp.py: equations, their order and fixpoint signs, and the
   initial instance as in the PBES; Real is real; Int, Nat and Pos are int, quantifiers over Nat and Pos guarded by
   their range; Bool is int 0/1 (a Bool term in an argument position that is not a variable, a constant or a
   negation of one is case-split at its atom); struct sorts are SMT-LIB datatypes."

# ---------------------------------------------------------------- mCRL2 examples/pbes
gen_examples() {
  local base="https://raw.githubusercontent.com/mCRL2org/mCRL2/$MCRL2_COMMIT/examples/pbes"
  # file <TAB> sha256 <TAB> answer at the initial instance (by reading the PBES; mCRL2 states none)
  local files="pbes_inst_tr_1.txt	27f4230798b70e74f11442569b39369c937a583082339287f6169c8737fba31e	true
pbes_inst_tr_2.txt	d3a0757361d34418501c66d49259e931acfd2fcee3fa664bb2f2ab591bba80df	true
pbes_inst_tr_3.txt	a0cfb71ff5ee67a60c5a520481678a8c1c1a5dfd443f5c70b039b466b4b7e4bf	false
pbes_inst_tr_4.txt	ae167172822d4f37519be641a73abd1c250e37066f2c98cc61dc6c3268fcb8e4	true
pbes_inst_tr_5.txt	820eb1ccb14bd865a48da065bc967bc44193a972ef8c91779d0d043720db5d03	true
datatypes.txt	7799ebfd9ecc0f2175a0cb6ade1cef7509c7252159cedc0ecd140c6f6ebeea3e	false
true.txt	78fb0b4a0af94a4f700d9ce0e16fb13400aaca1434493d10e9f53da41a426e7c	true"
  # Not generated, on purpose: nonmonotonic.txt (mu X = !X, which its own comment says is not monotonic, so it has
  # no solution as a PBES) and overloading.txt (one name bound by three equations, which its comment says is no longer
  # allowed); both are examples of input mCRL2 rejects.
  while IFS=$'\t' read -r f sha exp; do
    fetch "$base/$f" "$work/$f" "$sha"
    local name=${f%.txt}
    local lit=""
    case $f in pbes_inst_tr_*) lit="
   It is example ${name#pbes_inst_tr_} of A. van Dam, B. Ploeger and T.A.C. Willemse, Instantiation for
   Parameterised Boolean Equation Systems, Computer Science Report 08-11, Eindhoven University of Technology, 2008." ;;
    esac
    cat > "$work/h" <<EOF
Source: mCRL2 (https://github.com/mCRL2org/mCRL2), examples/pbes/$f at commit $MCRL2_COMMIT
   (sha256 $sha).$lit
Answer at the initial instance: $exp (by reading the PBES; the source states none).
$LIC_BOOST
$CHANGES
EOF
    emit "$name" "examples/pbes/$f" "$exp" "$work/h" "$work/$f"
  done <<< "$files"
}

# ---------------------------------------------------------------- the PBES quotienting benchmarks
ATTR="Source: T. Neele, T.A.C. Willemse and J.F. Groote, \"Infinite-data PBES Quotienting with the mCRL2 toolset\",
   Zenodo, 2019, https://doi.org/10.5281/zenodo.3528142, pbes_quotienting_experiments.tar.gz (sha256
   $ZENODO_SHA256), the benchmarks of \"Solving Parameterised Boolean Equation Systems with Infinite
   Data Through Quotienting\", FACS 2018, LNCS 11222, pp. 216-236, https://doi.org/10.1007/978-3-030-02146-7_11, and
   \"Finding compact proofs for infinite-data parameterised Boolean equation systems\", Science of Computer
   Programming 188, 102389, 2020, https://doi.org/10.1016/j.scico.2019.102389.
Licence: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/"

# q_txt NAME DIR/FILE EXPECTED
q_txt() {
  local name=$1 f=$2 exp=$3
  { echo "$ATTR"
    echo "   File: $f."
    echo "Answer at the initial instance: $exp."
    echo "$CHANGES"; } > "$work/h"
  emit "$name" "$f" "$exp" "$work/h" "$work/a/$f"
}

# q_gen NAME DIR EXPECTED COMMANDS: run COMMANDS (a bash text, mCRL2 tools on PATH) in a copy of DIR; it must leave
# out.pbes, which pbespp prints.
# mCRL2's output is not always the same from run to run: on 2026-11-09 the traingate fairness PBES came out in
# one of three orders of its summands and quantified variables (in 28 fresh runs: 24, 2 and 2 times; the same
# equations).  So a pin may list several accepted sha256 for one name (one line each), and when an output is none of
# them the generation is repeated, up to GEN_TRIES times in all (default 8), before the difference is reported.
q_gen() {
  local name=$1 dir=$2 exp=$3 cmds=$4 try want
  if ! have_mcrl2; then printf '%s\t%s\n' "$name" "$dir" >> "$missing"; return; fi
  want=$( [ -f "$PINNED" ] && awk -F'\t' -v n="$name" '$1 == n { print $2 }' "$PINNED")
  for try in $(seq "${GEN_TRIES:-8}"); do
    q_gen1 "$name" "$dir" "$exp" "$cmds" || return
    [ -z "$want" ] && return
    printf '%s\n' "$want" | grep -qx "$(sha256sum < "$OUT/$name.hes" | cut -d' ' -f1)" && return
    [ "$try" -lt "${GEN_TRIES:-8}" ] && sed -i "/^$(printf '%s' "$name" | sed 's/[.]/[.]/g')\t/d" "$body"
  done
}
RUNSCRIPT_NOTE="the commands of the directory's run script that make this PBES"
# A name listed in script/fetch/muclp-<set>.versions (name <TAB> mCRL2 release <TAB> why) is made with that release's
# tools, found in $MCRL2_RELEASES/<release>/bin (the release's own pbespp prints it): a 2014-2021 specification or
# formula that later releases no longer type-check is generated with the release its artifact names.  Without that
# directory the name is listed as not generated (exit 4), like a name without mCRL2.
q_gen1() {
  local name=$1 dir=$2 exp=$3 cmds=$4 ver bin
  local d="$work/run_$name"
  ver=$( [ -f "script/fetch/muclp-$WHICH.versions" ] && awk -F'\t' -v n="$name" '$1 == n { print $2 }' "script/fetch/muclp-$WHICH.versions")
  bin=${MCRL2_BIN:-$(dirname "$(tool lps2pbes)")}
  if [ -n "$ver" ]; then
    bin=${MCRL2_RELEASES:-/nonexistent}/$ver/bin
    if [ ! -x "$bin/lps2pbes" ]; then printf '%s\t%s\n' "$name" "$dir (needs mCRL2 $ver in MCRL2_RELEASES)" >> "$missing"; return 1; fi
  fi
  rm -rf "$d"; cp -r "${QROOT:-$work/a}/$dir" "$d" || exit 1
  if ! ( cd "$d" && PATH="$bin:$PATH" ARCH="${QROOT:-$work/a}" timeout "${GEN_TIMEOUT:-600}" bash -c "set -e -o pipefail; $cmds" \
           > "$d/gen.log" 2>&1 ); then
    printf '%s\t%s\n' "$name" "mCRL2 failed: $(tail -c 300 "$d/gen.log" | tr '\n' ' ')" >> "$refused"
    return 1
  fi
  "$bin/pbespp" "$d/out.pbes" > "$d/out.txt" 2>> "$d/gen.log" ||
    { printf '%s\t%s\n' "$name" "pbespp failed" >> "$refused"; return 1; }
  { echo "$ATTR"
    echo "   Directory: $dir/."
    echo "Answer at the initial instance: $exp."
    echo "Generated with $("$bin/lps2pbes" --version 2>/dev/null | head -1 | sed 's/^lps2pbes //'), in the directory, by"
    printf '%s\n' "$cmds" | sed 's/^/     /'
    echo "   (${CMDNOTE:-$RUNSCRIPT_NOTE}), then pbespp out.pbes."
    echo "$CHANGES"; } > "$work/h"
  emit "$name" "$dir" "$exp" "$work/h" "$d/out.txt"
}

T1="Neele et al., SCP 2020, Table 1"
gen_quotienting() {
  fetch "$ZENODO_URL" "$work/a.tgz" "$ZENODO_SHA256"
  mkdir -p "$work/a" && tar -xzf "$work/a.tgz" -C "$work/a" || die "cannot unpack the archive"
  q_txt mccarthy.true mccarthy/mccarthy.true.txt "true ($T1, M(0, 10))"
  q_txt mccarthy.false mccarthy/mccarthy.false.txt "false ($T1, M(0, 9))"
  q_txt takeuchi.original takeuchi/takeuchi.original.txt "true (the same function and instance as takeuchi.true)"
  q_txt takeuchi.true takeuchi/takeuchi.true.txt "true ($T1, T(3, 2, 1, 3))"
  q_txt takeuchi.false takeuchi/takeuchi.false.txt "false ($T1, T(3, 2, 1, 2))"
  q_txt trading trading/trading.txt "true ($T1, \"infinite run possible\"; Xa(1, 1) in the FACS 2018 version)"
  q_gen foodpack.infinite_run food_distribution "not reported (the papers do not list this directory)" \
'mcrl22lps -fw simple_foodpack.mcrl2 foodpack.lps
lps2pbes -f infinite_run.mcf foodpack.lps | pbesinst -sfinite -f"*(*:Village)" | pbesrewr -pquantifier-finite > out.pbes'
  local p
  for p in no_deadlock mutual_exclusion request_must_eventually_enter; do
    case $p in
    no_deadlock) e="true ($T1)" ;;
    request_must_eventually_enter) e="false ($T1, \"request must serve\")" ;;
    *) e="not reported (the run script generates it; the papers do not list it)" ;;
    esac
    q_gen bakery.$p bakery "$e" \
"mcrl22lps -wf bakery.mcrl2 | lpsconstelm -st > bakery.lps
lps2pbes -f $p.mcf bakery.lps out.pbes"
  done
  q_gen bakery_simple.request_n_must_eventually_enter1 bakery/simple \
    "not reported (the papers do not list this directory)" \
'txt2lps bakery.mcrl2 bakery.lps
lps2pbes -f request_n_must_eventually_enter1.mcf bakery.lps | pbesconstelm -c | pbesparelm | pbesrewr > out.pbes'
  # The formulas no run script turns into a PBES (here and below) are made with the commands the directory's run
  # script uses for its other formulas.
  for p in request_must_eventually_enter1 get_at_least_number_circulating; do
    q_gen bakery_simple.$p bakery/simple "not reported (no run script makes it; made here with the commands of the directory's run script for its other formulas)" \
"txt2lps bakery.mcrl2 bakery.lps
lps2pbes -f $p.mcf bakery.lps | pbesconstelm -c | pbesparelm | pbesrewr > out.pbes"
  done
  for p in winning_impossible infinitely_often_put_ball disqualified_at_7.5 finish_score_12 win_with_5_points no_deadlock; do
    case $p in
    winning_impossible) e="false ($T1)" ;;
    infinitely_often_put_ball) e="true ($T1)" ;;
    no_deadlock) e="not reported (no run script makes it; made here with the commands of the directory's run script for its other formulas)" ;;
    *) e="not reported (the run script generates it; the papers do not list it)" ;;
    esac
    q_gen ball_game.$p ball_game "$e" \
"mcrl22lps -Twf ball_game.mcrl2 ball_game.lps
lps2pbes -f $p.mcf ball_game.lps out.pbes"
  done
  for p in go_at_20 fairness no_deadlock go_at_40 delay_5; do
    case $p in
    go_at_20) e="true ($T1, \"go(1) at time 20\")" ;;
    fairness) e="false ($T1)" ;;
    delay_5) e="not reported (no run script makes it; made here with the commands of the directory's run script for its other formulas)" ;;
    *) e="not reported (the run script generates it; the papers do not list it)" ;;
    esac
    q_gen traingate.$p traingate "$e" \
"mcrl22lps -Twf TrainGate.mcrl2 traingate.lps
lps2pbes -f $p.mcf traingate.lps out.pbes"
  done
  q_gen fischer3.no_deadlock fischer/3 "true ($T1, Fischer N = 3)" \
'txt2lps fischer.txt fischer.lps
lps2pbes -f no_deadlock.mcf fischer.lps out.pbes'
  for p in fairness fairness.finite; do
    case $p in
    fairness) e="false ($T1, Fischer N = 4, \"request must serve\")" ;;
    *) e="not reported (no run script makes it; made here with the commands of the directory's run script for its other formulas)" ;;
    esac
    q_gen fischer4.$p fischer/4 "$e" \
"mcrl22lps -T -nw fischer.mcrl2 fischer.lps
lps2pbes -f $p.mcf fischer.lps | pbesrewr -pquantifier-one-point | pbesinst -sfinite -f\"*(*:Enum4)\" | pbesrewr -psimplify | pbesconstelm -e | pbesparelm > out.pbes"
  done
  for p in property1 property2 property3; do
    case $p in
    property1) e="false ($T1, \"cache consistency\")" ;;
    property2) e="false ($T1, \"all writes finish\")" ;;
    property3) e="not reported (no run script makes it; made here with the commands of the directory's run script for its other formulas)" ;;
    esac
    q_gen hesselink.$p hesselink "$e" \
"mcrl22lps -nfw hes98_impl3.infinite.mcrl2 | lpssuminst -f | lpssumelm -c | lpsrewr > h.lps
lps2pbes -f $p.mcf h.lps out.pbes
for i in 's1_Reader:Enum7' 's2_Writer:Enum8' 'b_Reader:Bool' 'c_Reader:Bool'; do
  pbesinst -sfinite -f\"*(\$i)\" out.pbes o1.pbes
  pbesrewr -psimplify o1.pbes | pbesrewr -pquantifier-one-point | pbesrewr -pquantifier-inside | pbesrewr -psimplify | pbesconstelm -e | pbesparelm > out.pbes
done"
  done
  # infinitely_often_lost.mcf's own comment says it is meant for a cabp.mcrl2 changed to make losses visible; it is
  # made here from the archive's cabp.mcrl2 as it is
  for p in infinitely_often_receive_for_all_d infinitely_often_receive_d1 infinitely_often_lost; do
    case $p in
    infinitely_often_receive_for_all_d) e="true ($T1, \"receive infinitely often\")" ;;
    *) e="not reported (no run script makes it; made here with the commands of the directory's run script for its other formulas)" ;;
    esac
    q_gen cabp.$p cabp "$e" \
"mcrl22lps -nfwb cabp.mcrl2 | lpsparunfold -sFrame | lpsconstelm -st > cabp.lps
lps2pbes -f $p.mcf cabp.lps | pbesrewr -pquantifier-one-point | pbesinst -sfinite -f\"*(*:Bool)\" | pbesrewr -psimplify | pbesconstelm -e | pbesparelm | pbesrewr -pquantifier-inside > out.pbes"
  done
  for v in infinite finite; do
    case $v in
    infinite) e="true ($T1, \"ABP + buffer, branching bisimilar\")"; s="" ;;
    finite) e="true (branching bisimilar; the finite-data variant the run script also checks, not in the papers' tables)"; s=".finite" ;;
    esac
    q_gen abp_oneplacebuffer.$v abp_is_oneplacebuffer "$e" \
"mcrl22lps -nfwb abp$s.mcrl2 abp.lps
mcrl22lps -nfwb oneplace$s.mcrl2 oneplace.lps
lpsbisim2pbes -bbranching-bisim -n abp.lps oneplace.lps out.pbes
for i in 'bst_S:Bool' 'bst1_S:Bool' 'b_S:Bool' 'bst2_K:Bool' 'bst3_K:Bool' 'b_K:Bool' 'bst4_L:Bool' 'bst5_L:Bool' 'b_L:Bool' 'bst6_R:Bool' 'bst7_R:Bool' 'b_R:Bool' 'bst_X1:Bool'; do
  pbesinst -sfinite -f\"*(\$i)\" out.pbes o1.pbes
  pbesrewr -psimplify o1.pbes | pbesrewr -pquantifier-one-point | pbesconstelm -e | pbesparelm > out.pbes
done"
  done
}

# ---------------------------------------------------------------- mCRL2's regression tests (textual PBESs)
MCRL2_RAW="https://raw.githubusercontent.com/mCRL2org/mCRL2/$MCRL2_COMMIT"
gen_tests() {
  local p sha name
  while IFS=$'\t' read -r p sha; do
    case $p in '' | '#'*) continue ;; esac
    fetch "$MCRL2_RAW/$p" "$work/t.txt" "$sha"
    name=$(printf '%s' "${p#tests/regression/}" | sed 's|\.txt$||; s|/|_|g')
    cat > "$work/h" <<EOF
Source: mCRL2 (https://github.com/mCRL2org/mCRL2), $p at commit $MCRL2_COMMIT
   (sha256 $sha), an input of mCRL2's regression tests (tests/regression/regression_testing.py).
Answer at the initial instance: not stated (the test compares mCRL2's solvers with one another).
$LIC_BOOST
$CHANGES
EOF
    emit "$name" "$p" "not stated" "$work/h" "$work/t.txt"
  done < script/fetch/muclp-mcrl2-tests.sources
}

# ---------------------------------------------------------------- MERCorg/benchmarks-pbes (textual PBESs)
MERC_COMMIT=5aef4ece590ce8fb4f509637d12406bb8ad1ad7c
gen_merc() {
  local base="https://raw.githubusercontent.com/MERCorg/benchmarks-pbes/$MERC_COMMIT" p sha size name
  while IFS=$'\t' read -r p sha size; do
    case $p in '' | '#'*) continue ;; esac
    name=$(basename "$p" .pbes.txt)
    # the size is pinned with the sha256, so a text above the limit is not even fetched
    if [ "$TXT_LIMIT" -gt 0 ] && [ "$size" -gt "$TXT_LIMIT" ]; then
      printf '%s\t%s\n' "$name" "PBES text of $size bytes (TXT_LIMIT $TXT_LIMIT)" >> "$toolarge"; continue
    fi
    fetch "$base/$p" "$work/t.txt" "$sha"
    cat > "$work/h" <<EOF
Source: MERCorg/benchmarks-pbes (https://github.com/MERCorg/benchmarks-pbes), $p at commit
   $MERC_COMMIT (sha256 $sha), a PBES the repository's scripts/prepare.py made with mCRL2
   from a specification and a modal formula (most of them from mCRL2's examples/).
Answer at the initial instance: not stated (the repository's scripts/run.py times solvers only).
$LIC_BOOST_REPO
$CHANGES
EOF
    emit "$name" "$p" "not stated" "$work/h" "$work/t.txt"
  done < script/fetch/muclp-merc-pbes.sources
}

# ---------------------------------------------------------------- PBESs made by mCRL2 from a specification and a formula
# script/fetch/muclp-<set>.sources lists the archives (id, URL, sha256, kind tgz|zip, the attribution and licence as
# one line, and the path inside the archive of a licence text that must be reproduced in derived copies, or "-");
# script/fetch/muclp-<set>.pairs lists the PBESs
# (name, directory as <archive id>/<path>, the answer the source states or "not stated", and the mCRL2 commands,
# run in a copy of the directory, that leave out.pbes).  How the pairs were chosen is the pairs file's own comment.
gen_pairs() {
  local id url sha kind credit lic name dir exp cmds
  mkdir -p "$work/arch" || exit 1
  declare -gA CREDIT LICOF
  while IFS=$'\t' read -r id url sha kind credit lic; do
    case $id in '' | '#'*) continue ;; esac
    fetch "$url" "$work/arch/$id.$kind" "$sha"
    mkdir -p "$work/arch/$id" || exit 1
    case $kind in
    tgz) tar -xzf "$work/arch/$id.$kind" -C "$work/arch/$id" || die "cannot unpack $id" ;;
    zip) python3 -I -m zipfile -e "$work/arch/$id.$kind" "$work/arch/$id" || die "cannot unpack $id" ;;
    *) die "archive $id: unknown kind $kind" ;;
    esac
    rm -f "$work/arch/$id.$kind"
    CREDIT[$id]=$credit; LICOF[$id]=$lic
    if [ "$lic" != - ] && [ ! -f "$work/arch/$id/$lic" ]; then die "archive $id: no licence file $lic"; fi
  done < "script/fetch/muclp-$WHICH.sources"
  PAIRS_NOTE=$(sed -n 's/^#note: //p' "script/fetch/muclp-$WHICH.pairs" | head -1)
  while IFS=$'\t' read -r name dir exp cmds; do
    case $name in '' | '#'*) continue ;; esac
    id=${dir%%/*}
    if [ ! -d "$work/arch/$dir" ]; then
      printf '%s\t%s\n' "$name" "no directory $dir in the archive" >> "$refused"; continue
    fi
    ATTR="Source: ${CREDIT[$id]}"
    if [ "${LICOF[$id]}" != - ]; then
      ATTR="$ATTR
   The licence's text (${LICOF[$id]} of the archive), which it asks to be kept with derived copies:
$(sed 's/^/   /; s|[*]/|* /|g' "$work/arch/$id/${LICOF[$id]}")"
    fi
    QROOT="$work/arch" CMDNOTE="$PAIRS_NOTE" q_gen "$name" "$dir" "$exp" "$cmds"
  done < "script/fetch/muclp-$WHICH.pairs"
}

case $WHICH in
mcrl2-examples) gen_examples ;;
pbes-quotienting) gen_quotienting ;;
mcrl2-tests) gen_tests ;;
merc-pbes) gen_merc ;;
mcrl2-models) gen_pairs ;;
pbes-artifacts) gen_pairs ;;
esac

n=$(wc -l < "$body")
{ echo "# muCLP generated from $WHICH by script/gen_muclp_pbes.sh"
  echo "# regenerate: script/fetch_benchmarks.sh ${FETCH_ENTRY:-<the entry that runs script/gen_muclp_pbes.sh>}"
  echo "# name	source	expected	sha256_pbes_text	sha256_hes"
  cat "$body"; } > "$OUT/MANIFEST.tsv"
{ [ -s "$refused" ] && sed 's/^/# not translated or not generated: /' "$refused"
  [ -s "$toolarge" ] && sed 's/^/# too large: /' "$toolarge"; } >> "$OUT/MANIFEST.tsv"
echo "$OUT: $n muCLP files written"
# what this run made of each name: the output's sha256, or REFUSED (mCRL2 or the translator refused it) or TOOLARGE
# (a size limit); a pin may name the last two, so a set whose sources include inputs outside the translator's
# fragment is checked as a whole and exits 0 when everything is as pinned
results="$work/results"
{ cut -f1,5 "$body"; cut -f1 "$refused" | sed 's/$/\tREFUSED/'; cut -f1 "$toolarge" | sed 's/$/\tTOOLARGE/'; } |
  grep -v '^	' > "$results"
rc=0
if [ -s "$refused" ]; then
  echo "NOT TRANSLATED OR NOT GENERATED ($(wc -l < "$refused")):"; sed 's/^/  /' "$refused"; rc=5
fi
if [ -s "$toolarge" ]; then
  echo "TOO LARGE ($(wc -l < "$toolarge")):"; sed 's/^/  /' "$toolarge"
fi
if [ -s "$missing" ]; then
  echo "NOT GENERATED, no mCRL2 tools (MCRL2_BIN or PATH) ($(wc -l < "$missing")):"; sed 's/^/  /' "$missing"
  [ $rc -eq 0 ] && rc=4
fi
if [ -n "${PIN_WRITE:-}" ]; then
  { echo "# outputs of script/gen_muclp_pbes.sh $WHICH, pinned: name<TAB>sha256 of the .hes, or REFUSED or TOOLARGE"
    echo "# rewritten by a run with PIN_WRITE=<this file>; every regeneration compares its outputs with it"
    [ -n "${PIN_NOTE:-}" ] && echo "# note: $PIN_NOTE"
    sort "$results"; } > "$PIN_WRITE"
  echo "wrote the pin $PIN_WRITE ($n outputs, $(wc -l < "$results") names)"
fi
if [ -f "$PINNED" ]; then
  # a name may be pinned to several accepted values (one line each); an output not generated for want of mCRL2 is
  # reported above, not again as a difference
  diffs=$(pin_diffs "$missing" "$results")
  if [ -n "$diffs" ]; then
    echo "DIFFERS FROM THE PIN $PINNED ($(printf '%s\n' "$diffs" | wc -l) files; name, pinned, this run):"
    printf '%s\n' "$diffs" | sed 's/^/  /'
    exit 3
  fi
  echo "every output matches the pin $PINNED"
  # every refusal and every size exclusion was pinned, so they are the set's known shape, not a failure
  [ $rc -eq 5 ] && rc=0
fi
exit $rc
