#!/bin/bash
# Regenerate SeaHorn's small-step CHC encoding of the LinearArbitrary C programs, beside the 2021 set of the same
# encoding that this repository tracked as benchmarks/CHC/LinearArbitrary (286 files, generator unrecorded; no
# SeaHorn image reproduces it).
#
# THE 2021 SET IS THE CHECK'S REFERENCE, AND IT IS NO LONGER IN THE TREE.  From 2026-11-03 only the files something
# cited remained, as benchmarks/CHC/LinearArbitrary_kept, and since 2026-11-08 none; all are in the history.  Every output is
# checked against z3's verdict on the 2021 file of its name.  With TRACKED unset those verdicts are read from
# script/fetch/linarb-regen.tracked2021.tsv (per file: name, sha256, and z3's answer in two 10 s runs, made from the
# last commit holding all 286, LINARB_2021_COMMIT), so a clone without the repository's history can run the check;
# TRACKED=DIR reads the 2021 files from a directory and asks z3 itself.
#
#   script/gen_linear_arbitrary_chc.sh [OUT]   generate into OUT (default benchmarks/CHC/LinearArbitrary_regen2026,
#                                              which is ignored); script/fetch_benchmarks.sh linarb-regen runs this
#
# Needs Docker (run it on a machine where a multi-GB image may be pulled), z3 on PATH (or Z3=...) and the
# submodule benchmarks/upstream/LinearArbitrary-SeaHorn checked out.  Run from the repository root.
#
# SOURCE.  The C programs are the test programs of github.com/GaloisInc/LinearArbitrary-SeaHorn, a CHC solver built
# on SeaHorn, which is the submodule.  script/fetch/linarb-regen.mapping maps each tracked
# file name to the upstream path(s) with the same basename; a name whose basename occurs in several directories
# (01.c is in three) is generated once per candidate path, so OUT mirrors the upstream tree and the mapping, not a
# guess, says which file stands for a tracked name.
#
# WHAT IS RUN, per program, in the image SeaHorn publishes (pinned by digest, IMAGE):
#   sea smt --step=small --horn-format=pure-smt2 $SEA_FLAGS [per-file flags] -o <p>.small.smt2 <p>
# with the per-file flags of FILE_FLAGS below (a 64-bit target for one program, -O0 for two whose property rests on a loop that never ends),
# the repository's include/seahorn/seahorn.h placed beside each program that includes "seahorn.h" by that
# bare name (THE UPSTREAM HEADER, below), and the programs of the COMPASS table read through
# script/fetch/linarb-regen-compass.pl (THE COMPASS FORM, below).  SEA_FLAGS defaults to --ignore-define-verifier-fns=true.  Without it, a program that *defines*
# __VERIFIER_assert (void __VERIFIER_assert(int c) { if (!c) __VERIFIER_error(); }) has its calls turned into
# SeaHorn's verifier.assert, which this small-step encoder does not encode: SeaHorn warns "no assertion was
# found" and writes a trivially satisfiable system, which is wrong for every unsafe program.  With the flag the
# defined function is compiled as ordinary code calling the undefined __VERIFIER_error, the error SeaHorn does
# encode.
#
# THE GENERATION-TIME PATCH.  Many programs take their nondeterminism from a one-line definition reading an
# uninitialised local, such as int unknown(){int x; return x;} -- undefined behaviour, which an optimiser may fold
# to a constant.  Every such definition, int NAME(PARAMS){int V; return V;} on one line, is replaced by the
# external declaration extern int NAME(PARAMS); before SeaHorn sees the file, so the value is a genuine unknown.
# The manifest records the sha256 of the upstream file and of the patched input.
#
# THE CHECKS, per output, after which only accepted files are placed in OUT:
#   failed                     SeaHorn exited non-zero (or by SEA_TIMEOUT) or wrote nothing
#   rejected-no-assertion      its log says "no assertion was found" (or "main function not found so program is
#                              trivially safe", the same outcome when main never returns): the property is gone
#   accepted-discharged        the same message for a program of the DISCHARGED table, whose assertion holds on
#                              every execution and was proved by SeaHorn's front end: the output is the
#                              trivially satisfiable system, which is the program's correct CHC, and is placed
#                              unless one of the two checks below rejects it
#   rejected-contradicts-label z3 (Z3_TIMEOUT s) decides it against the verdict in the program's name
#   rejected-contradicts-tracked  z3 decides it and the tracked file oppositely
#   accepted-literal-reading   the same, for a program of the LITERAL table, whose text reads differently from the
#                              program the tracked file encodes; a LITERAL program's output, whatever its accepted
#                              status, is placed as <path>.literal.small.smt2, the name saying that it is the text's own
#                              reading (the verdicts stay in the manifest as evidence, not as a label)
#   rejected-no-property       an output without the warning above and without the error relation verifier.error:
#                              no query, so trivially satisfiable whatever the program, and SeaHorn need not warn
#                              (09.c's verbatim UFO form was such an output, accepted and pinned until 2026-11-11)
#   accepted                   otherwise (including when z3 decides neither, or only one side)
# The label is read from the tracked name: unsafe, false-unreach-call or VeriMAP_false mean unsat (the error is
# reachable), safe, ok, true-unreach-call or VeriMAP_true mean sat; other names carry none.  A rejected
# contradiction is not proof that SeaHorn erred -- for a name with several candidate paths it can mean that this
# candidate is not the program the tracked file came from -- so it is reported, not shipped.
#
# THE MANIFEST, OUT/MANIFEST.tsv: '#' lines give the image and its digest, the SeaHorn version string, the
# command, the patch, the date, the submodule commit, the z3 version and the counts; then one line per candidate:
#   upstream_path  tracked_name  status  label  tracked_verdict  regen_verdict  sha256_upstream  sha256_input  sha256_output  output
# (verdicts sat, unsat or none; sha256_output is that of SeaHorn's output, placed or not, '-' when there is none;
# output is '-' when nothing was placed).  SeaHorn writes the temporary bitcode path into (set-info :original ...);
# it is replaced by the upstream path, which leaves the output a function of the input and the image: two runs
# wrote the same files byte for byte.
#
# THE PIN, script/fetch/linarb-regen.pinned (PINNED=...), tracked: one line per SeaHorn output of the pinned image,
#   upstream_path <TAB> sha256_output
# placed or rejected alike, so that it does not depend on z3's budget.  After generating, every candidate whose
# output differs from the pin, is missing although pinned, or exists although not pinned is reported, and the
# script exits with status 3 (the files are still placed, and the manifest says which differ).  A pin is written
# from a run's manifest with PIN_WRITE=FILE; a new pin is a decision, made only when the image or the inputs change
# on purpose.
set -u

OUT=${1:-benchmarks/CHC/LinearArbitrary_regen2026}
SUB=${SUB:-benchmarks/upstream/LinearArbitrary-SeaHorn}
TRACKED=${TRACKED:-}
TRACKED_VERDICTS=${TRACKED_VERDICTS:-script/fetch/linarb-regen.tracked2021.tsv}
TRACKED_DESC=$TRACKED
LINARB_2021_COMMIT=${LINARB_2021_COMMIT:-5f1b742f172e6cb29a10f87f32217e0b3fcfea79}
MAPPING=${MAPPING:-script/fetch/linarb-regen.mapping}
IMAGE=${IMAGE:-seahorn/seahorn-llvm14@sha256:aace262a5ee8c8bc6288e6fdf772792e1362e8d5fde3172906647e75f92bf5fb}
DOCKER=${DOCKER:-docker}
Z3=${Z3:-z3}
Z3_TIMEOUT=${Z3_TIMEOUT:-10}
SEA_TIMEOUT=${SEA_TIMEOUT:-120}
SEA_FLAGS=${SEA_FLAGS---ignore-define-verifier-fns=true}
JOBS=${JOBS:-2}
PINNED=${PINNED:-script/fetch/linarb-regen.pinned}
SED_PATCH='s/^([[:space:]]*)int[[:space:]]+([A-Za-z_][A-Za-z0-9_]*)[[:space:]]*(\([^)]*\))[[:space:]]*\{[[:space:]]*int[[:space:]]+([A-Za-z_][A-Za-z0-9_]*)[[:space:]]*;[[:space:]]*return[[:space:]]+\4[[:space:]]*;[[:space:]]*\}/\1extern int \2\3;/'

die() { echo "gen_linear_arbitrary_chc: $*" >&2; exit 1; }
for t in sha256sum timeout; do command -v $t >/dev/null || die "$t is needed"; done
$DOCKER version >/dev/null 2>&1 || die "Docker is needed (DOCKER='$DOCKER' does not answer)"
command -v "$Z3" >/dev/null || die "z3 is needed (Z3=$Z3)"
[ -f "$MAPPING" ] || die "no mapping $MAPPING (run from the repository root)"
[ -z "$TRACKED" ] || [ -d "$TRACKED" ] || die "no tracked set $TRACKED"
[ -f "$SUB/README.md" ] || die "the submodule $SUB is not checked out"
if [ -d "$OUT" ] && [ -n "$(ls -A "$OUT" 2>/dev/null)" ]; then die "$OUT is not empty"; fi

W=$(mktemp -d "${TMPDIR:-/tmp}/linarb_regen.XXXXXX") || exit 1
# KEEP_WORK=1 keeps the work directory (inputs, every output and SeaHorn's logs) for inspection.
if [ -n "${KEEP_WORK:-}" ]; then echo "work directory: $W"; else trap 'rm -rf "$W"' EXIT; fi
mkdir -p "$W/in" "$W/out" && chmod 777 "$W" "$W/in" "$W/out"
if [ -z "$TRACKED" ]; then
  # the 2021 files' verdicts as pinned, so that a clone without the repository's history can run the check
  [ -f "$TRACKED_VERDICTS" ] || die "no $TRACKED_VERDICTS (TRACKED=DIR reads the 2021 files themselves)"
  [ "$(grep -vc '^#' "$TRACKED_VERDICTS")" -eq 286 ] || die "$TRACKED_VERDICTS does not list 286 files"
  TRACKED_DESC="the verdicts of the 2021 set pinned in $TRACKED_VERDICTS (z3 $(grep -m1 '^# z3' "$TRACKED_VERDICTS" | sed 's/^# z3 *//'))"
fi

# candidate paths, each with its tracked name
grep -v '^#' "$MAPPING" | awk -F'\t' '$3 != "" && $3 != "-" { n = split($3, a, ";"); for (i = 1; i <= n; i++) print a[i] "\t" $1 }' \
  | LC_ALL=C sort -u > "$W/cands.tsv"
cut -f1 "$W/cands.tsv" > "$W/list"
echo "candidates: $(wc -l < "$W/list") upstream paths for $(cut -f2 "$W/cands.tsv" | sort -u | wc -l) tracked names"

# THE UPSTREAM HEADER.  play/neha-examples/ includes "seahorn.h" by its bare name, which is the repository's own
# include/seahorn/seahorn.h (__VERIFIER_error and __VERIFIER_assume declared, assume and sassert defined as
# macros over them); the directory has no copy and SeaHorn's include path has it only as seahorn/seahorn.h, so
# clang stops with "file not found".  For every candidate that includes "seahorn.h" and has no such file beside
# it, the repository's header is placed beside its input -- the file the include names, at the pinned commit.
# Programs that do not include it see no new file.
HEADER="$SUB/include/seahorn/seahorn.h"
[ -f "$HEADER" ] || die "no $HEADER (is the submodule at the pinned commit?)"
# THE COMPASS FORM.  Forty-one of play/neha-examples/ (every candidate there that does not include "seahorn.h") are
# written for the suite of Dillig et al.'s abduction-based invariant generator (OOPSLA 2013): a
# one-argument run-time static_assert, assume, main's parameters and uninitialised locals as unknown inputs, and
# in eight the UFO form "if (!(P)) return 42; UFO: goto UFO;", whose error is main reaching its return.  Clang
# rejects 27 of them, SeaHorn finds no property in 13, and for 09.c it wrote a system with no error relation at
# all, without a warning (refused now, below).  Each is fed to SeaHorn through
# script/fetch/linarb-regen-compass.pl, which writes those conventions out in SeaHorn's names, each reading the one
# the repository's own rewrites of 01.c, 13.c and 17.c (and the test/c/pie/hola/ copies) use; the script's header
# lists them.  It refuses any shape it does not know.
COMPASS_PL=${COMPASS_PL:-script/fetch/linarb-regen-compass.pl}
COMPASS=$(printf 'play/neha-examples/%s.c\n' 03 04 05 06 07 08 09 10 11 12 14 15 16 18 19 20 21 22 23 24 25 26 27 28 29 30 \
            31 32 33 35 36 37 38 39 40 41 42 43 44 45 46)
[ -f "$COMPASS_PL" ] || die "no $COMPASS_PL (run from the repository root)"
# THE DISCHARGED TABLE: programs whose assertion holds on every execution, so that SeaHorn's front end removes it
# and warns "no assertion was found".  Their output is the trivially satisfiable system, the right CHC for a safe
# program, and it is placed as accepted-discharged.  The warning is the same when the encoding loses a property
# (a program defining __VERIFIER_assert itself, without --ignore-define-verifier-fns=true), so a program is
# entered here only with the argument that its assertion holds, never because the warning appeared:
#   test/c/invgen/nested.c   k starts at 1 and only grows (k++ under k < n), so 1 <= k at the assertion
#   test/c/pie/hola/23.c     sum adds 0, 1, ..., n-1 (i from 0, over integers), so sum >= 0
#   test/c/pie/hola/27.c     k starts at 1 and only grows, so 1 <= k inside the loops
#   test/c/pie/hola/30.c     no input: c ends at 0 + 1 + ... + 999 = 499500 >= 0
#   test/c/pie/hola/39.c     glob3_dc starts at 0 and is incremented only while glob3_dc < MAXPATHLEN (pathend and
#                            buf offsets are 0), so 0 <= glob3_dc <= MAXPATHLEN < MAXPATHLEN + 1 at both assertions
#   test/demo/33.c           k starts at 1, w at 1, w only grows, k += w: k >= 1, so the error under k <= 0 is dead
#   test/mcmc/trex01.c       z starts at 1 and the loop before the assertion only doubles it: z >= 1
#   play/neha-examples/23.c  as hola/23.c: sum adds 0, 1, ..., n-1 under assume(n >= 0), so sum >= 0
#   play/neha-examples/27.c  as hola/27.c: k starts at 1 and only grows, so 1 <= k inside the loops
#   play/neha-examples/30.c  as hola/30.c: no input, c ends at 499500 >= 0
#   play/neha-examples/39.c  MAXPATHLEN is a global, so 0 (C), and main jumps to END at once; with any value the
#                            argument of hola/39.c holds as well
#   play/neha-examples/09.c  UFO form: k starts at 0 and only grows before the last loop, whose first iteration either
#                            returns under k < 0 (dead) or enters the UFO loop, so main never returns; SeaHorn says
#                            "main function not found so program is trivially safe"
DISCHARGED='play/neha-examples/09.c
play/neha-examples/23.c
play/neha-examples/27.c
play/neha-examples/30.c
play/neha-examples/39.c
test/c/invgen/nested.c
test/c/pie/hola/23.c
test/c/pie/hola/27.c
test/c/pie/hola/30.c
test/c/pie/hola/39.c
test/demo/33.c
test/mcmc/trex01.c'
# THE LITERAL TABLE: programs whose text, read exactly, is a different program from the one the tracked file of their
# name encodes, so that the tracked-file check rejects a correct output:
#   play/neha-examples/03.c  its UFO line is "if (! 1<=i) return 42;", which C parses as (!1) <= i, that is 0 <= i, and
#                            the UFO form sits inside the innermost loop, so main also returns when a loop is skipped:
#                            unsafe as written; the tracked 03.c encodes hola/03.c's sassert(1<=i), which holds
#   play/neha-examples/13.c  upstream's own rewrite (2016) draws the branch afresh in every iteration (nd1()) where
#                            hola/13.c fixes it once before the loop (flag): one +4 and one +2 iteration give j = 8,
#                            k = 1, so j == 2*k+2 fails; the tracked 13.c encodes hola/13.c, which is safe
LITERAL='play/neha-examples/03.c
play/neha-examples/13.c'
# PER-FILE FLAGS, each a reading the program itself requires:
#   test/dagger/p1-ok2.c  -m64 (sea's -m 64): it declares "typedef unsigned long size_t", which conflicts with the
#                         size_t of SeaHorn's default 32-bit target (unsigned int) and is the LP64 one;
#                         under the default the program does not compile at all.
#   test/demo/g2.c        -O0: its property rests on a side-effect-free loop that never ends, which C11 (6.8.5p6) lets
#   test/demo/38.c        an optimiser assume to terminate.  g2.c's assume is "while (!v);": optimised, it becomes an
#                         llvm.assume, which the small-step encoder does not encode, so the assumptions are lost; in
#                         38.c the second loop never ends when i != j, and optimised away it lets the assertion be
#                         reached with i != j.  Either way the output is unsat for a program whose every terminating
#                         run is safe; at -O0 the loops stay and the output is sat (z3, both).
FILE_FLAGS='test/dagger/p1-ok2.c	-m64
test/demo/g2.c	-O0
test/demo/38.c	-O0'
printf '%s\n' "$FILE_FLAGS" > "$W/flags.tsv"
headers=0; compass=0
while IFS=$'\t' read -r p _; do
  [ -f "$SUB/$p" ] || die "missing upstream file $SUB/$p (is the submodule at the pinned commit?)"
  mkdir -p "$W/in/$(dirname "$p")" "$W/out/$(dirname "$p")"
  if printf '%s\n' "$COMPASS" | grep -qxF "$p"; then
    perl "$COMPASS_PL" < "$SUB/$p" | sed -E "$SED_PATCH" > "$W/in/$p"
    [ "${PIPESTATUS[0]}" -eq 0 ] || die "$COMPASS_PL cannot translate $p"
    compass=$((compass + 1))
  else
    sed -E "$SED_PATCH" "$SUB/$p" > "$W/in/$p"
  fi
  if grep -Eq '^[[:space:]]*#[[:space:]]*include[[:space:]]*"seahorn\.h"' "$SUB/$p" \
     && [ ! -e "$SUB/$(dirname "$p")/seahorn.h" ] && [ ! -e "$W/in/$(dirname "$p")/seahorn.h" ]; then
    cp "$HEADER" "$W/in/$(dirname "$p")/seahorn.h" && headers=$((headers + 1))
  fi
done < "$W/cands.tsv"
chmod -R a+rwX "$W/in" "$W/out"

echo "pulling $IMAGE"
$DOCKER pull -q "$IMAGE" >/dev/null || die "cannot pull $IMAGE"
created=$($DOCKER inspect --format '{{.Created}}' "$IMAGE")
seaver=$($DOCKER run --rm "$IMAGE" sh -c 'echo "int main(){return 0;}" > /tmp/v.c && cd /tmp && sea smt --step=small --horn-format=pure-smt2 -o v.smt2 v.c >/dev/null 2>&1; sed -n "s/.*:authors \"\(.*\)\").*/\1/p" v.smt2')

echo "running SeaHorn on $(wc -l < "$W/list") programs"
$DOCKER run --rm -v "$W:/w" -e SEA_FLAGS="$SEA_FLAGS" -e SEA_TIMEOUT="$SEA_TIMEOUT" "$IMAGE" sh -c '
  while read p; do
    d=$(dirname "$p"); b=$(basename "$p")
    x=$(awk -F"\t" -v p="$p" "\$1 == p { print \$2 }" /w/flags.tsv)
    (cd "/w/in/$d" && timeout "$SEA_TIMEOUT" sea smt --step=small --horn-format=pure-smt2 $SEA_FLAGS $x \
       -o "/w/out/$p.small.smt2" "$b" > "/w/out/$p.log" 2>&1)
    printf "%s\t%s\n" "$p" "$?"
  done < /w/list' > "$W/rc.tsv"
[ "$(wc -l < "$W/rc.tsv")" -eq "$(wc -l < "$W/list")" ] || die "SeaHorn's loop stopped early: $(wc -l < "$W/rc.tsv") of $(wc -l < "$W/list")"

# the temporary bitcode path SeaHorn records becomes the upstream path
while IFS=$'\t' read -r p rc; do
  f="$W/out/$p.small.smt2"
  [ -s "$f" ] && sed -i "s|^(set-info :original \".*\")\$|(set-info :original \"$p\")|" "$f"
done < "$W/rc.tsv"

# z3 verdicts: the tracked files and the outputs
z3v() { local r; r=$(timeout "$Z3_TIMEOUT" "$Z3" "$1" 2>/dev/null | head -1); case $r in sat|unsat) echo "$r" ;; *) echo none ;; esac; }
export -f z3v; export Z3 Z3_TIMEOUT
echo "checking with $("$Z3" --version), ${Z3_TIMEOUT}s per file, $JOBS at a time"
if [ -n "$TRACKED" ]; then
  cut -f2 "$W/cands.tsv" | LC_ALL=C sort -u | xargs -P "$JOBS" -I{} bash -c 'printf "%s\t%s\n" "{}" "$(z3v "'"$TRACKED"'/{}")"' > "$W/tracked.tsv"
else
  # a verdict counts only where both pinned runs agreed
  grep -v '^#' "$TRACKED_VERDICTS" | awk -F'\t' '{ print $1 "\t" ($3 == $4 ? $3 : "none") }' > "$W/tracked.tsv"
fi
awk -F'\t' '$2 == 0 { print $1 }' "$W/rc.tsv" | while read -r p; do [ -s "$W/out/$p.small.smt2" ] && echo "$p"; done \
  | xargs -P "$JOBS" -I{} bash -c 'printf "%s\t%s\n" "{}" "$(z3v "'"$W"'/out/{}.small.smt2")"' > "$W/regen.tsv"

label_of() {
  case $1 in
  *unsafe* | *false-unreach-call* | *VeriMAP_false*) echo unsat ;;
  *true-unreach-call* | *VeriMAP_true* | *_safe.* | *-safe.* | *_ok.* | *-ok.* | *-ok[0-9].*) echo sat ;;
  *) echo none ;;
  esac
}

mkdir -p "$OUT" || exit 1
M="$OUT/MANIFEST.tsv"
body="$W/manifest_body.tsv"
: > "$body"
while IFS=$'\t' read -r p name; do
  rc=$(awk -F'\t' -v p="$p" '$1 == p { print $2 }' "$W/rc.tsv")
  lab=$(label_of "$name")
  tv=$(awk -F'\t' -v n="$name" '$1 == n { print $2 }' "$W/tracked.tsv")
  rv=$(awk -F'\t' -v p="$p" '$1 == p { print $2 }' "$W/regen.tsv"); rv=${rv:-none}
  f="$W/out/$p.small.smt2"
  lit=; printf '%s\n' "$LITERAL" | grep -qxF "$p" && lit=1
  if [ "$rc" != 0 ] || [ ! -s "$f" ]; then st=failed
  else
    na=; grep -Eq 'no assertion was found|main function not found so program is trivially safe' "$W/out/$p.log" && na=1
    dis=; printf '%s\n' "$DISCHARGED" | grep -qxF "$p" && dis=1
    if [ -n "$na" ] && [ -z "$dis" ]; then st=rejected-no-assertion
    elif [ -z "$na" ] && ! grep -q 'verifier\.error' "$f"; then st=rejected-no-property
      echo "WARNING: $p: SeaHorn's output has no verifier.error relation (no property); not placed" >&2
    elif [ "$lab" != none ] && [ "$rv" != none ] && [ "$rv" != "$lab" ]; then st=rejected-contradicts-label
    elif [ "$tv" != none ] && [ "$rv" != none ] && [ "$rv" != "$tv" ]; then
      if [ -n "$lit" ]; then st=accepted-literal-reading; else st=rejected-contradicts-tracked; fi
    elif [ -n "$na" ]; then st=accepted-discharged
    else st=accepted; fi
  fi
  su=$(sha256sum < "$SUB/$p" | cut -d' ' -f1)
  si=$(sha256sum < "$W/in/$p" | cut -d' ' -f1)
  so=-; o=-
  [ -s "$f" ] && so=$(sha256sum < "$f" | cut -d' ' -f1)
  if [ $st = accepted ] || [ $st = accepted-discharged ] || [ $st = accepted-literal-reading ]; then
    o="$p.small.smt2"; [ -n "$lit" ] && o="$p.literal.small.smt2"
    mkdir -p "$OUT/$(dirname "$p")" && cp "$f" "$OUT/$o" || die "cannot place $o"
  fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$p" "$name" "$st" "$lab" "$tv" "$rv" "$su" "$si" "$so" "$o" >> "$body"
done < "$W/cands.tsv"

{
  echo "# LinearArbitrary C programs regenerated as SeaHorn small-step CHC (script/gen_linear_arbitrary_chc.sh)"
  echo "# date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# image: $IMAGE"
  echo "# image created: $created"
  echo "# seahorn: ${seaver:-unknown}"
  echo "# command: sea smt --step=small --horn-format=pure-smt2 $SEA_FLAGS -o <path>.small.smt2 <path>   (timeout ${SEA_TIMEOUT}s, run in the program's directory)"
  echo "# patch: sed -E '$SED_PATCH'"
  echo "# header: $HEADER (sha256 $(sha256sum < "$HEADER" | cut -d' ' -f1)) copied into the $headers directories whose programs include \"seahorn.h\" by that name"
  echo "# per-file flags: $(printf '%s' "$FILE_FLAGS" | tr '\t\n' ' ;')"
  echo "# compass form: the $compass programs of the COMPASS table read through $COMPASS_PL (sha256 $(sha256sum < "$COMPASS_PL" | cut -d' ' -f1))"
  echo "# discharged: $(printf '%s' "$DISCHARGED" | tr '\n' ' ')(accepted-discharged when SeaHorn says no assertion was found)"
  echo "# literal: $(printf '%s' "$LITERAL" | tr '\n' ' ')(accepted-literal-reading, placed as <path>.literal.small.smt2, when only the tracked file contradicts)"
  echo "# submodule: $SUB at $(git -C "$SUB" rev-parse HEAD 2>/dev/null || echo unknown) (https://github.com/GaloisInc/LinearArbitrary-SeaHorn)"
  echo "# check: $("$Z3" --version), ${Z3_TIMEOUT}s per file, against $TRACKED_DESC and the label in the tracked name"
  echo "# counts: $(cut -f3 "$body" | sort | uniq -c | awk '{printf "%s%s %s", (NR>1?", ":""), $2, $1}')"
  echo "# upstream_path	tracked_name	status	label	tracked_verdict	regen_verdict	sha256_upstream	sha256_input	sha256_output	output"
  cat "$body"
} > "$M"
echo "$OUT: $(grep -c -E $'\taccepted(-discharged|-literal-reading)?\t' "$M") files placed; $(grep '^# counts' "$M" | cut -c3-)"

if [ -n "${PIN_WRITE:-}" ]; then
  { echo "# SeaHorn outputs of script/gen_linear_arbitrary_chc.sh, pinned: upstream_path<TAB>sha256 of the output"
    echo "# rewritten by a run with PIN_WRITE=<this file>; every regeneration compares its outputs with it"
    echo "# image $IMAGE, SEA_FLAGS=$SEA_FLAGS"
    awk -F'\t' '$9 != "-" { print $1 "\t" $9 }' "$body"; } > "$PIN_WRITE"
  echo "wrote the pin $PIN_WRITE ($(grep -vc '^#' "$PIN_WRITE") outputs)"
fi
if [ -f "$PINNED" ]; then
  diffs=$(join -t $'\t' -a1 -a2 -e - -o 0,1.2,2.2 \
            <(grep -v '^#' "$PINNED" | LC_ALL=C sort) \
            <(awk -F'\t' '$9 != "-" { print $1 "\t" $9 }' "$body" | LC_ALL=C sort) | awk -F'\t' '$2 != $3')
  if [ -n "$diffs" ]; then
    echo "DIFFERS FROM THE PIN $PINNED ($(printf '%s\n' "$diffs" | wc -l) files; pinned, this run):"
    printf '%s\n' "$diffs" | awk -F'\t' '{ print "  " $1 "  " $2 "  " $3 }'
    exit 3
  fi
  echo "every output matches the pin $PINNED ($(grep -vc '^#' "$PINNED") files)"
else
  echo "no pin at $PINNED: outputs not compared"
fi
