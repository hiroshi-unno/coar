#!/bin/bash
# Translate the C programs of termCOMP's C category (the TPDB submodule benchmarks/upstream/term-comp, directory C/) into T2
# transition systems with CoAR's own Athena route, in a Docker image built from this repository.
#
#   script/gen_termcomp_t2.sh [OUT]   generate into OUT (default benchmarks/LTS/termination/term-comp_llvm2lts, which is ignored);
#                                     script/fetch_benchmarks.sh termcomp-t2 runs this
#
# Needs Docker (the image is about 8 GB: run it on a machine where that may be built; where the root disk is small, a
# tmpfs as Docker's data root does), git, and the submodule benchmarks/upstream/term-comp checked out.  Run from the
# repository root of a full clone (the image is built from `git archive HEAD`).
#
# THE ROUTE, per program: main.exe -c <cfg> -p cterm <program>.c, cfg being
#   ["Athena", {"integers": ["Unbounded"], "regions": ["Unbounded_regions"], "hoist": ["Hoisted"],
#               "tail_recursion": ["Accumulated"], "control_flow": ["Simplified"], "work_dir": W}]
# which is the reading termCOMP's C category is run with (integers without a range, and a value from outside the
# program of its C type's range, as termCOMP's rules give it: llvm2lts's --mode int-bitwise --unbounded-nondet with
# Athena's nondet_range default Type_range; the rewriting's --unbounded-regions; llvm2lts's
# --hoist=yes; tail-call elimination also of `return n + f(x);` and `return n * f(x);`, exact with unbounded integers,
# llvm2lts's --tailcallelim-accumulator=yes; LLVM's simplifycfg before mem2reg, --simplifycfg=yes, which merges the
# empty block the rewriting's single return point leaves before a void function's return), on the llvm2lts route:
# the C-to-C rewriting Ptr2ArrFC on Frama-C, clang 19 to LLVM IR, llvm2lts to T2, LP64.  With work_dir set the intermediate files stay there, and the T2 file llvm2lts writes, <stem>.t2, is the output.
# The run is stopped as soon as that file is written (its size unchanged over half a second): what follows is MuVal
# solving it, which is not wanted here.  A run that ends without a T2 file is a refusal, whose reason is the
# `unknown:` (or `error:`) line it printed: a recursion other than a tail call (a T2 file is one transition system with
# no call stack), an operand llvm2lts cannot read, a call of a function without a body, a program outside the
# rewriting's fragment.  A run still without a T2 file after TIMEOUT seconds is stopped and recorded as a timeout.
#
# THE IMAGE is built from script/fetch/termcomp-t2.Dockerfile with a context holding `git archive HEAD` of the
# sources main.exe needs (CoAR.opam, dune, dune-project, main.ml, lib (the rewriting lib/Ptr2ArrFC and llvm2lts lib/llvm2lts among it), config),
# tagged coar_termcomp_t2:<commit>.  The tools are not pinned (the base image, Ubuntu's clang-19 and llvm-19-dev and
# opam's packages are whatever they are on the day): what is required is that the set says what produced it, so the
# manifest records each version.  IMAGE=<name> uses an image already built instead.
#
# THE MANIFEST, OUT/MANIFEST.tsv: '#' lines give the date, the CoAR commit and the git tree id of each archived source
# directory, the image id, the base image's digest, the Frama-C, clang, LLVM, OCaml-binding, OCaml and OS versions,
# the configuration and command, the timeout, the submodule commit and the counts; then one line per program:
#   source_path  status  reason  sha256_source  sha256_output  output
# (status written, refused, timeout or failed; reason '-' unless refused; sha256_output and output '-' when no T2
# file was written).  OUT/ASSUMPTIONS.tsv, written only when a run printed one, gives per program each `assumption:`
# line main.exe printed (a configuration with external_calls External_no_effect names every body-less function and
# declared-only variable it read so): such a T2 file means the program only under those assumptions.  Two runs in one image wrote the same files byte for byte: llvm2lts's output is a function of
# the program and the image, and holds no path or date.
#
# THE PIN, script/fetch/termcomp-t2.pinned (PINNED=...), tracked: one line per written T2 file,
#   source_path <TAB> sha256_output
# After generating, every program of this run whose output differs from the pin, is missing although pinned, or
# exists although not pinned is listed, and the script exits with status 3 (the files are still placed, and the
# manifest says which differ).  A pin is written from a run with PIN_WRITE=FILE; a new pin is a decision, taken
# when the image's tools or CoAR's translation change on purpose.  Programs outside this run (LIST=) are not compared.
#
# Settings: CFG_FIELDS (the configuration's fields other than work_dir, default the reading above), SUB (default benchmarks/upstream/term-comp), DIRS (directories of SUB to translate, default "C"), LIST (a file of
# source paths relative to SUB, to translate only those), JOBS (programs at a time, default 4), TIMEOUT (seconds per
# program, default 300), DOCKER_MEMORY (the container's memory limit, default 16g), KEEP_WORK=1 (keep the work
# directory, every run's files and logs included), IMAGE_PREFIX (the tag an image built here gets, default
# coar_termcomp_t2), TITLE and UPSTREAM (the manifest's first line and the submodule's URL; defaults termCOMP's).
# MIN_FREE_GB (the free space Docker's data root must have before an image is built, default 12).
# SOURCE_DESC (the manifest's line naming the programs' origin, for a SUB that is not itself a submodule checkout,
# where `git -C SUB rev-parse HEAD` would name the enclosing repository's commit).
# script/gen_fse2022_t2.sh and script/gen_cav2018term_t2.sh run this script on other corpora through SUB, DIRS, LIST,
# CFG_FIELDS, PINNED, TITLE, UPSTREAM and SOURCE_DESC.
#
# OUTPUT=muclp (default t2) writes muCLP problems instead, for script/gen_direct_muclp.sh: CFG_FIELDS must then name
# the direct route and the Printer as the nested solver ("route": ["Direct"], "solver": ["Filename",
# "./config/solver/printer.json"]), so that main.exe prints the muCLP problem the direct route would solve (one
# predicate per function for its termination and one for its return values, calls kept as calls, so recursion is not
# refused) and stops.  A run is not stopped early: its standard output, when it exits with status 0 and is not a bare
# answer line (a refusal prints MAYBE and the reason as an `unknown:` line on standard error), is the output
# <stem>.hes; the timeout applies to the whole run.
set -u
export LC_ALL=C   # one byte order for sort, join and the lists

OUT=${1:-benchmarks/LTS/termination/term-comp_llvm2lts}
SUB=${SUB:-benchmarks/upstream/term-comp}
DIRS=${DIRS:-C}
LIST=${LIST:-}
IMAGE=${IMAGE:-}
DOCKER=${DOCKER:-docker}
DOCKERFILE=${DOCKERFILE:-script/fetch/termcomp-t2.Dockerfile}
JOBS=${JOBS:-4}
TIMEOUT=${TIMEOUT:-300}
DOCKER_MEMORY=${DOCKER_MEMORY:-16g}
PINNED=${PINNED:-script/fetch/termcomp-t2.pinned}
SRC_PATHS="CoAR.opam dune dune-project main.ml lib config"
IMAGE_PREFIX=${IMAGE_PREFIX:-coar_termcomp_t2}
TITLE=${TITLE:-"termCOMP's C programs as T2 transition systems"}
UPSTREAM=${UPSTREAM:-https://github.com/TermCOMP/TPDB}
OUTPUT=${OUTPUT:-t2}
case $OUTPUT in t2) EXT=t2 ;; muclp) EXT=hes ;; *) echo "gen_termcomp_t2: OUTPUT is t2 or muclp" >&2; exit 2 ;; esac
# wrap_form is named, here and in every generator that passes its own fields, so that a generated corpus keeps the
# form its pins were written in when Athena's default form changes (the two forms mean the same).
CFG_FIELDS=${CFG_FIELDS:-'"integers": ["Unbounded"], "regions": ["Unbounded_regions"], "hoist": ["Hoisted"], "tail_recursion": ["Accumulated"], "control_flow": ["Simplified"], "wrap_form": ["Wrap_modulo"]'}
# A T2 file comes from the llvm2lts route, which is no longer Athena's default: name it unless the fields name a route.
if [ "${OUTPUT:-t2}" != muclp ] && ! printf '%s' "$CFG_FIELDS" | grep -q '"route"'; then
  CFG_FIELDS="\"route\": [\"Llvm2lts\"], $CFG_FIELDS"
fi

die() { echo "gen_termcomp_t2: $*" >&2; exit 1; }

# GEN_CHECK_ONLY=1 generates nothing (no Docker, git or SUB needed): it compares an OUT placed earlier (a copy from
# script/gen_cache.py, which script/fetch_benchmarks.sh checks this way before using it) with PINNED as a generation
# would -- the pin's lines for the programs OUT/MANIFEST.tsv lists (the run's own list) against every OUT/**/*.EXT by
# its content, keyed by its program (<stem>.EXT is the output of <stem>.c), so an altered, missing or extra output shows
# -- and exits 0 when they agree (or there is no pin), 3 when they differ, 1 when OUT has no MANIFEST.tsv.
if [ -n "${GEN_CHECK_ONLY:-}" ]; then
  [ -f "$OUT/MANIFEST.tsv" ] || die "$OUT/MANIFEST.tsv is missing: not an output of this script"
  if [ ! -f "$PINNED" ]; then echo "no pin $PINNED: nothing to check $OUT against"; exit 0; fi
  W=$(mktemp -d "${TMPDIR:-/tmp}/termcomp_t2_check.XXXXXX") || exit 1
  trap 'rm -rf "$W"' EXIT
  grep -v '^#' "$OUT/MANIFEST.tsv" | cut -f1 | sed '/^$/d' | LC_ALL=C sort -u > "$W/list"
  (cd "$OUT" && find . -type f -name "*.$EXT" | sed 's|^\./||') | while IFS= read -r o; do
    printf '%s\t%s\n' "${o%."$EXT"}.c" "$(sha256sum < "$OUT/$o" | cut -d' ' -f1)"
  done | LC_ALL=C sort > "$W/placed"
  diffs=$(join -t $'\t' -a1 -a2 -e - -o 0,1.2,2.2 \
            <(grep -v '^#' "$PINNED" | LC_ALL=C sort | join -t $'\t' - "$W/list") "$W/placed" | awk -F'\t' '$2 != $3')
  if [ -n "$diffs" ]; then
    echo "$OUT DIFFERS FROM THE PIN $PINNED ($(printf '%s\n' "$diffs" | wc -l) files; pinned, placed):"
    printf '%s\n' "$diffs" | awk -F'\t' '{ print "  " $1 "  " $2 "  " $3 }'
    exit 3
  fi
  echo "$OUT: every placed output matches the pin $PINNED ($(wc -l < "$W/placed") files)"
  exit 0
fi

for t in sha256sum git; do command -v $t >/dev/null || die "$t is needed"; done
$DOCKER version >/dev/null 2>&1 || die "Docker is needed (DOCKER='$DOCKER' does not answer)"
[ -f "$DOCKERFILE" ] || die "no $DOCKERFILE (run from the repository root)"
for d in $DIRS; do [ -d "$SUB/$d" ] || die "no $SUB/$d (is the submodule $SUB checked out?)"; done
[ -z "$LIST" ] || [ -f "$LIST" ] || die "no list $LIST"
if [ -d "$OUT" ] && [ -n "$(ls -A "$OUT" 2>/dev/null)" ]; then die "$OUT is not empty"; fi

W=$(mktemp -d "${TMPDIR:-/tmp}/termcomp_t2.XXXXXX") || exit 1
if [ -n "${KEEP_WORK:-}" ]; then echo "work directory: $W"; else trap 'rm -rf "$W"' EXIT; fi
mkdir -p "$W/in" "$W/out" || exit 1

commit=$(git rev-parse HEAD) || die "not in a git checkout"
trees=$(for p in $SRC_PATHS; do printf '%s=%s ' "$p" "$(git rev-parse "HEAD:$p" | cut -c1-12)"; done)
if [ -z "$IMAGE" ]; then
  [ -z "$(git status --porcelain --untracked-files=no -- $SRC_PATHS)" ] ||
    echo "note: the working tree differs from HEAD under $SRC_PATHS; the image is built from HEAD ($commit)"
  IMAGE="$IMAGE_PREFIX:$(git rev-parse --short=10 HEAD)"
  mkdir -p "$W/ctx/src" || exit 1
  git archive HEAD -- $SRC_PATHS | tar -x -C "$W/ctx/src" || die "cannot archive HEAD"
  cp "$W/ctx/src/CoAR.opam" "$W/ctx/CoAR.opam" && echo "$commit" > "$W/ctx/src/COAR_COMMIT" || exit 1
  # A full data root fails the build half an hour in, inside opam ("exit code: 40"), and the work directory with the
  # log is removed on exit (2026-11-08: a tmpfs data root with 8.7 GB free; the cause was only visible by re-running
  # the step).  So the free space is checked first, and a failed build's log is kept beside OUT.
  root=$($DOCKER info -f '{{.DockerRootDir}}' 2>/dev/null)
  free_gb=$(df -BG --output=avail "${root:-/var/lib/docker}" 2>/dev/null | tail -1 | tr -dc 0-9)
  if [ -n "$free_gb" ] && [ "$free_gb" -lt "${MIN_FREE_GB:-12}" ]; then
    die "Docker's data root ${root:-?} has ${free_gb} GB free; a build without a cache needs about 12 (MIN_FREE_GB=N overrides)"
  fi
  echo "building $IMAGE (about 35 minutes without a cache; the log is $W/build.log while it runs)"
  DOCKER_BUILDKIT=1 $DOCKER build --build-arg OPAMJOBS="$JOBS" -t "$IMAGE" -f "$DOCKERFILE" "$W/ctx" > "$W/build.log" 2>&1 ||
    { cp "$W/build.log" "$OUT.build.log" 2>/dev/null
      grep -E 'No space left|ERROR|Error' "$W/build.log" | tail -15 >&2; tail -30 "$W/build.log" >&2
      die "the image build failed (log kept as $OUT.build.log)"; }
fi
image_id=$($DOCKER image inspect -f '{{.Id}}' "$IMAGE") || die "no image $IMAGE"
# the base image's digest as the build resolved it (BuildKit's log names it), else as the local image records it
base_digest=$(grep -o 'ocaml/opam:ubuntu-24.04-ocaml-5.4@sha256:[0-9a-f]*' "$W/build.log" 2>/dev/null | head -1)
[ -n "$base_digest" ] || base_digest=$($DOCKER image inspect -f '{{join .RepoDigests " "}}' ocaml/opam:ubuntu-24.04-ocaml-5.4 2>/dev/null)
# neither, when BuildKit kept the base only in its cache and the log was not the one that pulled it (2026-11-08): ask
# the registry, which names the digest the tag points at now, not necessarily the one the build used
[ -n "$base_digest" ] || { d=$($DOCKER buildx imagetools inspect --format '{{json .Manifest.Digest}}' \
    ocaml/opam:ubuntu-24.04-ocaml-5.4 2>/dev/null | tr -d '"'); [ -n "$d" ] && base_digest="$d (the registry's at manifest time)"; }

# the programs, as paths relative to SUB
if [ -n "$LIST" ]; then grep -v '^#' "$LIST" | sed '/^$/d'
else for d in $DIRS; do (cd "$SUB" && find "$d" -name '*.c' -type f); done; fi | LC_ALL=C sort -u > "$W/list"
[ -s "$W/list" ] || die "no programs"
while read -r p; do
  [ -f "$SUB/$p" ] || die "missing $SUB/$p"
  mkdir -p "$W/in/$(dirname "$p")" && cp "$SUB/$p" "$W/in/$p" || exit 1
done < "$W/list"
chmod -R a+rwX "$W"

cat > "$W/run.sh" <<'EOF'
# Runs in the image as user opam, from CoAR's root (the configurations name nested files by relative path).
cd /home/opam/coar || exit 1
one() {
  p=$1; o=/w/out/${p%.c}; mkdir -p "$o/work"
  printf '["Athena", {%s, "work_dir": "%s"}]\n' "$CFG_FIELDS" "$o/work" > "$o/athena.json"
  if [ "$OUTPUT" = muclp ]; then
    # the printer: the run ends by itself once the problem is printed
    timeout -s KILL "$TIMEOUT" ./_build/default/main.exe -c "$o/athena.json" -p cterm "/w/in/$p" > "$o/stdout" 2> "$o/stderr"
    rc=$?
    if [ $rc -eq 0 ] && [ -s "$o/stdout" ] && ! head -1 "$o/stdout" | grep -qxE 'YES|NO|MAYBE|UNSAFE'; then
      cp "$o/stdout" "$o/out.hes"; status=written; reason=-
    elif [ $rc -eq 124 ] || [ $rc -eq 137 ]; then status=timeout; reason="no muCLP after ${TIMEOUT} s"
    else
      reason=$(grep -m1 -E '^(unknown|error):' "$o/stderr" | sed 's/^unknown: //' | tr '\t' ' ')
      if [ -n "$reason" ]; then status=refused; else status=failed; reason="exit status $rc, no reason printed"; fi
    fi
    printf '%s\t%s\t%s\n' "$p" "$status" "$reason" >> /w/status.tsv
    return
  fi
  setsid ./_build/default/main.exe -c "$o/athena.json" -p cterm "/w/in/$p" > "$o/stdout" 2> "$o/stderr" &
  pid=$!; start=$(date +%s); st=
  while kill -0 "$pid" 2>/dev/null; do
    t=$(ls "$o"/work/*.t2 2>/dev/null | head -1)
    if [ -n "$t" ]; then
      s=$(stat -c %s "$t"); sleep 0.5
      if [ "$s" -gt 0 ] && [ "$(stat -c %s "$t")" = "$s" ]; then st=stopped; break; fi
    fi
    [ $(( $(date +%s) - start )) -ge "$TIMEOUT" ] && { st=timeout; break; }
    sleep 0.2
  done
  if [ -n "$st" ]; then kill -TERM -- "-$pid" 2>/dev/null; sleep 2; kill -KILL -- "-$pid" 2>/dev/null; fi
  wait "$pid"; rc=$?
  t=$(ls "$o"/work/*.t2 2>/dev/null | head -1)
  if [ -n "$t" ]; then cp "$t" "$o/out.t2"; status=written; reason=-
  elif [ "$st" = timeout ]; then status=timeout; reason="no T2 file after ${TIMEOUT} s"
  else
    reason=$(grep -m1 -E '^(unknown|error):' "$o/stderr" | sed 's/^unknown: //' | tr '\t' ' ')
    if [ -n "$reason" ]; then status=refused; else status=failed; reason="exit status $rc, no reason printed"; fi
  fi
  printf '%s\t%s\t%s\n' "$p" "$status" "$reason" >> /w/status.tsv
  # an assumption the configuration made (external_calls External_no_effect): printed right after the T2 file is
  # written, so it is on stderr when the run is stopped
  [ "$status" = written ] && grep '^assumption: ' "$o/stderr" | sed "s|^assumption: |$p\t|" >> /w/assumptions.tsv
}
export -f one
: > /w/status.tsv; : > /w/assumptions.tsv
xargs -P "$JOBS" -I{} bash -c 'one "$1"' _ {} < /w/list
eval $(opam env)
{ printf 'coar_commit_in_image\t%s\n' "$(cat COAR_COMMIT 2>/dev/null)"
  printf 'frama_c\t%s\n' "$(frama-c -version 2>/dev/null | head -1)"
  printf 'clang\t%s\n' "$(clang-19 --version | head -1)"
  printf 'llvm\t%s\n' "$(llvm-config-19 --version)"
  printf 'ocaml_llvm_bindings\t%s\n' "$(opam list --installed -s --columns=name,version llvm 2>/dev/null | tr -s ' ' | tr '\n' ' ')"
  printf 'frama_c_opam\t%s\n' "$(opam list --installed -s --columns=version frama-c 2>/dev/null | tr '\n' ' ')"
  printf 'ocaml\t%s\n' "$(ocamlc -version)"
  printf 'os\t%s\n' "$(. /etc/os-release; echo "$PRETTY_NAME")"
} > /w/env.tsv
echo "translated $(wc -l < /w/status.tsv) programs"
EOF

echo "translating $(wc -l < "$W/list") programs in $IMAGE, $JOBS at a time, ${TIMEOUT}s each"
$DOCKER run --rm --memory="$DOCKER_MEMORY" --user opam -v "$W:/w" -e JOBS="$JOBS" -e TIMEOUT="$TIMEOUT" -e OUTPUT="$OUTPUT" \
  -e CFG_FIELDS="$CFG_FIELDS" "$IMAGE" bash /w/run.sh || die "the container failed"
[ "$(wc -l < "$W/status.tsv")" -eq "$(wc -l < "$W/list")" ] ||
  die "the translation stopped early: $(wc -l < "$W/status.tsv") of $(wc -l < "$W/list")"
env_of() { awk -F'\t' -v k="$1" '$1 == k { print $2 }' "$W/env.tsv"; }

mkdir -p "$OUT" || exit 1
body="$W/manifest_body.tsv"; : > "$body"
while read -r p; do
  IFS=$'\t' read -r _ st reason < <(awk -F'\t' -v p="$p" '$1 == p' "$W/status.tsv")
  ss=$(sha256sum < "$SUB/$p" | cut -d' ' -f1); so=-; o=-
  f="$W/out/${p%.c}/out.$EXT"
  if [ "$st" = written ]; then
    so=$(sha256sum < "$f" | cut -d' ' -f1); o="${p%.c}.$EXT"
    mkdir -p "$OUT/$(dirname "$o")" && cp "$f" "$OUT/$o" || die "cannot place $o"
  fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$p" "$st" "${reason:--}" "$ss" "$so" "$o" >> "$body"
done < "$W/list"

M="$OUT/MANIFEST.tsv"
{
  echo "# $TITLE, CoAR's Athena route (script/gen_termcomp_t2.sh)"
  echo "# date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# coar commit: $commit (image built from it: $(env_of coar_commit_in_image))"
  echo "# coar source trees: $trees"
  echo "# image: $IMAGE $image_id"
  echo "# base image: ocaml/opam:ubuntu-24.04-ocaml-5.4 ${base_digest:-digest unknown}"
  echo "# frama-c: $(env_of frama_c) (opam $(env_of frama_c_opam))"
  echo "# clang: $(env_of clang)"
  echo "# llvm: $(env_of llvm); OCaml bindings: $(env_of ocaml_llvm_bindings)"
  echo "# ocaml: $(env_of ocaml); os: $(env_of os); data model LP64"
  echo "# configuration: [\"Athena\", {$CFG_FIELDS, \"work_dir\": <dir>}]"
  if [ "$OUTPUT" = muclp ]; then
    echo "# command: main.exe -c <configuration> -p cterm <program>.c, its standard output (the printed muCLP) kept as <stem>.hes; ${TIMEOUT}s"
  else
    echo "# command: main.exe -c <configuration> -p cterm <program>.c, stopped once llvm2lts has written <dir>/<stem>.t2; ${TIMEOUT}s"
  fi
  echo "# submodule: ${SOURCE_DESC:-$SUB at $(git -C "$SUB" rev-parse HEAD 2>/dev/null || echo unknown)} ($UPSTREAM)"
  echo "# counts: $(cut -f2 "$body" | sort | uniq -c | awk '{printf "%s%s %s", (NR>1?", ":""), $2, $1}')"
  echo "# source_path	status	reason	sha256_source	sha256_output	output"
  cat "$body"
} > "$M"
if [ -s "$W/assumptions.tsv" ]; then
  { echo "# what a T2 file below holds only under (the configuration's assumptions about the program's library, as"
    echo "# main.exe printed them as 'assumption:' lines); MANIFEST.tsv has the configuration and the run"
    echo "# source_path	assumption"
    LC_ALL=C sort "$W/assumptions.tsv"; } > "$OUT/ASSUMPTIONS.tsv"
fi
echo "$OUT: $(grep -c $'\twritten\t' "$M") $EXT files placed; $(grep '^# counts' "$M" | cut -c3-)"

if [ -n "${PIN_WRITE:-}" ]; then
  { echo "# $EXT outputs of script/gen_termcomp_t2.sh, pinned: source_path<TAB>sha256 of the output"
    echo "# rewritten by a run with PIN_WRITE=<this file>; every regeneration compares its outputs with it"
    echo "# image $image_id, TIMEOUT=$TIMEOUT"
    echo "# $(sed -n 's/^# \(frama-c: .*\)/\1/p' "$M"); $(sed -n 's/^# \(clang: .*\)/\1/p' "$M"); $(sed -n 's/^# \(llvm: .*\)/\1/p' "$M")"
    awk -F'\t' '$5 != "-" { print $1 "\t" $5 }' "$body"; } > "$PIN_WRITE"
  echo "wrote the pin $PIN_WRITE ($(grep -vc '^#' "$PIN_WRITE") outputs)"
fi
if [ -f "$PINNED" ]; then
  diffs=$(join -t $'\t' -a1 -a2 -e - -o 0,1.2,2.2 \
            <(grep -v '^#' "$PINNED" | LC_ALL=C sort | join -t $'\t' - "$W/list") \
            <(awk -F'\t' '$5 != "-" { print $1 "\t" $5 }' "$body" | LC_ALL=C sort) | awk -F'\t' '$2 != $3')
  if [ -n "$diffs" ]; then
    echo "DIFFERS FROM THE PIN $PINNED ($(printf '%s\n' "$diffs" | wc -l) files; pinned, this run):"
    printf '%s\n' "$diffs" | awk -F'\t' '{ print "  " $1 "  " $2 "  " $3 }'
    exit 3
  fi
  echo "every output matches the pin $PINNED ($(grep -v '^#' "$PINNED" | LC_ALL=C sort | join -t $'\t' - "$W/list" | wc -l) files of this run)"
else
  echo "no pin at $PINNED: outputs not compared"
fi
