#! /bin/bash
# Wrapper for invoking MuVal for (non-)termination verification in accordance with the method specified for termCOMP 2025

set -euo pipefail

DEBUG_MODE=false

debug_log() {
    if $DEBUG_MODE; then
        echo "[DEBUG] $*" >&2
    fi
}

CALLED_CWD=$(/usr/bin/realpath "$(pwd)")
COAR_ROOT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
CONFIG_DIR="${COAR_ROOT_DIR}/config"

COAR_BIN_PATH="${COAR_ROOT_DIR}/bin"
LLVM_BIN_PATH="${COAR_ROOT_DIR}/bin/llvm-3.6.2/bin"
DG_BIN_PATH="${COAR_ROOT_DIR}/bin/dg/tools"

export PATH="${DG_BIN_PATH}:${LLVM_BIN_PATH}:${COAR_BIN_PATH}:${PATH}"

COAR_LD_LIBRARY_PATH="${COAR_ROOT_DIR}/lib/dg:${COAR_ROOT_DIR}/lib/apron:${COAR_ROOT_DIR}/lib/deps"

run_with_coar_lib() {
    env LD_LIBRARY_PATH="$COAR_LD_LIBRARY_PATH" "$@"
}

run_coar() {
    run_with_coar_lib "${COAR_ROOT_DIR}/bin/coar" "$@"
}

# The llvm2lts frontend: clang 19.1.7 from the LLVM release, always called by
# its full path (LLVM 3.6.2's bin, first on PATH, has a bare `clang`).
CLANG19="${COAR_ROOT_DIR}/bin/llvm-19.1.7/bin/clang-19"
LLVM2LTS="${COAR_ROOT_DIR}/bin/llvm2lts"
# With --ptr2arr=fc, coar runs the whole route itself (an Athena configuration, -p cterm/csafe):
# the new Ptr2Arr (lib/Ptr2ArrFC, on Frama-C, linked into coar), clang 19, llvm2lts or the
# direct frontend, MuVal.  It finds Frama-C's share directory (machine descriptions, its libc)
# where the archive carries it.
FRAMAC_SITE_SHARE="${FRAMAC_SITE_SHARE:-${COAR_ROOT_DIR}/share/frama-c}"
# The witness composer of the direct frontend (lib/athenaWitness), which reads the new Ptr2Arr's
# record; ATHENA_WITNESS overrides its place.
ATHENA_WITNESS="${ATHENA_WITNESS:-${COAR_ROOT_DIR}/bin/athena-witness}"

category=""
timeout=""
property_file=""
working_dir=""
witness_output=false
# The frontend and the C-to-C step: unless given, chosen per property once it is known (below):
# termination and unreach-call go through llvm2lts and the new Ptr2Arr, the other properties
# through llvm2kittel and the current Ptr2Arr.
frontend=""
ptr2arr=""
data_model="LP64"
int_reading="mathematical"
# Where the direct frontend takes a witness's loop invariants (YES) or violating path (NO) from:
# none (only the lines CoAR prints after its verdict, which it does once the verdict's backend,
# MuVal, returns its evidence), or pcsat (also, when those lines are absent, a second run of CoAR
# with PCSat after a YES or a NO on an unreach-call task; the verdict stays MuVal's).
witness_invariants="none"
args_to_coar=()
while (( $# > 0 )); do
    case $1 in
    --name )
        echo "MuVal"
        exit
        ;;
    --version )
        run_coar --version
        exit
        ;;
    --timeout=* )
        export timeout="${1#--timeout=}"
        shift
        ;;
    --category=* )
        category="${1#--category=}"
        shift
        ;;
    --property )
        property_file="$2"
        shift 2
        ;;
    --property=* )
        property_file="${1#--property=}"
        shift
        ;;
    --working-dir=* )
        working_dir="${1#--working-dir=}"
        working_dir=$(/usr/bin/realpath "$working_dir")
        shift
        ;;
    --debug-mode )
        DEBUG_MODE=true
        shift
        ;;
    --frontend=* )
        # llvm2kittel, llvm2lts or direct, for the categories C, C_Mod, C_BV (default: by the property)
        frontend="${1#--frontend=}"
        shift
        ;;
    --ptr2arr=* )
        # old or fc (default with llvm2lts), the C-to-C step of the llvm2lts frontend: the current Ptr2Arr
        # (for C_Mod with SemanticAugmentor), or the new Ptr2Arr on Frama-C (for C_Mod with its
        # --wrap-integers, which llvm2lts reads in Int mode)
        ptr2arr="${1#--ptr2arr=}"
        shift
        ;;
    --data-model=* )
        # ILP32 or LP64 (default): the task's data model, for the llvm2lts and direct frontends
        data_model="${1#--data-model=}"
        shift
        ;;
    --int-reading=* )
        # mathematical (default) or unbounded: how the direct frontend reads the integers of the
        # category C (TermComp); unbounded takes a signed value as an unbounded integer and bounds
        # only the nondets of at most 16 bits, as CoAR's C frontend does
        int_reading="${1#--int-reading=}"
        shift
        ;;
    --witness )
        witness_output=true
        shift
        ;;
    --witness-invariants=* )
        # none (default) or pcsat, for the direct frontend's correctness witnesses
        witness_invariants="${1#--witness-invariants=}"
        case $witness_invariants in
            none | pcsat ) ;;
            * ) echo "error: unknown --witness-invariants: $witness_invariants (expected none or pcsat)" >&2; exit 2 ;;
        esac
        shift
        ;;
    --* )
        echo "error: unrecognized option: $1" >&2
        exit 2
        ;;
    *)
        args_to_coar+=("$1")
        shift
        ;;
    esac
done

# Convert property file path to absolute path if specified (before cd)
if [[ -n "$property_file" ]]; then
    if [[ -f "$property_file" ]]; then
        property_file=$(/usr/bin/realpath "$property_file")
    fi
fi

# Find source file and convert to absolute path (before cd)
src=""
for a in ${args_to_coar[@]+"${args_to_coar[@]}"}; do
  case "$a" in
    *.c|*.i|*.ari)
      if [[ -f "$a" ]]; then
        src=$(/usr/bin/realpath -- "$a") || {
            echo "error: realpath failed for input: <$a>" >&2
            exit 2
        }
      else
        src="$a"  # Keep as is, will be checked later
      fi
      ;;
  esac
done

# Now change to working directory
if [[ -z "$working_dir" ]]; then
    working_dir="$COAR_ROOT_DIR"
fi
cd $working_dir

# Determine category from property file if not explicitly specified
if [[ -z "$category" && -n "$property_file" ]]; then
    case "$property_file" in
        *termination.prp|*termination*)
            category="C"
            ;;
        *unreach-call.prp|*unreach-call*|*reach-safety*|*reachsafety*)
            category="C"
            ;;
        *valid-memsafety.prp|*memsafety*|*memory-safety*)
            category="C_Safe"
            ;;
        *no-overflow.prp|*overflow*)
            category="C"
            ;;
        *)
            # Try to read property file content
            if [[ -f "$property_file" ]]; then
                if grep -q "LTL(F end)" "$property_file" 2>/dev/null; then
                    category="C"
                elif grep -q "reach_error\|__VERIFIER_error" "$property_file" 2>/dev/null; then
                    category="C"
                elif grep -q "valid-free\|valid-deref\|valid-memtrack" "$property_file" 2>/dev/null; then
                    category="C_Safe"
                fi
            fi
            ;;
    esac
fi

# Check if source file was found and exists
if [[ -z "$src" ]]; then
  echo "no .c, .i, or .ari input found" >&2
  exit 2
fi

if [[ ! -f "$src" ]]; then
  echo "error: input file not found: $src" >&2
  exit 2
fi

# Writes the witness for a C task, when asked for, from CoAR's answer.
write_witness() {
    local result=$1 witness_type="" witness_version="" witness_filename=""
    case "$result" in
        "YES")
            witness_type="correctness"
            witness_version="2.1"
            witness_filename="witness.yml"
            ;;
        "NO")
            witness_type="violation"
            witness_version="1.0"
            witness_filename="witness.graphml"
            ;;
        *) return 0 ;;
    esac
    if $witness_output; then
        if [ ! -f "$property_file" ]; then
            echo "error: file ${property_file} not found! .prp file is required to generate witness." >&2
        fi
        cd "$CALLED_CWD"
        [ -e "$witness_filename" ] && chmod a+rw "$witness_filename"
        witness_composor --verifier-version "$(run_coar --version)" --witness-type "$witness_type" --witness-version "$witness_version" -o "$witness_filename" "$property_file" "$src"
    fi
}

# The C-to-C step of the llvm2lts and direct frontends with --ptr2arr=old, run
# in the working directory on $src: the current Ptr2Arr, for C_Mod also
# SemanticAugmentor.  Sets the caller's c_file from its base_name and category.
c_to_c_step() {
    debug_log "invoke Ptr2Arr"
    [ -e "${base_name}_PointsToSets.txt" ] && chmod a+rw "${base_name}_PointsToSets.txt"
    [ -e "${base_name}_Metadata_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_Metadata_Ptr2Arr.txt"
    [ -e "${base_name}_AllocatedMemory_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_AllocatedMemory_Ptr2Arr.txt"
    [ -e "${base_name}_Ptr2Arr.c" ] && chmod a+rw "${base_name}_Ptr2Arr.c"
    # Called as an `if` condition, where `set -e` does not apply: a failing step stops the
    # script with its status, as it did before this step was a function.
    run_with_coar_lib Ptr2Arr "$src" || exit $?
    c_file="${base_name}_Ptr2Arr.c"
    if [[ $category == C_Mod ]]; then
        [ -e "${base_name}_Ptr2Arr_SemanticAugmentor.c" ] && chmod a+rw "${base_name}_Ptr2Arr_SemanticAugmentor.c"
        run_with_coar_lib SemanticAugmentor "${base_name}_Ptr2Arr.c" "${base_name}_Metadata_Ptr2Arr.txt" --mode=only-nobv || exit $?
        c_file="${base_name}_Ptr2Arr_SemanticAugmentor.c"
    fi
}

# Writes the witness of the direct frontend, when asked for, from CoAR's answer $1 (YES or NO), by
# athena-witness from the new Ptr2Arr's record, in format 2.1 for both results, with the lines in the
# file $2 when it is not empty: for a YES, the loop invariants and loop transition invariants they
# give; for a NO, the target of the violation after the loop-head visits they give. A result
# athena-witness gives no witness (its exit status 2) gets none.
write_witness_direct() {
    local result=$1 invariants_file=$2 witness_result invariant_opts=()
    $witness_output || return 0
    case "$result" in
        YES ) witness_result=true ;;
        NO ) witness_result=false ;;
        * ) return 0 ;;
    esac
    if [ ! -f "$property_file" ]; then
        echo "error: file ${property_file} not found! .prp file is required to generate witness." >&2
        return 0
    fi
    [[ -s "$invariants_file" ]] && invariant_opts=(--invariants "$invariants_file")
    local record="${working_dir}/${base_name}_Ptr2ArrFC.p2a.json"
    (
        cd "$CALLED_CWD"
        [ -e witness.yml ] && chmod a+rw witness.yml
        local rc=0
        run_with_coar_lib "$ATHENA_WITNESS" --input "$src" --record "$record" --property "$property_file" \
            --result "$witness_result" --data-model "$data_model" ${invariant_opts[@]+"${invariant_opts[@]}"} \
            --producer-version "$(run_coar --version)" -o witness.yml >&2 || rc=$?
        if (( rc == 1 )); then
            echo "error: athena-witness failed; no witness written" >&2
        fi
    )
}

# The witness lines of a YES or a NO ($3) of the direct frontend on an unreach-call task, by PCSat
# (--witness-invariants=pcsat): CoAR run again on the IR $1 with PCSat and the LLVM frontend's
# witness setting, for at most PCSAT_WITNESS_TIMEOUT seconds (default 60); when it gives the same
# verdict, the lines after it are written to the file $2: for a YES the loop invariants, for a NO
# the violating path. A NO is solved without PCSat's preprocessing, since a refutation the
# preprocessing finds by eliminating the predicates records no path. Anything else leaves $2
# empty, and the witness has no invariant or no path.
pcsat_witness_lines() {
    local ll=$1 out=$2 verdict=$3 reading solver
    : > "$out"
    # the LLVM frontend's configuration is the solver configuration's frontend.llvmfront:
    # modulo_witness.json for C_Mod, witness.json otherwise
    case $category in
        C_Mod ) reading=modulo_witness ;;
        * ) reading=witness ;;
    esac
    case $verdict in
        YES ) solver="$CONFIG_DIR/solver/pcsat_llvmfront_${reading}.json" ;;
        NO ) solver="$CONFIG_DIR/solver/pcsat_wopp_llvmfront_${reading}.json" ;;
        * ) return 0 ;;
    esac
    debug_log "invoke CoAR with PCSat for the witness's lines"
    local answer="${out%.lines}.out"
    # -k: a run once outlived its SIGTERM by an hour and a half (not reproduced)
    timeout -k 5 -s TERM "${PCSAT_WITNESS_TIMEOUT:-60}" \
        env LD_LIBRARY_PATH="$COAR_LD_LIBRARY_PATH" "${COAR_ROOT_DIR}/bin/coar" \
        -c "$solver" -p llvmsafe "$ll" > "$answer" || true
    if [[ "$(head -n 1 "$answer")" == "$verdict" ]]; then
        tail -n +2 "$answer" > "$out"
    fi
}

# The llvm2lts and direct frontends with --ptr2arr=fc, for the categories C,
# C_Mod, C_BV and C_Auto: one run of coar under an Athena configuration
# (-p cterm for termination, -p csafe for unreach-call), which runs the new
# Ptr2Arr (--scalar-cells; C_Mod --wrap-integers, C_Auto --integers=auto),
# clang 19.1.7 (which also preprocesses the input), then llvm2lts and CoAR's
# LTS frontend, or CoAR's direct frontend, then MuVal.  The configuration is
# written to the working directory, and so are the intermediate files, under
# the names the steps had when they were separate programs.  The category is
# the reading of the integers: C mathematical (on the direct frontend with
# --int-reading=unbounded, signed values unbounded), C_Mod modulo 2^N, C_BV
# bit-vectors, C_Auto chosen per input by the new Ptr2Arr (whose value
# analysis is given up after P2A_AUTO_TIMEOUT seconds, default 15, at the
# P2A_EVA_PRECISION level, default 1).  The
# llvm2lts frontend reads the property from the .prp file for C and C_Auto
# and checks termination for C_Mod and C_BV; the direct frontend reads it for
# every category (unreach-call or termination; any other property is MAYBE),
# and without a .prp file C_Mod, C_BV and C_Auto check termination and C
# answers MAYBE.  When a step declines the input or fails, the answer is
# MAYBE, with its reason on stderr.
solve_with_athena() {
    local src_basename base_name property="" route integers llvmfront="" athena_config
    src_basename=$(basename -- "$src")
    base_name="${src_basename%.c}"
    base_name="${base_name%.i}"

    if [[ -n "$property_file" ]] && grep -q "reach_error\|__VERIFIER_error" "$property_file" 2>/dev/null; then
        property=unreach-call
    elif [[ -n "$property_file" ]] && grep -q "LTL(F end)" "$property_file" 2>/dev/null; then
        property=termination
    fi
    case $frontend in
        llvm2lts )
            route=Llvm2lts
            case $category in
                C | C_Auto ) [[ $property == unreach-call ]] || property=termination ;;
                * ) property=termination ;;
            esac
            ;;
        direct )
            route=Direct
            if [[ -z "$property" && -z "$property_file" && $category != C ]]; then
                property=termination
            elif [[ -z "$property" ]]; then
                echo "unknown: the direct frontend checks unreach-call and termination only" >&2
                echo "MAYBE"
                return 0
            fi
            ;;
    esac
    case $category in
        C ) integers=Mathematical ;;
        C_Mod ) integers=Modulo ;;
        C_BV ) integers=Bit_vector ;;
        C_Auto ) integers=Auto ;;
    esac
    if [[ $route == Direct ]]; then
        case $category in
            C )
                case $int_reading in
                    mathematical ) llvmfront="$CONFIG_DIR/llvmfront/llvmfront.json" ;;
                    unbounded ) llvmfront="$CONFIG_DIR/llvmfront/termcomp.json" ;;
                    * ) echo "error: unknown --int-reading: $int_reading (expected mathematical or unbounded)" >&2; exit 2 ;;
                esac
                ;;
            C_Mod ) llvmfront="$CONFIG_DIR/llvmfront/modulo.json" ;;
            * ) llvmfront="$CONFIG_DIR/llvmfront/llvmfront.json" ;;
        esac
    fi
    case $data_model in
        ILP32 | LP64 ) ;;
        * ) echo "error: unknown data model: $data_model" >&2; exit 2 ;;
    esac
    debug_log "property: $property"

    athena_config="${working_dir}/${base_name}_athena.json"
    [ -e "$athena_config" ] && chmod a+rw "$athena_config"
    # With a witness asked for, the direct route prints the loop invariants after a YES.
    local witness_field=""
    [[ $route == Direct ]] && $witness_output && witness_field=' "witness": true,'
    # Every field of the integer reading is written, so that a change of CoAR's defaults reaches no
    # competition answer: signed overflow undefined and the execution stopped at undefined behaviour,
    # SV-COMP's reading.  A declared-only function is declined and a declared-only __VERIFIER_assume(0)
    # loops forever: SV-COMP's rules say every non-standard function is defined, and that such an
    # assume "loops forever".
    printf '["Athena", {"route": ["%s"], "integers": ["%s"], "signed_overflow": ["Undefined"], "undefined_behaviour": ["Path_stops"], "external_calls": ["External_refused"], "assume": ["Assume_loops"], "solver": ["Filename", "%s"],%s%s "clang": "%s", "framac_share": "%s", "eva_timeout_s": %s, "eva_precision": %s, "work_dir": "%s"}]\n' \
        "$route" "$integers" "$CONFIG_DIR/solver/muval_yesno.json" \
        "${llvmfront:+ \"llvmfront\": \"$llvmfront\",}" "$witness_field" "$CLANG19" "$FRAMAC_SITE_SHARE" \
        "${P2A_AUTO_TIMEOUT:-15}" "${P2A_EVA_PRECISION:-1}" "$working_dir" > "$athena_config"
    local problem=cterm
    [[ $property == unreach-call ]] && problem=csafe
    for f in "${base_name}_Ptr2ArrFC.c" "${base_name}_Ptr2ArrFC.p2a.json" "${base_name}_llvm2lts.ll" \
             "${base_name}.t2" "${base_name}_direct.ll"; do
        [ -e "$f" ] && chmod a+rw "$f"
    done

    debug_log "invoke CoAR (Athena, $route, $integers, $problem)"
    cd "$COAR_ROOT_DIR"
    # The first line is the verdict; on the direct route, the lines after a YES or a NO are what the
    # witness says about the loops (invariants and transitions, or the violating path's visits).
    local answer result
    answer=$(run_coar -c "$athena_config" -p "$problem" --c-data-model "$data_model" "$src") || answer=MAYBE
    result=$(head -n 1 <<< "$answer")
    if [[ $route == Direct ]]; then
        local invariants="${working_dir}/${base_name}_invariants.lines"
        : > "$invariants"
        [[ $result == YES || $result == NO ]] && tail -n +2 <<< "$answer" > "$invariants"
        if $witness_output && [[ ($result == YES || $result == NO) && $problem == csafe && $witness_invariants == pcsat && ! -s $invariants ]]; then
            pcsat_witness_lines "${working_dir}/${base_name}_direct.ll" "$invariants" "$result"
        fi
        write_witness_direct "$result" "$invariants"
    else
        write_witness "$result"
    fi
    echo "$result"
}

# The llvm2lts frontend with --ptr2arr=old for the categories C, C_Mod and
# C_BV: the current Ptr2Arr (for C_Mod also SemanticAugmentor, as with
# llvm2kittel), then clang 19.1.7 with the flags llvm2lts expects, llvm2lts,
# and CoAR on its T2 output.  C and C_Mod are solved in Int mode, C_BV in BV
# mode; C reads the property from the .prp file, C_Mod and C_BV are
# termination.  When a later step declines the input (llvm2lts's UNKNOWN) or
# fails, the answer is MAYBE, with its reason on stderr.
solve_with_llvm2lts() {
    local src_basename base_name c_file mode property problem arch
    src_basename=$(basename -- "$src")
    base_name="${src_basename%.c}"
    base_name="${base_name%.i}"

    case $data_model in
        ILP32 ) arch=-m32 ;;
        LP64 ) arch=-m64 ;;
        * ) echo "error: unknown data model: $data_model" >&2; exit 2 ;;
    esac

    case $category in
        C )
            mode=int
            if [[ -n "$property_file" ]] && grep -q "reach_error\|__VERIFIER_error" "$property_file" 2>/dev/null; then
                property=unreach-call; problem=ltssafe
            else
                property=termination; problem=ltsterm
            fi
            ;;
        C_Mod )
            mode=int; property=termination; problem=ltsterm
            ;;
        C_BV )
            # the bit-vector reading is the solver configuration's t2_integers
            mode=bv; property=termination; problem=ltsterm
            ;;
    esac

    if ! c_to_c_step; then
        echo "MAYBE"
        return 0
    fi

    debug_log "invoke clang-19"
    [ -e "${base_name}_llvm2lts.ll" ] && chmod a+rw "${base_name}_llvm2lts.ll"
    if ! "$CLANG19" -S -emit-llvm -O0 -Xclang -disable-O0-optnone -fno-finite-loops -ffp-contract=off \
            -Wno-error=int-conversion -Wno-error=implicit-function-declaration -Wno-error=implicit-int \
            -Wno-error=incompatible-function-pointer-types -g "$arch" \
            "$c_file" -o "${base_name}_llvm2lts.ll"; then
        echo "MAYBE"
        return 0
    fi

    debug_log "invoke llvm2lts"
    [ -e "${base_name}.t2" ] && chmod a+rw "${base_name}.t2"
    if ! "$LLVM2LTS" --data-model "$data_model" --mode "$mode" --property "$property" \
            -o "${base_name}.t2" "${base_name}_llvm2lts.ll"; then
        echo "MAYBE"
        return 0
    fi

    debug_log "invoke CoAR"
    cd "$COAR_ROOT_DIR"
    local result
    local solver_config=muval_yesno
    [[ $mode == bv ]] && solver_config=muval_yesno_bv
    result=$(run_coar -c "$CONFIG_DIR/solver/$solver_config.json" -p "$problem" "${working_dir}/${base_name}.t2")
    write_witness "$result"
    echo "$result"
}

# The direct frontend with --ptr2arr=old for the categories C, C_Mod and
# C_BV: the current Ptr2Arr (for C_Mod also SemanticAugmentor), clang 19.1.7
# with the flags of the llvm2lts frontend plus clang's trapping check of
# signed left shifts (an overflowing `<<` is otherwise an unflagged `shl`),
# then CoAR reading the LLVM IR itself (-p llvm*).  C reads mathematical
# integers and C_Mod reads them modulo 2^N, both in Int mode; C_BV is BV
# mode.  Every category reads the property from the .prp file (unreach-call
# or termination; any other property is MAYBE); without a .prp file C_Mod and
# C_BV check termination, and C answers MAYBE.  When a later step declines the
# input (CoAR's UNKNOWN) or fails, the answer is MAYBE, with its reason on
# stderr.
solve_with_direct() {
    local src_basename base_name c_file property problem arch
    local solver_config
    src_basename=$(basename -- "$src")
    base_name="${src_basename%.c}"
    base_name="${base_name%.i}"

    if [[ -n "$property_file" ]] && grep -q "reach_error\|__VERIFIER_error" "$property_file" 2>/dev/null; then
        property=unreach-call
    elif [[ -n "$property_file" ]] && grep -q "LTL(F end)" "$property_file" 2>/dev/null; then
        property=termination
    elif [[ -z "$property_file" && $category != C ]]; then
        property=termination
    else
        echo "unknown: the direct frontend checks unreach-call and termination only" >&2
        echo "MAYBE"
        return 0
    fi
    case $property in
        unreach-call ) problem=llvmsafe ;;
        termination ) problem=llvmterm ;;
    esac
    # The direct frontend's configuration, a file of config/llvmfront/ named by the MuVal
    # configuration's frontend.llvmfront: the category's integer reading, every other choice at
    # its default.
    solver_config="$CONFIG_DIR/solver/muval_yesno.json"
    case $category in
        C )
            case $int_reading in
                mathematical ) solver_config="$CONFIG_DIR/solver/muval_yesno_llvmfront_llvmfront.json" ;;
                unbounded ) solver_config="$CONFIG_DIR/solver/muval_yesno_llvmfront_termcomp.json" ;;
                * ) echo "error: unknown --int-reading: $int_reading (expected mathematical or unbounded)" >&2; exit 2 ;;
            esac
            ;;
        C_Mod ) solver_config="$CONFIG_DIR/solver/muval_yesno_llvmfront_modulo.json" ;;
        C_BV )
            # the bit-vector reading is the frontend configuration's "integers" (llvmfront_bv.json)
            solver_config="$CONFIG_DIR/solver/muval_yesno_llvmfront_llvmfront_bv.json"
            ;;
    esac
    debug_log "property: $property"
    case $data_model in
        ILP32 ) arch=-m32 ;;
        LP64 ) arch=-m64 ;;
        * ) echo "error: unknown data model: $data_model" >&2; exit 2 ;;
    esac

    if ! c_to_c_step; then
        echo "MAYBE"
        return 0
    fi

    debug_log "invoke clang-19"
    [ -e "${base_name}_direct.ll" ] && chmod a+rw "${base_name}_direct.ll"
    if ! "$CLANG19" -S -emit-llvm -O0 -Xclang -disable-O0-optnone -fno-finite-loops -ffp-contract=off \
            -fsanitize=shift-base -fsanitize-trap=shift-base \
            -Wno-error=int-conversion -Wno-error=implicit-function-declaration -Wno-error=implicit-int \
            -Wno-error=incompatible-function-pointer-types -g "$arch" \
            "$c_file" -o "${base_name}_direct.ll"; then
        echo "MAYBE"
        return 0
    fi

    debug_log "invoke CoAR ($problem)"
    cd "$COAR_ROOT_DIR"
    local result
    result=$(run_coar -c "$solver_config" -p "$problem" \
        "${working_dir}/${base_name}_direct.ll") || result=MAYBE
    local invariants="${working_dir}/${base_name}_invariants.lines"
    : > "$invariants"
    if $witness_output && [[ ($result == YES || $result == NO) && $problem == llvmsafe && $witness_invariants == pcsat ]]; then
        pcsat_witness_lines "${working_dir}/${base_name}_direct.ll" "$invariants" "$result"
    fi
    write_witness_direct "$result" "$invariants"
    echo "$result"
}

# The default frontend: llvm2lts with the new Ptr2Arr for the termination and unreach-call tasks of
# the category C, which it was checked on; llvm2kittel for everything else.
if [[ -z "$frontend" ]]; then
    frontend="llvm2kittel"
    if [[ "$category" == C && -f "$property_file" ]] \
        && grep -q "LTL(F end)\|reach_error\|__VERIFIER_error" "$property_file" 2>/dev/null; then
        frontend="llvm2lts"
    fi
fi
if [[ -z "$ptr2arr" ]]; then
    case $frontend in llvm2lts | direct ) ptr2arr="fc" ;; * ) ptr2arr="old" ;; esac
fi

case $frontend in
    llvm2kittel )
        if [[ $ptr2arr != old ]]; then
            echo "error: --ptr2arr=$ptr2arr is for the llvm2lts frontend" >&2
            exit 2
        fi
        ;;
    llvm2lts )
        case $category in
            C | C_Mod | C_BV | C_Auto )
                case $ptr2arr in
                    fc ) solve_with_athena ;;
                    old )
                        if [[ $category == C_Auto ]]; then
                            echo "error: the category C_Auto needs --ptr2arr=fc (the reading is chosen by the new Ptr2Arr)" >&2
                            exit 2
                        fi
                        solve_with_llvm2lts
                        ;;
                    * ) echo "error: unknown --ptr2arr: $ptr2arr (expected old or fc)" >&2; exit 2 ;;
                esac
                exit 0
                ;;
            * ) echo "error: the llvm2lts frontend is for the categories C, C_Mod, C_BV and C_Auto" >&2; exit 2 ;;
        esac
        ;;
    direct )
        # The direct frontend's witnesses locate the result in the input through the new Ptr2Arr's
        # record, which the current Ptr2Arr does not write.
        if [[ $ptr2arr != fc ]]; then
            echo "error: --ptr2arr=$ptr2arr: the direct frontend takes the new Ptr2Arr (--ptr2arr=fc) only" >&2
            exit 2
        fi
        case $category in
            C | C_Mod | C_BV | C_Auto )
                case $ptr2arr in
                    fc ) solve_with_athena ;;
                    old )
                        if [[ $category == C_Auto ]]; then
                            echo "error: the category C_Auto needs --ptr2arr=fc (the reading is chosen by the new Ptr2Arr)" >&2
                            exit 2
                        fi
                        solve_with_direct
                        ;;
                    * ) echo "error: unknown --ptr2arr: $ptr2arr (expected old or fc)" >&2; exit 2 ;;
                esac
                exit 0
                ;;
            * ) echo "error: the direct frontend is for the categories C, C_Mod, C_BV and C_Auto" >&2; exit 2 ;;
        esac
        ;;
    * ) echo "error: unknown frontend: $frontend" >&2; exit 2 ;;
esac

# echo "timeout=${timeout:-<none>}, category=${category:-<none>}"
# echo "args_to_coar=${args_to_coar:-<none>}"
case $category in
    Integer_Transition_Systems )
        base_name=$(basename -- "$src" .ari)

        [ -e "$base_name.smt2" ] && chmod a+rw "$base_name.smt2"
        its-conversion-static --to smt2 "$src" > "$base_name.smt2"

        run_coar -c "$CONFIG_DIR/solver/muval_yesno.json" -p "pltsterm" "$base_name.smt2"
        ;;
    C )
        # Extract base name, handling both .c and .i extensions
        src_basename=$(basename -- "$src")
        base_name="${src_basename%.c}"
        base_name="${base_name%.i}"

        debug_log "invoke Ptr2Arr"
        [ -e "${base_name}_PointsToSets.txt" ] && chmod a+rw "${base_name}_PointsToSets.txt"
        [ -e "${base_name}_Metadata_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_Metadata_Ptr2Arr.txt"
        [ -e "${base_name}_AllocatedMemory_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_AllocatedMemory_Ptr2Arr.txt"
        [ -e "${base_name}_Ptr2Arr.c" ] && chmod a+rw "${base_name}_Ptr2Arr.c"
        run_with_coar_lib Ptr2Arr "$src"

        [ -e "${base_name}_Ptr2Arr.bc" ] && chmod a+rw "${base_name}_Ptr2Arr.bc"
        clang -g -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "${base_name}_Ptr2Arr.c" -o "${base_name}_Ptr2Arr.bc"

        [ -e "${base_name}_tailcallelim.bc" ] && chmod a+rw "${base_name}_tailcallelim.bc"
        opt -mem2reg -tailcallelim "${base_name}_Ptr2Arr.bc" -o "${base_name}_tailcallelim.bc"

        [ -e "${base_name}.t2" ] && chmod a+rw "${base_name}.t2"
        [ -e "${base_name}_tailcallelim.ll" ] && chmod a+rw "${base_name}_tailcallelim.ll"

        # Determine if this is a termination or reach-safety property
        LLVM2KITTEL_OPTS="--signedness-info --nondet-type-info=false --dump-ll --no-slicing --eager-inline --allocated-memory-info=${base_name}_AllocatedMemory_Ptr2Arr.txt"
        if [[ -n "$property_file" ]] && grep -q "reach_error\|__VERIFIER_error" "$property_file" 2>/dev/null; then
            # ReachSafety property (contains reach_error or __VERIFIER_error)
            PROBLEM_TYPE="ltssafe"
        else
            # Termination property: ignore reach_error() calls
            PROBLEM_TYPE="ltsterm"
            LLVM2KITTEL_OPTS="$LLVM2KITTEL_OPTS --ignore-reach-error"
        fi

        debug_log "invoke llvm2kittel"
        run_with_coar_lib llvm2kittel $LLVM2KITTEL_OPTS --t2 "${base_name}_tailcallelim.bc" > "${base_name}.t2"

		[ -e "${base_name}.bc" ] && chmod a+rw "${base_name}.bc"
        clang -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "$src" -o "${base_name}.bc"

		[ -e "${base_name}_tailcallelim_sourceinfo.csv" ] && chmod a+rw "${base_name}_tailcallelim_sourceinfo.csv"
		[ -e "${base_name}_sourceinfo.csv" ] && chmod a+rw "${base_name}_sourceinfo.csv"
		run_with_coar_lib llvm2kittel $LLVM2KITTEL_OPTS --source-info "${base_name}_tailcallelim.bc" > "${base_name}_tailcallelim_sourceinfo.csv"
		# run_with_coar_lib llvm2kittel $LLVM2KITTEL_OPTS --source-info "${base_name}.bc" > "${base_name}_sourceinfo.csv"

        debug_log "invoke CoAR"
        cd "$COAR_ROOT_DIR"
        result=$(run_coar -c "$CONFIG_DIR/solver/muval_yesno.json" -p "$PROBLEM_TYPE" "${working_dir}/${base_name}.t2")

        case "$result" in
            "YES")
                witness_type="correctness"
                witness_version="2.1"
                witness_filename="witness.yml"
                ;;
            "NO")
                witness_type="violation"
                witness_version="1.0"
                witness_filename="witness.graphml"
                ;;
        esac

        if $witness_output; then
            if [ ! -f "$property_file" ]; then
                echo "error: file ${property_file} not found! .prp file is required to generate witness." >&2
            fi

            cd "$CALLED_CWD"
            [ -e "$witness_filename" ] && chmod a+rw "$witness_filename"
            witness_composor --verifier-version "$(run_coar --version)" --witness-type "$witness_type" --witness-version "$witness_version" -o "$witness_filename" "$property_file" "$src"
        fi

        echo "$result"
        ;;
    C_Mod )
        # Extract base name, handling both .c and .i extensions
        src_basename=$(basename -- "$src")
        base_name="${src_basename%.c}"
        base_name="${base_name%.i}"

        debug_log "invoke Ptr2Arr"
        [ -e "${base_name}_PointsToSets.txt" ] && chmod a+rw "${base_name}_PointsToSets.txt"
        [ -e "${base_name}_Metadata_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_Metadata_Ptr2Arr.txt"
        [ -e "${base_name}_AllocatedMemory_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_AllocatedMemory_Ptr2Arr.txt"
        [ -e "${base_name}_Ptr2Arr.c" ] && chmod a+rw "${base_name}_Ptr2Arr.c"
        run_with_coar_lib Ptr2Arr "$src"

        [ -e "${base_name}_Ptr2Arr_SemanticAugmentor.c" ] && chmod a+rw "${base_name}_Ptr2Arr_SemanticAugmentor.c"
        run_with_coar_lib SemanticAugmentor "${base_name}_Ptr2Arr.c" "${base_name}_Metadata_Ptr2Arr.txt" --mode=only-nobv

        [ -e "${base_name}_Ptr2Arr_SemanticAugmentor.bc" ] && chmod a+rw "${base_name}_Ptr2Arr_SemanticAugmentor.bc"
        clang -g -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "${base_name}_Ptr2Arr_SemanticAugmentor.c" -o "${base_name}_Ptr2Arr_SemanticAugmentor.bc"

        [ -e "${base_name}_tailcallelim.bc" ] && chmod a+rw "${base_name}_tailcallelim.bc"
        opt -mem2reg -tailcallelim "${base_name}_Ptr2Arr_SemanticAugmentor.bc" -o "${base_name}_tailcallelim.bc"

        debug_log "invoke llvm2kittel"
        [ -e "${base_name}.t2" ] && chmod a+rw "${base_name}.t2"
        [ -e "${base_name}_tailcallelim.ll" ] && chmod a+rw "${base_name}_tailcallelim.ll"
        run_with_coar_lib llvm2kittel --signedness-info=false --nondet-type-info=true --dump-ll --no-slicing --eager-inline --t2 --ignore-reach-error --allocated-memory-info=${base_name}_AllocatedMemory_Ptr2Arr.txt "${base_name}_tailcallelim.bc" > "${base_name}.t2"

		[ -e "${base_name}.bc" ] && chmod a+rw "${base_name}.bc"
        clang -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "$src" -o "${base_name}.bc"

		[ -e "${base_name}_tailcallelim_sourceinfo.csv" ] && chmod a+rw "${base_name}_tailcallelim_sourceinfo.csv"
		[ -e "${base_name}_sourceinfo.csv" ] && chmod a+rw "${base_name}_sourceinfo.csv"
		run_with_coar_lib llvm2kittel --signedness-info=false --nondet-type-info=true --dump-ll --no-slicing --eager-inline --source-info --ignore-reach-error "${base_name}_tailcallelim.bc" > "${base_name}_tailcallelim_sourceinfo.csv"
		run_with_coar_lib llvm2kittel --signedness-info=false --nondet-type-info=true --dump-ll --no-slicing --eager-inline --source-info --ignore-reach-error "${base_name}.bc" > "${base_name}_sourceinfo.csv"

        debug_log "invoke CoAR"
        cd "$COAR_ROOT_DIR"
        result=$(run_coar -c "$CONFIG_DIR/solver/muval_yesno.json" -p "ltsterm" "${working_dir}/${base_name}.t2")

        case "$result" in
            "YES")
                witness_type="correctness"
                witness_version="2.1"
                witness_filename="witness.yml"
                ;;
            "NO")
                witness_type="violation"
                witness_version="1.0"
                witness_filename="witness.graphml"
                ;;
        esac

        if $witness_output; then
            if [ ! -f "$property_file" ]; then
                echo "error: file ${property_file} not found! .prp file is required to generate witness." >&2
            fi

            cd "$CALLED_CWD"
            [ -e "$witness_filename" ] && chmod a+rw "$witness_filename"
            witness_composor --verifier-version "$(run_coar --version)" --witness-type "$witness_type" --witness-version "$witness_version" -o "$witness_filename" "$property_file" "$src"
        fi

        echo "$result"
        ;;
    C_BV )
        # Extract base name, handling both .c and .i extensions
        src_basename=$(basename -- "$src")
        base_name="${src_basename%.c}"
        base_name="${base_name%.i}"

        debug_log "invoke Ptr2Arr"
        [ -e "${base_name}_PointsToSets.txt" ] && chmod a+rw "${base_name}_PointsToSets.txt"
        [ -e "${base_name}_Metadata_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_Metadata_Ptr2Arr.txt"
        [ -e "${base_name}_AllocatedMemory_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_AllocatedMemory_Ptr2Arr.txt"
        [ -e "${base_name}_Ptr2Arr.c" ] && chmod a+rw "${base_name}_Ptr2Arr.c"
        run_with_coar_lib Ptr2Arr "$src"

        [ -e "${base_name}_Ptr2Arr.bc" ] && chmod a+rw "${base_name}_Ptr2Arr.bc"
        clang -g -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "${base_name}_Ptr2Arr.c" -o "${base_name}_Ptr2Arr.bc"

        [ -e "${base_name}_tailcallelim.bc" ] && chmod a+rw "${base_name}_tailcallelim.bc"
        opt -mem2reg -tailcallelim "${base_name}_Ptr2Arr.bc" -o "${base_name}_tailcallelim.bc"

        debug_log "invoke llvm2kittel"
        [ -e "${base_name}.t2" ] && chmod a+rw "${base_name}.t2"
        [ -e "${base_name}_tailcallelim.ll" ] && chmod a+rw "${base_name}_tailcallelim.ll"
        run_with_coar_lib llvm2kittel --signedness-info=true --nondet-type-info=false --dump-ll --no-slicing --eager-inline --t2 --ignore-reach-error --allocated-memory-info=${base_name}_AllocatedMemory_Ptr2Arr.txt "${base_name}_tailcallelim.bc" > "${base_name}.t2"

        debug_log "invoke TypeAnnotator"
        [ -e "${base_name}_annotated.t2" ] && chmod a+rw "${base_name}_annotated.t2"
        run_with_coar_lib TypeAnnotator "${base_name}_Ptr2Arr.c" "${base_name}_tailcallelim.ll" "${base_name}.t2" --mode=all

		[ -e "${base_name}.bc" ] && chmod a+rw "${base_name}.bc"
        clang -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "$src" -o "${base_name}.bc"

		[ -e "${base_name}_tailcallelim_sourceinfo.csv" ] && chmod a+rw "${base_name}_tailcallelim_sourceinfo.csv"
		[ -e "${base_name}_sourceinfo.csv" ] && chmod a+rw "${base_name}_sourceinfo.csv"
		run_with_coar_lib llvm2kittel --signedness-info=false --nondet-type-info=true --dump-ll --no-slicing --eager-inline --source-info --ignore-reach-error "${base_name}_tailcallelim.bc" > "${base_name}_tailcallelim_sourceinfo.csv"
		run_with_coar_lib llvm2kittel --signedness-info=false --nondet-type-info=true --dump-ll --no-slicing --eager-inline --source-info --ignore-reach-error "${base_name}.bc" > "${base_name}_sourceinfo.csv"

        debug_log "invoke CoAR"
        cd "$COAR_ROOT_DIR"
        result=$(run_coar -c "$CONFIG_DIR/solver/muval_yesno_bv.json" -p "ltsterm" "${working_dir}/${base_name}_annotated.t2")

        case "$result" in
            "YES")
                witness_type="correctness"
                witness_version="2.1"
                witness_filename="witness.yml"
                ;;
            "NO")
                witness_type="violation"
                witness_version="1.0"
                witness_filename="witness.graphml"
                ;;
        esac

        if $witness_output; then
            if [ ! -f "$property_file" ]; then
                echo "error: file ${property_file} not found! .prp file is required to generate witness." >&2
            fi

            cd "$CALLED_CWD"
            [ -e "$witness_filename" ] && chmod a+rw "$witness_filename"
            witness_composor --verifier-version "$(run_coar --version)" --witness-type "$witness_type" --witness-version "$witness_version" -o "$witness_filename" "$property_file" "$src"
        fi

        echo "$result"
        ;;
    C_Print )
        # Extract base name, handling both .c and .i extensions
        src_basename=$(basename -- "$src")
        base_name="${src_basename%.c}"
        base_name="${base_name%.i}"

        debug_log "invoke Ptr2Arr"
        [ -e "${base_name}_PointsToSets.txt" ] && chmod a+rw "${base_name}_PointsToSets.txt"
        [ -e "${base_name}_Metadata_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_Metadata_Ptr2Arr.txt"
        [ -e "${base_name}_AllocatedMemory_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_AllocatedMemory_Ptr2Arr.txt"
        [ -e "${base_name}_Ptr2Arr.c" ] && chmod a+rw "${base_name}_Ptr2Arr.c"
        run_with_coar_lib Ptr2Arr "$src"

        [ -e "${base_name}_Ptr2Arr.bc" ] && chmod a+rw "${base_name}_Ptr2Arr.bc"
        clang -g -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "${base_name}_Ptr2Arr.c" -o "${base_name}_Ptr2Arr.bc"

        [ -e "${base_name}_tailcallelim.bc" ] && chmod a+rw "${base_name}_tailcallelim.bc"
        opt -mem2reg -tailcallelim "${base_name}_Ptr2Arr.bc" -o "${base_name}_tailcallelim.bc"

        [ -e "${base_name}.t2" ] && chmod a+rw "${base_name}.t2"
        [ -e "${base_name}_tailcallelim.ll" ] && chmod a+rw "${base_name}_tailcallelim.ll"

        debug_log "invoke llvm2kittel"
        # Determine llvm2kittel options based on property type
        LLVM2KITTEL_OPTS="--dump-ll --nondet-type-info=false --no-slicing --eager-inline --allocated-memory-info=${base_name}_AllocatedMemory_Ptr2Arr.txt"
        if [[ -n "$property_file" ]] && ! grep -q "reach_error\|__VERIFIER_error" "$property_file" 2>/dev/null; then
            # Termination property: ignore reach_error() calls
            LLVM2KITTEL_OPTS="$LLVM2KITTEL_OPTS --ignore-reach-error"
        fi

        run_with_coar_lib llvm2kittel $LLVM2KITTEL_OPTS --t2 "${base_name}_tailcallelim.bc" > "${base_name}.t2"

		[ -e "${base_name}.bc" ] && chmod a+rw "${base_name}.bc"
        clang -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "$src" -o "${base_name}.bc"

		[ -e "${base_name}_tailcallelim_sourceinfo.csv" ] && chmod a+rw "${base_name}_tailcallelim_sourceinfo.csv"
		[ -e "${base_name}_sourceinfo.csv" ] && chmod a+rw "${base_name}_sourceinfo.csv"
		run_with_coar_lib llvm2kittel $LLVM2KITTEL_OPTS --source-info "${base_name}_tailcallelim.bc" > "${base_name}_tailcallelim_sourceinfo.csv"
		# run_with_coar_lib llvm2kittel $LLVM2KITTEL_OPTS --source-info "${base_name}.bc" > "${base_name}_sourceinfo.csv"
        cat "${base_name}.t2"
        ;;
    C_Print_Mod )
        # Extract base name, handling both .c and .i extensions
        src_basename=$(basename -- "$src")
        base_name="${src_basename%.c}"
        base_name="${base_name%.i}"

        debug_log "invoke Ptr2Arr"
        [ -e "${base_name}_PointsToSets.txt" ] && chmod a+rw "${base_name}_PointsToSets.txt"
        [ -e "${base_name}_Metadata_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_Metadata_Ptr2Arr.txt"
        [ -e "${base_name}_AllocatedMemory_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_AllocatedMemory_Ptr2Arr.txt"
        [ -e "${base_name}_Ptr2Arr.c" ] && chmod a+rw "${base_name}_Ptr2Arr.c"
        run_with_coar_lib Ptr2Arr "$src"

        [ -e "${base_name}_Ptr2Arr_SemanticAugmentor.c" ] && chmod a+rw "${base_name}_Ptr2Arr_SemanticAugmentor.c"
        run_with_coar_lib SemanticAugmentor "${base_name}_Ptr2Arr.c" "${base_name}_Metadata_Ptr2Arr.txt" --mode=only-nobv

        [ -e "${base_name}_Ptr2Arr_SemanticAugmentor.bc" ] && chmod a+rw "${base_name}_Ptr2Arr_SemanticAugmentor.bc"
        clang -g -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "${base_name}_Ptr2Arr_SemanticAugmentor.c" -o "${base_name}_Ptr2Arr_SemanticAugmentor.bc"

        [ -e "${base_name}_tailcallelim.bc" ] && chmod a+rw "${base_name}_tailcallelim.bc"
        opt -mem2reg -tailcallelim "${base_name}_Ptr2Arr_SemanticAugmentor.bc" -o "${base_name}_tailcallelim.bc"

        [ -e "${base_name}.t2" ] && chmod a+rw "${base_name}.t2"
        [ -e "${base_name}_tailcallelim.ll" ] && chmod a+rw "${base_name}_tailcallelim.ll"

        debug_log "invoke llvm2kittel"
        # Determine llvm2kittel options based on property type
        LLVM2KITTEL_OPTS="--signedness-info=false --nondet-type-info=true --dump-ll --no-slicing --eager-inline --t2 --allocated-memory-info=${base_name}_AllocatedMemory_Ptr2Arr.txt"
        if [[ -n "$property_file" ]] && ! grep -q "reach_error\|__VERIFIER_error" "$property_file" 2>/dev/null; then
            # Termination property: ignore reach_error() calls
            LLVM2KITTEL_OPTS="$LLVM2KITTEL_OPTS --ignore-reach-error"
        fi

        run_with_coar_lib llvm2kittel $LLVM2KITTEL_OPTS --t2 "${base_name}_tailcallelim.bc" > "${base_name}.t2"

		[ -e "${base_name}.bc" ] && chmod a+rw "${base_name}.bc"
        clang -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "$src" -o "${base_name}.bc"

		[ -e "${base_name}_tailcallelim_sourceinfo.csv" ] && chmod a+rw "${base_name}_tailcallelim_sourceinfo.csv"
		[ -e "${base_name}_sourceinfo.csv" ] && chmod a+rw "${base_name}_sourceinfo.csv"
		run_with_coar_lib llvm2kittel $LLVM2KITTEL_OPTS --source-info "${base_name}_tailcallelim.bc" > "${base_name}_tailcallelim_sourceinfo.csv"
		# run_with_coar_lib llvm2kittel $LLVM2KITTEL_OPTS --source-info "${base_name}.bc" > "${base_name}_sourceinfo.csv"

        cat "${base_name}.t2"
        ;;
    C_Print_BV )
        # Extract base name, handling both .c and .i extensions
        src_basename=$(basename -- "$src")
        base_name="${src_basename%.c}"
        base_name="${base_name%.i}"

        debug_log "invoke Ptr2Arr"
        [ -e "${base_name}_PointsToSets.txt" ] && chmod a+rw "${base_name}_PointsToSets.txt"
        [ -e "${base_name}_Metadata_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_Metadata_Ptr2Arr.txt"
        [ -e "${base_name}_AllocatedMemory_Ptr2Arr.txt" ] && chmod a+rw "${base_name}_AllocatedMemory_Ptr2Arr.txt"
        [ -e "${base_name}_Ptr2Arr.c" ] && chmod a+rw "${base_name}_Ptr2Arr.c"
        run_with_coar_lib Ptr2Arr "$src"

        [ -e "${base_name}_Ptr2Arr.bc" ] && chmod a+rw "${base_name}_Ptr2Arr.bc"
        clang -g -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "${base_name}_Ptr2Arr.c" -o "${base_name}_Ptr2Arr.bc"

        [ -e "${base_name}_tailcallelim.bc" ] && chmod a+rw "${base_name}_tailcallelim.bc"
        opt -mem2reg -tailcallelim "${base_name}_Ptr2Arr.bc" -o "${base_name}_tailcallelim.bc"

        [ -e "${base_name}.t2" ] && chmod a+rw "${base_name}.t2"
        [ -e "${base_name}_tailcallelim.ll" ] && chmod a+rw "${base_name}_tailcallelim.ll"

        debug_log "invoke llvm2kittel"
        # Determine llvm2kittel options based on property type
        LLVM2KITTEL_OPTS="--signedness-info=true --nondet-type-info=false --dump-ll --no-slicing --eager-inline --t2 --allocated-memory-info=${base_name}_AllocatedMemory_Ptr2Arr.txt"
        if [[ -n "$property_file" ]] && ! grep -q "reach_error\|__VERIFIER_error" "$property_file" 2>/dev/null; then
            # Termination property: ignore reach_error() calls
            LLVM2KITTEL_OPTS="$LLVM2KITTEL_OPTS --ignore-reach-error"
        fi

        run_with_coar_lib llvm2kittel $LLVM2KITTEL_OPTS "${base_name}_tailcallelim.bc" > "${base_name}.t2"

        debug_log "invoke TypeAnnotator"
        [ -e "${base_name}_annotated.t2" ] && chmod a+rw "${base_name}_annotated.t2"
        run_with_coar_lib TypeAnnotator "${base_name}_Ptr2Arr.c" "${base_name}_tailcallelim.ll" "${base_name}.t2" --mode=all

		[ -e "${base_name}.bc" ] && chmod a+rw "${base_name}.bc"
        clang -Wall -Wextra -Wno-incompatible-library-redeclaration -Wno-unknown-attributes -Wno-unused-label -c -emit-llvm -O0 "$src" -o "${base_name}.bc"

		[ -e "${base_name}_tailcallelim_sourceinfo.csv" ] && chmod a+rw "${base_name}_tailcallelim_sourceinfo.csv"
		[ -e "${base_name}_sourceinfo.csv" ] && chmod a+rw "${base_name}_sourceinfo.csv"
		run_with_coar_lib llvm2kittel --signedness-info=false --nondet-type-info=true --dump-ll --no-slicing --eager-inline --source-info --ignore-reach-error "${base_name}_tailcallelim.bc" > "${base_name}_tailcallelim_sourceinfo.csv"
		run_with_coar_lib llvm2kittel --signedness-info=false --nondet-type-info=true --dump-ll --no-slicing --eager-inline --source-info --ignore-reach-error "${base_name}.bc" > "${base_name}_sourceinfo.csv"

        cat "${base_name}_annotated.t2"
        ;;
    *)
        echo "no category specified. usage: solver --category=<category> <input file>"
        ;;
esac
