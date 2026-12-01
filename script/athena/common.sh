# Sourced by run.sh and batch.sh, which run inside the container of compose.yaml (the SV-COMP image).
#
# Athena itself is the image's SV-COMP wrapper, /opt/coar/helpers/solver_llvm2lts.sh (a copy of
# script/svcomp/helpers/solver_llvm2lts.sh made when the image was built), called unchanged with the
# image's tools at the places it looks for them by default.  The wrapper of the image is used rather than
# this checkout's, so that the wrapper and the CoAR it calls come from the same commit.

ATHENA_SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
ATHENA_WRAPPER=/opt/coar/helpers/solver_llvm2lts.sh
# Where compose.yaml mounts the host's result directory
ATHENA_RESULTS_DIR=/root/coar/results

# The properties the wrapper takes, by their SV-COMP names
ATHENA_PROPERTIES="unreach-call termination no-overflow valid-memsafety valid-memcleanup no-data-race"

# Fails, with the way in, when this is not the container of compose.yaml.
athena_check_container() {
    if [[ ! -x $ATHENA_WRAPPER ]]; then
        echo "error: no $ATHENA_WRAPPER: run this inside the container, e.g." >&2
        echo "  docker compose -f script/athena/compose.yaml up -d" >&2
        echo "  docker exec -it athena-solver-1 script/athena/$(basename -- "$0") ..." >&2
        return 1
    fi
}

# Gives the paths $@ (recursively) to the owner of the host's result directory: the container runs as
# root, and files left to root on the host cannot be removed by the user who mounted them.
athena_give_back() {
    [[ -d $ATHENA_RESULTS_DIR ]] || return 0
    chown -R --reference="$ATHENA_RESULTS_DIR" "$@" 2> /dev/null || true
}

# Writes the .prp file of the property named $1 to $2.  The texts are SV-COMP's
# (sv-benchmarks c/properties/), so that a run needs no checkout of sv-benchmarks; the wrapper reads the
# property from the file's text, not its name.  Returns 1 for a name it does not know.
athena_write_prp() {
    local line
    case $1 in
        unreach-call ) line='CHECK( init(main()), LTL(G ! call(reach_error())) )' ;;
        termination ) line='CHECK( init(main()), LTL(F end) )' ;;
        no-overflow ) line='CHECK( init(main()), LTL(G ! overflow) )' ;;
        valid-memcleanup ) line='CHECK( init(main()), LTL(G valid-memcleanup) )' ;;
        no-data-race ) line='CHECK( init(main()), LTL(G ! data-race) )' ;;
        valid-memsafety )
            printf '%s\n' 'CHECK( init(main()), LTL(G valid-free) )' 'CHECK( init(main()), LTL(G valid-deref) )' \
                'CHECK( init(main()), LTL(G valid-memtrack) )' > "$2"
            return 0 ;;
        * ) return 1 ;;
    esac
    printf '%s\n' "$line" > "$2"
}

# The size $1 (a number with an optional K, M, G or T suffix, powers of 1024) in KiB, for ulimit -v;
# empty when $1 is not one.
athena_size_kib() {
    local n=${1%[KkMmGgTt]} u=${1: -1}
    [[ $n =~ ^[0-9]+$ ]] || return 0
    case $u in
        [Kk] ) echo "$n" ;;
        [Mm] ) echo $(( n * 1024 )) ;;
        [Gg] ) echo $(( n * 1024 * 1024 )) ;;
        [Tt] ) echo $(( n * 1024 * 1024 * 1024 )) ;;
        * ) echo $(( n / 1024 )) ;;
    esac
}
