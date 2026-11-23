#!/bin/bash
# Enumerate inputs without splitting filenames and retain the child status.
set -u
SCRIPT_DIR=$(cd -- "$(dirname -- "$0")" && pwd) || exit 1
[ "$#" -ge 2 ] || { echo "usage: $0 DRIVER INPUT..." >&2; exit 2; }
driver=$1
shift
case "$driver" in
  para_muval.sh) ;;
  *) echo "unsupported parallel driver: $driver" >&2; exit 2 ;;
esac
inputs=$(mktemp) || exit 1
trap 'rm -f -- "$inputs"' EXIT
pending_signal=
pending_status=0
active=
trap 'pending_signal=INT; pending_status=130' INT
trap 'pending_signal=TERM; pending_status=143' TERM
trap 'pending_signal=HUP; pending_status=129' HUP
cancel_pending() {
    [ -n "$pending_signal" ] || return 0
    trap '' INT TERM HUP
    # Only jobs still registered to this shell may be signalled.
    for owned in $(jobs -p); do
        [ "$owned" = "$active" ] || continue
        kill -s "$pending_signal" "$owned" 2>/dev/null || :
    done
    [ -z "$active" ] || wait "$active" 2>/dev/null || :
    exit "$pending_status"
}
paths=()
for path in "$@"; do
    case "$path" in
        -*) paths+=("./$path") ;;
        *) paths+=("$path") ;;
    esac
done
find -- "${paths[@]}" -type f -print0 > "$inputs" || exit 1
while IFS= read -r -d '' file; do
    cancel_pending
    printf '|' >&2
    bash "$SCRIPT_DIR/$driver" "$file" &
    active=$!
    cancel_pending
    if wait "$active"; then
        cancel_pending
    else
        status=$?
        cancel_pending
        printf '\n' >&2
        exit "$status"
    fi
    active=
    cancel_pending
done < "$inputs"
printf '\n' >&2
