#!/bin/bash
# The common reader must distinguish a completed answer, an empty successful
# run, a deadline, and a process failure.  A printed verdict does not rescue a
# process that later exits unsuccessfully.
set -u
cd "$(dirname "$0")/.." || exit 2
. script/verdict.sh

bad=0
check() {
  label=$1 rc=$2 input=$3 want=$4
  got=$(printf '%s' "$input" | verdict_status "$rc")
  if [ "$got" = "$want" ]; then
    echo "ok   $label: $got"
  else
    echo "FAIL $label: got $got, want $want"
    bad=1
  fi
}

check verdict 0 'sat,3
(sat-check (passed 1) (unchecked 0) (failed 0))
' sat
check no_verdict 0 'diagnostic only
' none
check timeout 124 '' timeout
check killed_timeout 137 '' timeout
check crash 7 '' crash:7
check verdict_then_crash 7 'unsat,1
' crash:7
check unsat_trace 0 'unsat wf predicates eliminated:
' none
check timeout_trace 0 'timeout and retry
' none
check trace_before_verdict 0 'unsat wf predicates eliminated:
valid,4
' valid
check verdict_then_signal 139 'sat,2
' crash:139

exit "$bad"
