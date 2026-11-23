#!/bin/bash
# script/solver_config_with.sh BASE MEMBERS
#
# Prints the solver configuration BASE (a file [ "NAME", { ... } ]) with MEMBERS
# added to its backend object: MEMBERS is the text of JSON object members, e.g.
#   '"llvmfront": "./config/llvmfront/bv.json"'
# For a script that runs one solver configuration under several frontend readings
# (the LLVM frontend's configuration file, a T2 or pGCL reading) without a file per
# combination in config/solver/: write the result to a temporary file and pass it with -c.
# A member BASE already states is refused (status 2), since the result would hold the
# member twice and which one is read would be the JSON reader's choice.  Bash only (no
# python, no jq), so that it runs inside the competition and check containers.
set -u
[ $# -eq 2 ] || { echo "usage: $0 BASE MEMBERS" >&2; exit 2; }
base=$1 members=$2
body=$(cat -- "$base") || exit 2
case $body in *'{'*) ;; *) echo "$0: $base has no backend object" >&2; exit 2 ;; esac
# every member name given, checked against the base's text
names=$(printf '%s\n' "$members" | grep -o '"[A-Za-z0-9_]*"[[:space:]]*:' | tr -d ' :"')
for n in $names; do
  if printf '%s\n' "$body" | grep -q "\"$n\"[[:space:]]*:"; then
    echo "$0: $base already states \"$n\"" >&2; exit 2
  fi
done
prefix=${body%%\{*} rest=${body#*\{}
trimmed=${rest#"${rest%%[![:space:]]*}"}
if [ "${trimmed:0:1}" = "}" ]; then
  printf '%s{ %s %s\n' "$prefix" "$members" "$rest"
else
  printf '%s{ %s, %s\n' "$prefix" "$members" "$rest"
fi
