#!/bin/bash
# config_reach.sh CONFIG -- everything that loads a config file, which is what a change to it reaches.
#
# A config file is loaded from three kinds of place, and a change to it reaches all three:
#   1. other config files that name its path (`["Filename", "./config/..."]`);
#   2. code defaults in lib/ (`[@default ... Filename "./config/..."]`): every config of that record type that leaves
#      the field out loads the file too, without naming it anywhere in config/;
#   3. main.ml's per-problem default configs.
# The second kind is the easy one to miss: on 2026-11-15 a proposal to change config/solver/pcsat.json was described as
# reaching five configs, found by searching config/ alone, while three code defaults (RCaml's solver, OptPCSat's
# opt_check_solver, QFL's adm_solver) made it reach about forty more.  For the second kind this script also lists the
# configs of that record type that do not set the field (the ones that inherit the default), when it can tell the
# field name from the line.
#
# Usage: script/config_reach.sh config/solver/pcsat.json   (run from the repository root)
# Exit: 0 printed; 2 usage or file not found.
set -u
[ $# -eq 1 ] || { echo "usage: $0 CONFIG" >&2; exit 2; }
f=${1#./}
[ -f "$f" ] || { echo "config_reach: no file $f (run from the repository root)" >&2; exit 2; }
q="\\./$f\"\\|\"$f\""

echo "== 1. config files naming $f"
grep -rl --include='*.json' -e "$q" config | sort | sed 's/^/  /'

echo "== 2. code defaults naming $f (configs that leave the field out load it too)"
grep -rn --include='*.ml' -e "$q" lib | grep -i 'default' | while IFS= read -r line; do
  echo "  $line"
  file=${line%%:*}
  field=$(printf '%s\n' "$line" | sed -n 's/^[^:]*:[0-9]*: *\([a-z_][a-z_0-9]*\) *:.*/\1/p')
  [ -n "$field" ] || continue
  # the configs that parse this record: those whose top-level tag is the module's name, read from the config tree
  dir=$(dirname "$file"); mod=$(basename "$dir")
  n=$(grep -rlE --include='*.json' "^\[?[[:space:]]*\"$mod\"" config 2>/dev/null | xargs -r grep -L "\"$field\"" 2>/dev/null | wc -l)
  echo "    field '$field' of $mod: up to $n config files tagged \"$mod\" do not set it (an upper bound: the tag is the module directory, which can hold several record types)"
done

echo "== 3. main.ml defaults naming $f"
grep -n -e "$q" main.ml | sed 's/^/  main.ml:/'
echo "config_reach: DONE"
