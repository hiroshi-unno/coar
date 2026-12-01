#!/usr/bin/env python3
"""Field-by-field difference of loaded solver configurations, as test/config_instances.exe prints them.

  script/config_record_diff.py [--name A=LABEL]... DUMP_A:FILE_A DUMP_B:FILE_B [DUMP_C:FILE_C ...]

Each DUMP is the output of `config_instances.exe dump-full` (or `dump`, or `load FILE...`): lines
`FILE<TAB>Solver<TAB>OK<TAB>JSON`, and optionally the `#CONFIG_FULL_JSON 1` header and the `#DONE` trailer, which are
skipped.  FILE names a line of it by its first column (`./config/solver/mustrat.json` or `config/solver/mustrat.json`;
a leading `./` is ignored).  The first DUMP:FILE is the base, and each later one is compared with it.

For each comparison the script prints `=== BASE vs OTHER: N differing paths`, then one line per leaf path whose value
differs, `PATH<TAB>BASE VALUE<TAB>OTHER VALUE`, with `(absent)` for a path only one side has.  A path is the chain of
object keys and list indices from the root (`[1].pcsp_solver[1].coordinator...`), so a variant constructor
`["Ctor", {...}]` shows as index 0 (the constructor's name) and index 1 (its record); when the constructors differ, the
records below them are listed field by field too, which reads as "every field of another variant".

Contract: reads only its arguments and prints to stdout; the dump must be a full one (dump-full) for the result to
cover every field, since a `dump` line may omit fields that take their default.  Exit 0 when every requested line
was found and parsed (whether or not anything differs), 2 when a dump or a line is missing or malformed.
"""
import json
import sys


def load_line(dump, name):
    want = name[2:] if name.startswith('./') else name
    with open(dump, encoding='utf-8') as f:
        for line in f:
            if line.startswith('#') or not line.strip():
                continue
            cols = line.rstrip('\n').split('\t', 3)
            if len(cols) != 4:
                continue
            path = cols[0][2:] if cols[0].startswith('./') else cols[0]
            if path == want:
                if cols[2] != 'OK':
                    sys.exit(f'{dump}: {name} did not load: {cols[3][:200]}')
                return json.loads(cols[3])
    sys.exit(f'{dump}: no line for {name}')


def leaves(value, prefix, out):
    if isinstance(value, dict):
        if not value:
            out[prefix or '.'] = '{}'
        for key in sorted(value):
            leaves(value[key], f'{prefix}.{key}', out)
    elif isinstance(value, list):
        if not value:
            out[prefix or '.'] = '[]'
        for i, item in enumerate(value):
            leaves(item, f'{prefix}[{i}]', out)
    else:
        out[prefix or '.'] = json.dumps(value, sort_keys=True)
    return out


def main(argv):
    labels, specs = {}, []
    args = iter(argv)
    for a in args:
        if a == '--name':
            k, _, v = next(args, '').partition('=')
            labels[k] = v
        elif a in ('-h', '--help'):
            print(__doc__)
            return 0
        else:
            specs.append(a)
    if len(specs) < 2 or any(':' not in s for s in specs):
        print(__doc__, file=sys.stderr)
        return 2
    records = []
    for s in specs:
        dump, _, name = s.rpartition(':')
        records.append((labels.get(s, s), leaves(load_line(dump, name), '', {})))
    base_label, base = records[0]
    for label, other in records[1:]:
        paths = sorted(p for p in set(base) | set(other) if base.get(p) != other.get(p))
        print(f'=== {base_label} vs {label}: {len(paths)} differing paths')
        for p in paths:
            print(f'{p}\t{base.get(p, "(absent)")}\t{other.get(p, "(absent)")}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
