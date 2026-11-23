#!/usr/bin/env python3
"""Generate the muCLP (`.hes`) inputs of the GenSys and GenSys-LTL games.

The sources are the games of github.com/stanlysamuel/gensys (MIT licence, Copyright 2021 and 2023 Stanly
Samuel): branch gensys-ltl at 1c80c45f34a8 (the 27 games of Samuel, D'Souza and Komondoor, ASE 2023,
Table I) and branch main at 4fbb2c1a1719 (the 9 games of the same authors' ESEC/FSE 2021 paper).  Each is
a Python program calling GenSys's fixpoint engine; nothing here executes it.  Run from the repository root:

  script/gen_gensys_hes.py --fetch    place the sources (script/fetch_benchmarks.sh gensys, which checks each
                                      file against script/fetch/gensys.manifest) in benchmarks/upstream/gensys/
  script/gen_gensys_hes.py [--jobs N] [--timeout SECONDS]
                                      convert every game to benchmarks/muCLP/gensys-src/<name>.issy with
                                      script/gensys_to_issy.py, then run script/gen_issy_hes.py --src that
                                      directory --out benchmarks/muCLP/gensys, which encodes each game with the
                                      pinned issy and Spot's ltl2tgba and post-processes it

Names: ase23-samuel-<NN>-<name> for the gensys-ltl games (NN the file's number in Table I) and
fse21-samuel-<name> for the main-branch games.  The main branch's cinderella.py reads its bucket capacity
from the command line; it is converted at the two capacities its README runs, 1.99999 and 3.0
(fse21-samuel-cinderella-c1.99999, -c3.0), so 36 sources give 37 games.

Records (all generated, none tracked):
  benchmarks/muCLP/gensys-src/CONVERT.tsv   one line per game: source, issy file, converted or
                                            refused-converter, and the converter's report (or its refusal)
  benchmarks/muCLP/gensys/STATUS.tsv        script/gen_issy_hes.py's record, with its `expected` column
                                            filled from script/fetch/gensys.expected (REAL = realizable, a
                                            correct answer is `valid`; UNREAL = `invalid`; - = no label;
                                            disputed = the two annotations disagree)
  benchmarks/muCLP/gensys/SHA256SUMS        a checksum per generated .hes

Exit status: that of script/gen_issy_hes.py (0 when every source has a record), 1 when a fetch fails or a
manifest file is missing, 2 on a usage error.
"""
import argparse
import hashlib
import os
import subprocess
import sys

MANIFEST = 'script/fetch/gensys.manifest'
EXPECTED = 'script/fetch/gensys.expected'
ISSY_DIR = 'benchmarks/muCLP/gensys-src'
OUT = 'benchmarks/muCLP/gensys'
CONVERTER = 'script/gensys_to_issy.py'
LTL_COMMIT = '1c80c45f34a8462d7e93de68daebec7140d5ee62'
# A main-branch game that takes `NAME = sys.argv[k]` parameters: one conversion per parameter set, named by suffix.
FSE_PARAMS = {'cinderella.py': [('c1.99999', ['C=1.99999', 'mode=0']), ('c3.0', ['C=3.0', 'mode=0'])]}


def entries():
    """(commit, upstream path, placed path) of every game of the manifest (`<commit>:<path> <TAB> dest <TAB>
    sha256` lines); the LICENSE lines are skipped."""
    with open(MANIFEST, encoding='utf-8') as f:
        for line in f:
            if line.startswith('#') or not line.strip():
                continue
            src, dst, _ = line.rstrip('\n').split('\t')
            commit, path = src.split(':', 1)
            if path.endswith('.py'):
                yield commit, path, dst


def name_of(commit, path, suffix=None):
    base = os.path.splitext(os.path.basename(path))[0]
    if commit == LTL_COMMIT:
        n, rest = base.split('_', 1)
        return f'ase23-samuel-{int(n):02d}-{rest.lower()}'
    stem = {'repairLock': 'repair-lock'}.get(base, base.replace('_', '-'))
    return f'fse21-samuel-{stem}' + (f'-{suffix}' if suffix else '')


def read_expected(path):
    """source -> label, as script/gen_issy_hes.py reads script/issy_expected.txt: one label when the two
    annotation columns agree or only one is given, `disputed` when they differ, `-` when neither is."""
    table = {}
    with open(path, encoding='utf-8') as f:
        for line in f:
            if line.startswith('#') or not line.strip():
                continue
            src, a, b = (line.rstrip('\n').split('\t') + ['-', '-'])[:3]
            labels = {v for v in (a, b) if v != '-'}
            table[src] = labels.pop() if len(labels) == 1 else ('disputed' if labels else '-')
    return table


def convert():
    """Write every game's .issy file and CONVERT.tsv; returns the number of games refused."""
    os.makedirs(ISSY_DIR, exist_ok=True)
    rows, missing = [], 0
    for commit, path, src in entries():
        if not os.path.exists(src):
            rows.append((path, '-', 'missing', 'run script/gen_gensys_hes.py --fetch'))
            missing += 1
            continue
        flavour = 'ltl' if commit == LTL_COMMIT else 'fse'
        variants = FSE_PARAMS.get(os.path.basename(path), [(None, [])]) if flavour == 'fse' else [(None, [])]
        for suffix, params in variants:
            name = name_of(commit, path, suffix)
            cmd = [sys.executable, '-I', CONVERTER, '--info', '--flavour', flavour]
            for p in params:
                cmd += ['--param', p]
            cmd += [src, os.path.join(ISSY_DIR, name + '.issy')]
            r = subprocess.run(cmd, capture_output=True, text=True)
            rows.append((f'{commit[:12]}:{path}', name + '.issy',
                         'converted' if r.returncode == 0 else 'refused-converter',
                         (r.stdout if r.returncode == 0 else r.stderr).strip().replace('\n', ' ')))
    with open(os.path.join(ISSY_DIR, 'CONVERT.tsv'), 'w', encoding='utf-8') as f:
        f.write('# source\tissy\toutcome\tdetail\n')
        for r in rows:
            f.write('\t'.join(r) + '\n')
    counts = {}
    for r in rows:
        counts[r[2]] = counts.get(r[2], 0) + 1
    print('gen_gensys_hes: ' + ', '.join(f'{k} {v}' for k, v in sorted(counts.items())), file=sys.stderr)
    return missing


def fill_expected():
    """Rewrite STATUS.tsv's `expected` column (the sixth) from script/fetch/gensys.expected."""
    status = os.path.join(OUT, 'STATUS.tsv')
    expected = read_expected(EXPECTED)
    with open(status, encoding='utf-8') as f:
        lines = f.read().splitlines()
    out = []
    for line in lines:
        if not line.startswith('#'):
            cols = line.split('\t')
            cols[5] = expected.get(cols[0], '-')
            line = '\t'.join(cols)
        out.append(line)
    with open(status + '.tmp', 'w', encoding='utf-8') as f:
        f.write('\n'.join(out) + '\n')
    os.replace(status + '.tmp', status)


def write_sums():
    """OUT/SHA256SUMS: `sha256sum` lines for every .hes generated, the per-file checksum of the record."""
    lines = []
    for name in sorted(os.listdir(OUT)):
        if name.endswith('.hes'):
            with open(os.path.join(OUT, name), 'rb') as f:
                lines.append(f'{hashlib.sha256(f.read()).hexdigest()}  {name}\n')
    with open(os.path.join(OUT, 'SHA256SUMS'), 'w', encoding='utf-8') as f:
        f.writelines(lines)


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--fetch', action='store_true', help='place the sources and stop')
    ap.add_argument('--jobs', default='4')
    ap.add_argument('--timeout', default='1800')
    a = ap.parse_args(argv)
    if a.fetch:
        return subprocess.run(['bash', 'script/fetch_benchmarks.sh', 'gensys']).returncode
    if convert():
        print('gen_gensys_hes: sources missing: run script/gen_gensys_hes.py --fetch', file=sys.stderr)
        return 1
    rc = subprocess.run([sys.executable, '-I', 'script/gen_issy_hes.py', '--src', ISSY_DIR, '--out', OUT,
                         '--jobs', a.jobs, '--timeout', a.timeout]).returncode
    if os.path.exists(os.path.join(OUT, 'STATUS.tsv')):
        fill_expected()
        write_sums()
    return rc


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
