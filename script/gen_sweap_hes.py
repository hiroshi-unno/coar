#!/usr/bin/env python3
"""Generate the muCLP (`.hes`) inputs of sweap's benchmark games.

sweap (Azzopardi, Di Stefano and Piterman; github.com/shaunazzopardi/sweap, GPL-3.0) writes its games as `.prog`
files (benchmarks/sweap/<family>/<name>.prog), a program-like format no CoAR frontend reads.  sweap itself prints
any of them in issy's format (`src/main.py --p FILE --translate issy`, its documented translation mode), and the
issy route of script/gen_issy_hes.py turns that into a `.hes`.  This script runs both steps over the fetched
sources (`script/fetch_benchmarks.sh sweap` places them in benchmarks/upstream/sweap):

  1. translate: for each .prog, in sweap's directory,
       PYTHON SHIM src/main.py --p benchmarks/sweap/<family>/<name>.prog --translate issy
     and keep what follows the line `issy version of the problem:` (and the line after it) as
     OUT/issy/sweap-<family with / as _>--<name>.issy.  A row per source goes to OUT/TRANSLATE.tsv.
  2. generate: script/gen_issy_hes.py --src OUT/issy --out OUT --expected script/sweap_expected.txt.

Two deviations from sweap's documented setup are forced, and both leave the translation unchanged:
  * Spot's Python bindings are absent: sweap imports `spot` at start-up but calls it only for its ISSY-input
    reductions, never on the `--p ... --translate issy` path, so a stub module whose every attribute raises is
    put first on the path (a call would fail loudly, not silently change the output).
  * MathSAT is absent (its licence must be accepted by its user): sweap asks pySMT's `msat` solver only for
    satisfiability of the guards it parses, and the shim serves that name with Z3, which decides the same
    quantifier-free LIA questions.  An interpolation request would still fail.
sweap needs Python >= 3.11 (typing.Self, PEP 701 f-strings).  PYTHON is an interpreter that has sweap's
requirements; `--make-venv DIR` makes one with the versions this corpus was generated with (VENV_PACKAGES).

  script/gen_sweap_hes.py [--src DIR] [--out DIR] [--python PY] [--jobs N] [--translate-timeout S]
                          [--timeout S] [--only NAME.prog ...] [--translate-only]
                          [--progs DIR] [--expected FILE]
  script/gen_sweap_hes.py --make-venv DIR [--base-python PY]

--progs DIR reads the .prog games from the flat directory DIR instead of sweap's benchmarks/sweap/ (sweap's translator,
from --src, still runs them): Heim's thesis artifact carries 22 such games of its own, named
`cav25-azzopardi-<name>.prog` and `tacas16-neider-game-<name>.prog`, written in an earlier version of sweap's format
than the games of the pinned sweap commit (no completion attribute, below; five also differ in their transitions from
the pinned commit's game of that name).  Each output keeps its source's base name (`<name>.issy`, `<name>.hes`),
`--only` takes those base names with `.prog`, and the labels come from --expected (columns as script/issy_expected.txt).
sweap's translator refuses a game with overlapping guards on two transitions of one location ("Found
non-deterministic transitions with overlapping guards"); that is its reading of the format, and such a game gets no
.issy (the thesis's reversible-lane-r and -u, whose two lanes' updates are separate transitions there).
That earlier format has no completion attribute: sweap completed a location's uncovered inputs by stuttering (its
`complete_transitions_stutter_explicit`).  sweap's commit 2a6d40b (2026-04-24) introduced the attribute and added
`[completion=stutter]` to its own games in the same commit, and the pinned sweap commit refuses a game with an
incompletely covered location that states no attribute ("Specify TRANSITIONS [completion=stutter] or ...").  So a
--progs game whose TRANSITIONS section states no attribute is read from a copy with `TRANSITIONS [completion=stutter]`,
the rewrite that commit made, and its .issy starts with a comment saying so.  For 16 of the thesis's 22 games the
rewritten copy is byte-identical to the pinned sweap commit's game of the same name.
The alternative it beat is the thesis artifact's own sed translator (translate-sweap-2-issy.sh), which sends an
uncovered input to a losing sink, i.e. `[completion=lose]`: another game, and not the reading of the format's author.

Run from the repository root.  Nothing outside OUT is written (and DIR for --make-venv).  Exit status 0 when every
source has a record, 1 when a step could not run, 2 on a usage error.
"""

import argparse
import concurrent.futures
import fcntl
import os
import re
import subprocess
import sys
import tempfile
import time

SRC = 'benchmarks/upstream/sweap'
OUT = 'benchmarks/muCLP/issy-sweap'
EXPECTED = 'script/sweap_expected.txt'
MARK = 'issy version of the problem:'

# The interpreter packages of the generation of 2026-11-14 (Python 3.12.16): the core pins of the pinned commit's
# requirements.txt, and psutil.  Its docker and PyYAML pins serve sweap's SemML launcher, which the translation
# never imports, and are left out.
VENV_PACKAGES = ['graphviz==0.21', 'parsec==3.17', 'sympy==1.14.0', 'TatSu==5.24.0', 'z3-solver==5.3.3.0',
                 'PySMT==0.9.6', 'setuptools==84.2.1', 'psutil==7.2.2']

SPOT_STUB = '''# sweap imports spot only for its ISSY-input reductions; --translate issy must never call it.
def __getattr__(name):
    raise RuntimeError("spot stub: spot." + name + " was called")
'''

SHIM = '''# Runs sweap's src/main.py with pySMT's "msat" solver name served by Z3 (MathSAT is not installed;
# sweap asks msat only for satisfiability of the guards it parses).
import sys, runpy, warnings
warnings.filterwarnings("ignore")
from pysmt.environment import get_env
f = get_env().factory
f._all_solvers
from pysmt.solvers.z3 import Z3Solver
f._all_solvers["msat"] = Z3Solver
main = sys.argv[1]; sys.argv = sys.argv[1:]
runpy.run_path(main, run_name="__main__")
'''


def out_name(rel):
    """sweap-<family>--<name> for benchmarks/sweap/<family>/<name>.prog (a nested family joined by _)."""
    d, b = os.path.dirname(rel), os.path.basename(rel)[:-len('.prog')]
    return f'sweap-{d.replace("/", "_")}--{b}'


def translate(rel, src, out, python, shim_dir, timeout, progs=None):
    """Translate one game.  rel is relative to sweap's benchmarks/sweap/, or, with progs (an absolute
    directory), a base name in progs, whose output keeps that name."""
    name = rel[:-len('.prog')] if progs else out_name(rel)
    prog = os.path.join(progs, rel) if progs else os.path.join('benchmarks/sweap', rel)
    note = None
    if progs:
        text = open(prog, encoding='utf-8').read()
        stuttered = re.sub(r'\bTRANSITIONS\s*\{', 'TRANSITIONS [completion=stutter]{', text, count=1)
        if stuttered != text:
            prog = os.path.join(shim_dir, rel)  # the shim directory is private to this run
            with open(prog, 'w', encoding='utf-8') as f:
                f.write(stuttered)
            note = ('// gen_sweap_hes.py --progs: read with TRANSITIONS [completion=stutter], the completion the'
                    ' .prog format implied before sweap 2a6d40b\n')
    log = os.path.join(out, 'translate', name + '.out')
    err = os.path.join(out, 'translate', name + '.err')
    env = dict(os.environ, PYTHONPATH=os.pathsep.join([os.path.join(os.path.abspath(src), 'src'), shim_dir]))
    t0 = time.monotonic()
    with open(log, 'wb') as fo, open(err, 'wb') as fe:
        try:
            p = subprocess.run([python, os.path.join(shim_dir, 'run_sweap.py'), 'src/main.py',
                                '--p', prog, '--translate', 'issy'],
                               cwd=src, env=env, stdout=fo, stderr=fe, stdin=subprocess.DEVNULL,
                               timeout=timeout, start_new_session=True)
            rc = p.returncode
        except subprocess.TimeoutExpired:
            rc = 124
    secs = time.monotonic() - t0
    size = 0
    if rc == 0:
        lines = open(log, encoding='utf-8', errors='replace').read().split('\n')
        k = next((i for i, l in enumerate(lines) if l.startswith(MARK)), None)
        if k is not None:
            with open(os.path.join(out, 'issy', name + '.issy'), 'w', encoding='utf-8') as f:
                f.write((note or '') + '\n'.join(lines[k + 2:]))
            size = os.path.getsize(os.path.join(out, 'issy', name + '.issy'))
    return name, rel, rc, secs, size


def make_venv(d, base):
    if os.path.exists(d):
        print(f'gen_sweap_hes: refusing: {d} exists', file=sys.stderr)
        return 2
    for cmd in ([base, '-m', 'venv', d], [os.path.join(d, 'bin', 'pip'), 'install', '-q'] + VENV_PACKAGES):
        if subprocess.run(cmd).returncode != 0:
            print(f'gen_sweap_hes: --make-venv failed at: {" ".join(cmd)}', file=sys.stderr)
            return 1
    print(f'gen_sweap_hes: made {d}; run with --python {os.path.join(d, "bin", "python")}')
    return 0


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--src', default=SRC)
    ap.add_argument('--out', default=OUT)
    ap.add_argument('--python', default=os.environ.get('SWEAP_PYTHON', 'python3'))
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--translate-timeout', type=float, default=600.0)
    ap.add_argument('--timeout', type=float, default=1800.0, help='seconds per issy call (gen_issy_hes.py)')
    ap.add_argument('--only', nargs='*', help='.prog paths relative to benchmarks/sweap/ (base names with --progs)')
    ap.add_argument('--progs', metavar='DIR', help='read the .prog games from this flat directory')
    ap.add_argument('--expected', default=EXPECTED)
    ap.add_argument('--translate-only', action='store_true')
    ap.add_argument('--make-venv', metavar='DIR')
    ap.add_argument('--base-python', default='python3.12')
    a = ap.parse_args(argv)
    if a.make_venv:
        return make_venv(a.make_venv, a.base_python)
    bench = os.path.join(a.src, 'benchmarks', 'sweap')
    if not os.path.isdir(bench):
        print(f'gen_sweap_hes: {bench} is missing: script/fetch_benchmarks.sh sweap', file=sys.stderr)
        return 2
    if a.progs:
        if not os.path.isdir(a.progs):
            print(f'gen_sweap_hes: {a.progs} is missing', file=sys.stderr)
            return 2
        a.progs = os.path.abspath(a.progs)
        progs = sorted(f for f in os.listdir(a.progs) if f.endswith('.prog'))
    else:
        progs = sorted(os.path.relpath(os.path.join(r, f), bench)
                       for r, _, fs in os.walk(bench) for f in fs if f.endswith('.prog'))
    if a.only:
        missing = sorted(set(a.only) - set(progs))
        if missing:
            print(f'gen_sweap_hes: not sources: {" ".join(missing)}', file=sys.stderr)
            return 2
        progs = [p for p in progs if p in a.only]
    for d in ('issy', 'translate'):
        os.makedirs(os.path.join(a.out, d), exist_ok=True)
    with tempfile.TemporaryDirectory() as shim:
        with open(os.path.join(shim, 'spot.py'), 'w') as f:
            f.write(SPOT_STUB)
        with open(os.path.join(shim, 'run_sweap.py'), 'w') as f:
            f.write(SHIM)
        rows = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
            futs = [ex.submit(translate, p, a.src, a.out, a.python, shim, a.translate_timeout, a.progs)
                    for p in progs]
            for fut in concurrent.futures.as_completed(futs):
                r = fut.result()
                rows.append(r)
                print(f'gen_sweap_hes: translated {r[1]}\trc={r[2]}\t{r[4]} bytes', file=sys.stderr, flush=True)
    rows.sort()
    # --only runs into one OUT (a driver capping each translation's memory separately) merge their rows into
    # TRANSLATE.tsv under a lock, an earlier row of the same source being replaced
    path = os.path.join(a.out, 'TRANSLATE.tsv')
    with open(path + '.lock', 'w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        table = {n: f'{n}\t{rel}\t{rc}\t{secs:.1f}\t{size}' for n, rel, rc, secs, size in rows}
        if a.only and os.path.exists(path):
            with open(path, encoding='utf-8') as f:
                for line in f:
                    if not line.startswith('#'):
                        table.setdefault(line.split('\t', 1)[0], line.rstrip('\n'))
        tmp = f'{path}.{os.getpid()}.tmp'
        with open(tmp, 'w', encoding='utf-8') as f:
            f.write(f'# python: {a.python}\n# name\tprog\trc\tseconds\tissy_bytes\n')
            for n in sorted(table):
                f.write(table[n] + '\n')
        os.replace(tmp, path)
    ok = [n + '.issy' for n, _, rc, _, size in rows if rc == 0 and size > 0]
    print(f'gen_sweap_hes: translated {len(ok)} of {len(rows)}', file=sys.stderr)
    if a.translate_only or not ok:
        print('DONE')
        return 0 if ok or not rows else 1
    here = os.path.dirname(os.path.abspath(__file__))
    cmd = [sys.executable, '-I', os.path.join(here, 'gen_issy_hes.py'), '--src', os.path.join(a.out, 'issy'),
           '--out', a.out, '--expected', a.expected, '--jobs', str(a.jobs), '--timeout', str(a.timeout)]
    if a.only:
        cmd += ['--only'] + ok
    return subprocess.run(cmd).returncode


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
