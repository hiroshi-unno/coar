#!/usr/bin/env python3
"""Generate the muCLP (`.hes`) inputs of Temos's 16 TSL-MT benchmarks through issy.

Temos (Choi, Finkbeiner, Piskac and Santolucito, PLDI 2022; github.com/Barnard-PL-Labs/temos, branch
art-eval-pldi22, AGPL) writes its specifications in tsltools' TSL-MT; issy reads a dialect of it.  This script
translates each fetched specification (`script/fetch_benchmarks.sh temos-pldi22` places them in
benchmarks/upstream/temos-pldi22) into issy's dialect, OUT/tslmt/pldi22-temos-<class>-<name>.tslmt, and then runs
script/gen_issy_hes.py --src OUT/tslmt --out OUT --expected script/tslmt_expected.txt.

  script/gen_temos_tslmt.py [--src DIR] [--out DIR] [--jobs N] [--timeout S] [--only NAME ...] [--translate-only]
  script/gen_temos_tslmt.py --one SRC.tslmt OUT.tslmt     translate one file: exit 0 written, 1 refused, 2 usage

What differs between the dialects and how each difference is bridged:

  T1 declarations.  Temos declares nothing: a signal updated somewhere (`[x <- t]`) is a cell, any
     other signal an input.  issy wants `var SORT x` / `inp SORT x`.  The sort of a cell assigned only
     `True()`/`False()` is Bool; a signal used bare as a formula is a Bool input; every other signal is
     Int.  Temos's `//#RA#` tag is not what Temos executes (its SyGuS queries are `(set-logic LIA)` and
     its literal parser reads i32), so RA specifications are read over Int as well, and the header says so.
  T2 constants.  Temos writes integer constants `c<n>()` and Booleans `True()`/`False()`; issy writes
     `i<n>()` and `true`/`false`.  The theory symbols `add sub mul eq gt gte lt lte` are the same names.
  R2 unobservable cell.  A cell that occurs only as the target of its own updates (never inside a
     predicate or an update term) has a value nothing reads; TSL's update atoms are syntactic choices
     (exactly one of the cell's update terms, or the self-update, per step, in Temos and in issy alike),
     so replacing its distinct update terms by distinct integer constants and declaring it Int changes
     no atom's truth.  Applied only when the cell's update terms are not already theory terms (an
     uninterpreted constant such as `stop()`, or an input of uninterpreted sort such as `job1`).
  R3 uninterpreted unary predicate over a private input.  `p a`, where p is not a theory symbol and the
     input a occurs nowhere else after R2 (only as an argument of uninterpreted predicates), becomes
     a fresh Bool input `p_a`.  Under TSL's for-all-interpretations reading with a system that observes
     predicate evaluations (how Temos and tsltools solve TSL: predicates become LTL inputs), every
     sequence of truth values of the `p a` terms is produced by some interpretation and input stream
     (distinct values of a at every step), and nothing else observes a, so the two games have the same
     winner.  Under the Temos paper's equation (2) read literally (a strategy over input values only,
     blind to the interpretation) the rewritten game gives the system more information; the header says
     which reading the file follows.

Refused (nothing written): an uninterpreted constant or function that R2 does not remove, an
uninterpreted predicate that R3 does not cover, and a signal that is both a Bool cell and numeric.
The rewrites applied are listed in the output's header (comments after SPECIFICATION).

Run from the repository root.  Nothing outside OUT is written.
"""
import argparse
import os
import subprocess
import re
import sys

THEORY = {'add', 'sub', 'mul', 'eq', 'gt', 'gte', 'lt', 'lte'}
KEYWORDS = {'always', 'assume', 'guarantee', 'initially', 'G', 'F', 'X', 'U', 'W', 'R',
            'true', 'false'}
TOK = re.compile(r'\s*(?:([A-Za-z_]\w*)(\(\))?|(<->|->|&&|\|\||<-|[!\[\]();{}=]))')


def strip_comments(s):
    s = re.sub(r'/\*.*?\*/', ' ', s, flags=re.S)
    return re.sub(r'//[^\n]*', '', s)


def tokens(body):
    out, i = [], 0
    while i < len(body):
        m = TOK.match(body, i)
        if not m or m.end() == i:
            if body[i:].strip() == '':
                break
            raise ValueError(f'cannot tokenise at {body[i:i+20]!r}')
        i = m.end()
        if m.group(1):
            out.append(('id', m.group(1), bool(m.group(2))))
        else:
            out.append(('sym', m.group(3), False))
    return out


def analyse(body):
    toks = tokens(body)
    defs = set(re.findall(r'^\s*(\w+)\s*=(?!=)', body, flags=re.M))
    cells, upd_terms = set(), {}
    for m in re.finditer(r'\[\s*(\w+)\s*<-\s*([^\]]*?)\s*\]', body):
        cells.add(m.group(1))
        upd_terms.setdefault(m.group(1), set()).add(' '.join(m.group(2).split()))
    consts = {t[1] for t in toks if t[0] == 'id' and t[2]}
    apps, args, bare, targs = set(), set(), set(), set()
    ids = [k for k, t in enumerate(toks) if t[0] == 'id' and not t[2]]
    for k in ids:
        name = toks[k][1]
        if name in KEYWORDS or name in THEORY or name in defs:
            continue
        prev = toks[k - 1] if k > 0 else ('sym', '', False)
        prev2 = toks[k - 2] if k > 1 else ('sym', '', False)
        is_arg = (prev[0] == 'id' and prev[1] in THEORY) or \
                 (prev2[0] == 'id' and prev2[1] in THEORY and prev[0] == 'id')
        is_upd_target = prev == ('sym', '[', False)
        is_upd_term = prev == ('sym', '<-', False)
        nxt = toks[k + 1] if k + 1 < len(toks) else ('sym', '', False)
        if is_arg:
            targs.add(name)
        if is_arg or is_upd_target or is_upd_term:
            args.add(name) if not is_upd_target else None
            continue
        if nxt[0] == 'id' and not nxt[2] and nxt[1] not in KEYWORDS and nxt[1] not in THEORY:
            apps.add((name, nxt[1]))
            continue
        if prev[0] == 'id' and (prev[1], name) in apps:
            continue
        bare.add(name)
    return toks, defs, cells, upd_terms, consts, apps, args, bare, targs


def translate(src):
    text = open(src, encoding='utf-8').read()
    tag = 'RA' if '#RA#' in text else ('LIA' if '#LIA#' in text else 'none')
    body = strip_comments(text)
    toks, defs, cells, upd_terms, consts, apps, args, bare, targs = analyse(body)
    notes = []
    bare -= cells
    unint_consts = {c for c in consts if not re.fullmatch(r'c\d+|True|False', c)}
    signal_tokens = [t[1] for t in toks if t[0] == 'id' and not t[2]]

    # R2: unobservable cells whose update terms are not theory terms.
    def is_theory_term(t, inputs_ok):
        for w in re.findall(r'[A-Za-z_]\w*(?:\(\))?', t):
            if w.endswith('()'):
                if not re.fullmatch(r'c\d+\(\)|True\(\)|False\(\)', w):
                    return False
            elif w not in THEORY and w not in cells and w not in inputs_ok:
                return False
        return True
    for c in sorted(cells):
        terms = upd_terms[c]
        if all(is_theory_term(t, targs) for t in terms):
            continue
        n_target = len(re.findall(r'\[\s*' + re.escape(c) + r'\s*<-', body))
        n_occ = signal_tokens.count(c)
        if n_occ != n_target or any(c in t.split() for t in terms):
            continue
        mapping = {t: f'c{i}()' for i, t in enumerate(sorted(terms))}
        def sub(m, c=c, mapping=mapping):
            return f'[{c} <- {mapping[" ".join(m.group(1).split())]}]'
        text = re.sub(r'\[\s*' + re.escape(c) + r'\s*<-\s*([^\]]*?)\s*\]', sub, text)
        notes.append(f'R2 unobservable cell {c}: update terms ' +
                     ', '.join(f'{t} -> i{i}()' for i, t in enumerate(sorted(terms))) +
                     f'; {c} declared Int')
    if notes:
        body = strip_comments(text)
        toks, defs, cells, upd_terms, consts, apps, args, bare, targs = analyse(body)
        bare -= cells
        unint_consts = {c for c in consts if not re.fullmatch(r'c\d+|True|False', c)}
        signal_tokens = [t[1] for t in toks if t[0] == 'id' and not t[2]]

    # R3: uninterpreted unary predicates over private inputs.
    preds = {p for (p, _) in apps}
    fresh = {}
    for (p, a) in sorted(apps):
        if p in cells or a in cells:
            continue
        a_uses = signal_tokens.count(a)
        a_in_apps = sum(1 for k in range(1, len(toks)) if toks[k] == ('id', a, False)
                        and toks[k - 1][0] == 'id' and toks[k - 1][1] in preds)
        p_uses = signal_tokens.count(p)
        p_in_apps = sum(1 for k in range(len(toks) - 1) if toks[k] == ('id', p, False)
                        and toks[k + 1][0] == 'id' and not toks[k + 1][2])
        if a_uses == a_in_apps and p_uses == p_in_apps:
            fresh[(p, a)] = f'{p}_{a}'
    for (p, a), v in fresh.items():
        text = re.sub(r'\b' + re.escape(p) + r'\s+' + re.escape(a) + r'\b', v, text)
        notes.append(f'R3 uninterpreted predicate {p} {a} -> Bool input {v}')
    if fresh:
        body = strip_comments(text)
        toks, defs, cells, upd_terms, consts, apps, args, bare, targs = analyse(body)
        bare -= cells
        unint_consts = {c for c in consts if not re.fullmatch(r'c\d+|True|False', c)}

    refusals = []
    if unint_consts:
        refusals.append('uninterpreted constant(s) ' + ', '.join(sorted(c + '()' for c in unint_consts)))
    if apps:
        refusals.append('uninterpreted predicate/function application(s) ' +
                        ', '.join(f'{p} {a}' for p, a in sorted(apps)))
    if refusals:
        return None, '; '.join(refusals), tag

    bool_cells = {c for c in cells
                  if all(t in ('True()', 'False()') for t in upd_terms[c])}
    for c in cells:
        if c not in bool_cells and any(t in ('True()', 'False()') for t in upd_terms[c]):
            return None, f'cell {c} updated with both Booleans and other terms', tag
    inputs = (args | bare) - cells
    decls = []
    for v in sorted(inputs):
        decls.append(f'inp {"Bool" if v in bare else "Int"} {v}')
    for v in sorted(cells):
        decls.append(f'var {"Bool" if v in bool_cells else "Int"} {v}')
    out_body = re.sub(r'\bc(\d+)\(\)', r'i\1()', text)
    out_body = re.sub(r'\bTrue\(\)', 'true', out_body)
    out_body = re.sub(r'\bFalse\(\)', 'false', out_body)
    header = ['// Translated by gen_temos_tslmt.py from Temos (github.com/Barnard-PL-Labs/temos, branch',
              '// art-eval-pldi22, 6eb22b2f93), ' + src.rsplit('benchmarks/', 1)[-1] + ', GNU AGPL.',
              '// T1 declarations inferred (cells = updated signals); T2 c<n>() -> i<n>(), True()/False() -> true/false.',
              f'// Theory tag in the source: {tag}' +
              ('; read over Int, as Temos executes it (SyGuS in LIA, i32 literals).' if tag == 'RA' else '.')]
    header += ['// ' + n for n in notes]
    if any(n.startswith('R3') for n in notes):
        header.append('// R3 follows the reading of TSL in which the system observes predicate evaluations.')
    return '\n'.join(decls) + '\n\nSPECIFICATION\n' + '\n'.join(header) + '\n' + out_body, notes, tag


SRC = 'benchmarks/upstream/temos-pldi22'
OUT = 'benchmarks/muCLP/issy-temos'
EXPECTED = 'script/tslmt_expected.txt'


def one(src, dst):
    out, info, tag = translate(src)
    if out is None:
        print(f'gen_temos_tslmt: refused {src}: {info}', file=sys.stderr)
        return 1
    with open(dst, 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'gen_temos_tslmt: {src} -> {dst} ({tag}; rewrites: {"; ".join(info) if info else "none"})',
          file=sys.stderr)
    return 0


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[1])
    ap.add_argument('--src', default=SRC)
    ap.add_argument('--out', default=OUT)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--timeout', type=float, default=1800.0, help='seconds per issy call (gen_issy_hes.py)')
    ap.add_argument('--only', nargs='*', help='output names, pldi22-temos-<class>-<name>.tslmt')
    ap.add_argument('--translate-only', action='store_true')
    ap.add_argument('--one', nargs=2, metavar=('SRC', 'OUT'))
    a = ap.parse_args(argv)
    if a.one:
        return one(*a.one)
    bench = os.path.join(a.src, 'benchmarks')
    if not os.path.isdir(bench):
        print(f'gen_temos_tslmt: {bench} is missing: script/fetch_benchmarks.sh temos-pldi22', file=sys.stderr)
        return 2
    srcs = {}
    for cls in sorted(os.listdir(bench)):
        for name in sorted(os.listdir(os.path.join(bench, cls))):
            p = os.path.join(bench, cls, name, name + '.tslmt')
            if os.path.isfile(p):
                srcs[f'pldi22-temos-{cls}-{name}.tslmt'] = p
    if a.only:
        missing = sorted(set(a.only) - set(srcs))
        if missing:
            print(f'gen_temos_tslmt: not sources: {" ".join(missing)}', file=sys.stderr)
            return 2
        srcs = {k: v for k, v in srcs.items() if k in a.only}
    os.makedirs(os.path.join(a.out, 'tslmt'), exist_ok=True)
    rows = []
    for n, p in srcs.items():
        rc = one(p, os.path.join(a.out, 'tslmt', n))
        rows.append((n, os.path.relpath(p, a.src), rc))
    with open(os.path.join(a.out, 'TRANSLATE.tsv'), 'w', encoding='utf-8') as f:
        f.write('# name\tsource\trc (0 translated, 1 refused)\n')
        for r in rows:
            f.write('\t'.join(map(str, r)) + '\n')
    ok = [n for n, _, rc in rows if rc == 0]
    print(f'gen_temos_tslmt: translated {len(ok)} of {len(rows)}', file=sys.stderr)
    if a.translate_only or not ok:
        print('DONE')
        return 0
    here = os.path.dirname(os.path.abspath(__file__))
    cmd = [sys.executable, '-I', os.path.join(here, 'gen_issy_hes.py'), '--src', os.path.join(a.out, 'tslmt'),
           '--out', a.out, '--expected', EXPECTED, '--jobs', str(a.jobs), '--timeout', str(a.timeout)]
    if a.only:
        cmd += ['--only'] + ok
    return subprocess.run(cmd).returncode


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
