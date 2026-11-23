#!/usr/bin/env python3
"""Generate the muCLP (`.hes`) inputs of Syntheos's LTLt benchmarks through issy.

Syntheos (Rodriguez, Gorostiaga and Sanchez, CAV 2025; github.com/imdea-software/syntheos at 38268e41, no
licence) writes its specifications as `.yaml` (`property` and `variables`).  This script translates each fetched
specification (`script/fetch_benchmarks.sh syntheos-cav25` places them in benchmarks/upstream/syntheos) into the
issy format, OUT/issy/syntheos-<directory under specs/, / as ->--<name>.issy, and then runs script/gen_issy_hes.py
--src OUT/issy --out OUT --expected script/tslmt_expected.txt.  With --thesis it reads the 41 copies in Heim's
thesis artifact instead (`script/fetch_benchmarks.sh heim-thesis-rodriguez`, names thesis-<name>.issy, default OUT
benchmarks/muCLP/issy-thesis-rodriguez).

  script/gen_ltlt_issy.py [--thesis] [--src DIR] [--out DIR] [--jobs N] [--timeout S] [--only NAME ...]
                          [--translate-only]
  script/gen_ltlt_issy.py --one SRC.yaml OUT.issy     translate one file: exit 0 written, 1 refused, 2 usage


Reads the YAML with yaml.safe_load and every `[...]` atom with Python's `ast.parse` (a parse, never an
evaluation).  The syntax and semantics followed are Syntheos's at 38268e41 (syntheos/ltl_parser.py):

  * temporal operators F G X ! (unary, binding tightest, right), & and | (ONE precedence level, left
    associative: `a | b & c` is `(a | b) & c`), and -> <-> W R (one lower level, left associative); no U.
    The output is fully parenthesised, so issy's TLSF-like precedence never decides anything.
  * an atom `[e]` is a Python expression over Int variables, evaluated by Z3: `==` `!=` `<` `<=` `>` `>=`,
    `+` `-` `*` (unary minus too); `/` and `%` are refused (Z3's Int division is not issy's printer's).
  * `y(x)` is x's value one step earlier, `y(y(x))` two steps, and Syntheos itself refuses a `y` nested
    deeper than the `X` operators around it (checkFetchLevel), so a fetched value is always defined.
  * at each step the environment chooses its variables, then the system chooses its own, seeing them.

issy's formula semantics (RPLTL, Heim and Dimitrova, POPL 2025) has the same turn order: inputs are read,
then the system sets the next state x'.  So
  system variable x       -> x'   (the value chosen at this step)
  y(x), x a system var    -> x    (the state: the value chosen one step earlier)
  y^k(x), system, k >= 2  -> h{k-1}_x, a state copy chain: h1_x' = x, h{j+1}_x' = h{j}_x
  environment variable e  -> e    (the input of this step)
  y^k(e), k >= 1          -> h{k}_e, a state copy chain: h1_e' = e, h{j+1}_e' = h{j}_e
and each copy is an `assert G [h' = src]`.  The copies are new state variables the original
specification does not mention, so a strategy of either game extends to or restricts from the other.
Initial values (issy quantifies the initial state universally) are never read: every fetched variable is
under as many X as fetches, so it is read only after the copies have been set.

The translation is this file's own; Heim's thesis artifact's sed script
translator/translators/translate-ltlmt-2-issy.sh (read, not run) does the same mapping for depth-1 fetches
of system variables and all fetches of inputs, but passes the formula through with issy's precedence and
does not tokenise variable names (a system variable that is a prefix of another before a digit is primed
inside it), so it is not used.

Refused (nothing written): a non-Int variable, a variable declared twice with different owners, extra
YAML keys other than `property` and `variables` (Syntheos options whose semantics this file does not
model), `/` `%` or another unsupported operator in an atom, and a fetch deeper than its X nesting.
"""
import argparse
import ast
import os
import re
import subprocess
import sys

import yaml


class Refused(Exception):
    pass


# ---- temporal layer (Syntheos's ply grammar, transcribed) -------------------------------------------
TOK = re.compile(r'\s*(?:(\[[^\]]*\])|(<->|->|[FGXWR!&|()]))')


def tokenize(s):
    out, i = [], 0
    s = s.rstrip()
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            if s[i:].strip() == '':
                break
            raise Refused(f'illegal character in property at {s[i:i+15]!r}')
        i = m.end()
        out.append(('ATOM', m.group(1)) if m.group(1) else ('OP', m.group(2)))
    return out


LOW = {'->', '<->', 'W', 'R'}
MID = {'&', '|'}
UN = {'F', 'G', 'X', '!'}


def parse_formula(toks):
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else ('EOF', None)

    def eat():
        t = peek()
        pos[0] += 1
        return t

    def unary():
        t = eat()
        if t[0] == 'ATOM':
            return ('atom', t[1][1:-1])
        if t == ('OP', '('):
            e = low()
            if eat() != ('OP', ')'):
                raise Refused('unbalanced parentheses in property')
            return e
        if t[0] == 'OP' and t[1] in UN:
            return (t[1], unary())
        raise Refused(f'unexpected token {t[1]!r} in property')

    def mid():
        e = unary()
        while peek()[0] == 'OP' and peek()[1] in MID:
            op = eat()[1]
            e = (op, e, unary())
        return e

    def low():
        e = mid()
        while peek()[0] == 'OP' and peek()[1] in LOW:
            op = eat()[1]
            e = (op, e, mid())
        return e

    e = low()
    if peek()[0] != 'EOF':
        raise Refused(f'trailing token {peek()[1]!r} in property')
    return e


# ---- atom layer ------------------------------------------------------------------------------------
def fetch_rewrite(s):
    """Syntheos's own pre-pass: y(...) -> FETCH_..., innermost last (ltl_parser.replace_expressions)."""
    while re.search(r'y\((.*?)\)', s):
        s = re.sub(r'y\((.*?)\)', r'FETCH_\1', s, count=1)
    return s


class Atoms:
    def __init__(self, owner):
        self.owner = owner           # name -> 'system' | 'environment'
        self.copies = {}             # (var, depth) -> state name

    def var(self, name, xdepth):
        k = 0
        while name.startswith('FETCH_'):
            name, k = name[6:], k + 1
        if name not in self.owner:
            raise Refused(f'unknown identifier {name!r} in an atom')
        if k > xdepth:
            raise Refused(f'y^{k}({name}) under only {xdepth} X')
        if self.owner[name] == 'system':
            if k == 0:
                return name + "'"
            if k == 1:
                return name
            return self.copy(name, k - 1)
        return name if k == 0 else self.copy(name, k)

    def copy(self, name, j):
        for i in range(1, j + 1):
            self.copies.setdefault((name, i), f'h{i}_{name}')
        return f'h{j}_{name}'

    def term(self, n, xd):
        if isinstance(n, ast.Name):
            return self.var(n.id, xd)
        if isinstance(n, ast.Constant) and isinstance(n.value, int) and not isinstance(n.value, bool):
            return str(n.value) if n.value >= 0 else f'(0 - {-n.value})'
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return f'(0 - {self.term(n.operand, xd)})'
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.UAdd):
            return self.term(n.operand, xd)
        if isinstance(n, ast.BinOp):
            op = {ast.Add: '+', ast.Sub: '-', ast.Mult: '*'}.get(type(n.op))
            if op is None:
                raise Refused(f'unsupported arithmetic operator {type(n.op).__name__} in an atom')
            return f'({self.term(n.left, xd)} {op} {self.term(n.right, xd)})'
        raise Refused(f'unsupported term {ast.dump(n)[:60]} in an atom')

    def atom(self, text, xd):
        try:
            tree = ast.parse(fetch_rewrite(text).strip(), mode='eval').body
        except SyntaxError as e:
            raise Refused(f'atom [{text.strip()}] does not parse: {e.msg}')
        if not isinstance(tree, ast.Compare) or len(tree.ops) != 1:
            raise Refused(f'atom [{text.strip()}] is not a single comparison')
        l, r = self.term(tree.left, xd), self.term(tree.comparators[0], xd)
        op = type(tree.ops[0])
        if op is ast.NotEq:
            return f'(! [{l} = {r}])'
        sym = {ast.Eq: '=', ast.Lt: '<', ast.LtE: '<=', ast.Gt: '>', ast.GtE: '>='}.get(op)
        if sym is None:
            raise Refused(f'unsupported comparison in atom [{text.strip()}]')
        return f'[{l} {sym} {r}]'


def emit(f, atoms, xd=0):
    k = f[0]
    if k == 'atom':
        return atoms.atom(f[1], xd)
    if k in UN:
        sub = emit(f[1], atoms, xd + (k == 'X'))
        return f'({k} {sub})'
    a, b = emit(f[1], atoms, xd), emit(f[2], atoms, xd)
    op = {'&': '&&', '|': '||'}.get(k, k)
    return f'({a} {op} {b})'


def translate(path):
    with open(path, encoding='utf-8') as fh:
        d = yaml.safe_load(fh)
    extra = set(d) - {'property', 'variables'}
    if extra:
        raise Refused('Syntheos options not modelled: ' + ', '.join(sorted(extra)))
    owner = {}
    for v in d['variables']:
        if v.get('type') != 'Int':
            raise Refused(f'variable {v.get("name")} of type {v.get("type")}')
        if v['name'] in owner and owner[v['name']] != v['owner']:
            raise Refused(f'variable {v["name"]} declared with two owners')
        if v['owner'] not in ('system', 'environment'):
            raise Refused(f'owner {v["owner"]}')
        owner[v['name']] = v['owner']
    dups = sorted({v['name'] for v in d['variables'] if [w['name'] for w in d['variables']].count(v['name']) > 1})
    tree = parse_formula(tokenize(fetch_rewrite(str(d['property']))))
    atoms = Atoms(owner)
    body = emit(tree, atoms)
    lines = []
    for n in owner:
        lines.append(f'{"input" if owner[n] == "environment" else "state"} int {n}')
    for (n, i), h in sorted(atoms.copies.items()):
        lines.append(f'state int {h}')
    out = [f'// Translated by gen_ltlt_issy.py from Syntheos (github.com/imdea-software/syntheos, 38268e41),',
           f'// {source_label(path)} (no licence in the repository).',
           '// System variable x -> x\' (set this step); y(x) -> x; y^k(x) -> h{k-1}_x; input e -> e, y^k(e) -> h{k}_e;',
           '// each copy h is set by an `assert G [h\' = ...]`.  Fully parenthesised with Syntheos\'s precedence',
           '// (& and | one level, left associative; -> <-> W R below them, left associative).']
    if dups:
        out.append('// Variables declared twice with the same owner in the source: ' + ', '.join(dups))
    out += lines + ['', 'formula {', f'  assert {body}']
    for (n, i), h in sorted(atoms.copies.items()):
        src = (n if owner[n] == 'environment' else n) if i == 1 else f'h{i-1}_{n}'
        out.append(f"  assert G [{h}' = {src}]")
    out.append('}')
    return '\n'.join(out) + '\n'


SRC = 'benchmarks/upstream/syntheos'
OUT = 'benchmarks/muCLP/issy-syntheos'
THESIS_SRC = 'benchmarks/upstream/heim-thesis-rodriguez'
THESIS_OUT = 'benchmarks/muCLP/issy-thesis-rodriguez'
EXPECTED = 'script/tslmt_expected.txt'


def source_label(path):
    """The source's path as the header states it: below specs/ for Syntheos, the artifact's name for a thesis copy."""
    if 'specs/' in path:
        return path.rsplit('specs/', 1)[-1]
    return "Heim's thesis artifact (Zenodo 21706885) benchmarks/" + os.path.basename(path)


def one(src, dst):
    try:
        text = translate(src)
    except Refused as e:
        print(f'gen_ltlt_issy: refused {src}: {e}', file=sys.stderr)
        return 1
    with open(dst, 'w', encoding='utf-8') as f:
        f.write(text)
    return 0


def sources(src, thesis):
    if thesis:
        return {f'thesis-{f[:-5]}.issy': os.path.join(src, f)
                for f in sorted(os.listdir(src)) if f.endswith('.yaml')}
    specs = os.path.join(src, 'specs')
    out = {}
    for r, _, fs in sorted(os.walk(specs)):
        for f in sorted(fs):
            if f.endswith('.yaml'):
                sub = os.path.relpath(r, specs)
                out[f'syntheos-{sub.replace("/", "-")}--{f[:-5]}.issy'] = os.path.join(r, f)
    return out


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--thesis', action='store_true')
    ap.add_argument('--src')
    ap.add_argument('--out')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--timeout', type=float, default=1800.0, help='seconds per issy call (gen_issy_hes.py)')
    ap.add_argument('--only', nargs='*', help='output names (syntheos-...--NAME.issy, thesis-NAME.issy)')
    ap.add_argument('--translate-only', action='store_true')
    ap.add_argument('--one', nargs=2, metavar=('SRC', 'OUT'))
    a = ap.parse_args(argv)
    if a.one:
        return one(*a.one)
    src = a.src or (THESIS_SRC if a.thesis else SRC)
    out = a.out or (THESIS_OUT if a.thesis else OUT)
    if not os.path.isdir(src):
        print(f'gen_ltlt_issy: {src} is missing: script/fetch_benchmarks.sh '
              f'{"heim-thesis-rodriguez" if a.thesis else "syntheos-cav25"}', file=sys.stderr)
        return 2
    srcs = sources(src, a.thesis)
    if a.only:
        missing = sorted(set(a.only) - set(srcs))
        if missing:
            print(f'gen_ltlt_issy: not sources: {" ".join(missing)}', file=sys.stderr)
            return 2
        srcs = {k: v for k, v in srcs.items() if k in a.only}
    os.makedirs(os.path.join(out, 'issy'), exist_ok=True)
    rows = []
    for n, p in srcs.items():
        rows.append((n, os.path.relpath(p, src), one(p, os.path.join(out, 'issy', n))))
    with open(os.path.join(out, 'TRANSLATE.tsv'), 'w', encoding='utf-8') as f:
        f.write('# name\tsource\trc (0 translated, 1 refused)\n')
        for r in rows:
            f.write('\t'.join(map(str, r)) + '\n')
    ok = [n for n, _, rc in rows if rc == 0]
    print(f'gen_ltlt_issy: translated {len(ok)} of {len(rows)}', file=sys.stderr)
    if a.translate_only or not ok:
        print('DONE')
        return 0
    here = os.path.dirname(os.path.abspath(__file__))
    cmd = [sys.executable, '-I', os.path.join(here, 'gen_issy_hes.py'), '--src', os.path.join(out, 'issy'),
           '--out', out, '--expected', EXPECTED, '--jobs', str(a.jobs), '--timeout', str(a.timeout)]
    if a.only:
        cmd += ['--only'] + ok
    return subprocess.run(cmd).returncode


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
