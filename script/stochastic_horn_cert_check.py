#!/usr/bin/env python3
"""stochastic_horn_cert_check.py [options] QHES CERT -- recheck and normalise a printed stochastic Horn invariant.

CERT is the stderr of a proving run (or any file holding its lines): the lines that begin
`[stochastic-horn certificate]`, i.e. a line `pred=NAME arity=K ... args=x0:a,...` for each function, followed by its
pieces, each carrying `smt_guard=<SMT-LIB formula>` and `smt_value=<SMT-LIB term>` over the variables x0 .. x(K-1)
(tab-separated fields).  The pieces are read as the conditional `if g_1 then v_1 else ... else v_k`.

(a) Recheck, independent of the run that printed it: the solver binary is run on QHES with the pieces substituted for
    the functions (environment QFL_AFFINE_TEMPLATE_DIAG=check), which asks Z3 that the guards cover every state, that
    every value is non-negative, that the pieces are a pre-fixed point of the system (suprema read as universals,
    draws integrated in closed form) and that the check's threshold holds at its arguments.  By Park's induction
    `valid` proves the bound.  The binary's line `cert_check: valid|invalid|unknown (...)` is reported as it is.
(b) Normalisation, with the z3 binary: pieces with an unsatisfiable guard are dropped; for a function of one argument
    the line is cut at every breakpoint of the (linear) guards, each cell takes the value of the first piece whose
    guard holds there, and consecutive cells whose values are the same expression (z3: equal for every x) are merged,
    so the count is the number of maximal intervals carrying one expression (a printed piece whose guard is a union
    of separated intervals counts once per interval; `expressions=` counts the distinct values); for more arguments pieces with the same
    expression are merged into one (adjacency is not checked there, so the count is a lower bound on the
    connected pieces), and so are they for one argument when a guard is not linear.

Output: `route: <the certificate's route=, or none>`, `check: <the binary's line>`, one `pred=` line per function (raw, non-empty and merged counts, and the
merged guards), `pieces_raw=N pieces_merged=M`, and `DONE`.  Exit 0 when it ran to DONE, whatever the verdict.

Options: --main EXE (default ./_build/default/main.exe), --config (default config/solver/muval_qfl_native_deg1.json),
--prefix 'CMD ...' (a wrapper such as a memory-capped runner, split on blanks), --timeout S (Z3 budget per obligation,
default 60), --z3 Z3 (default z3), --no-check (normalisation only).  Run from the repository root."""
import argparse, os, re, shlex, subprocess, sys, tempfile
from fractions import Fraction

TAG = '[stochastic-horn certificate]'


def parse_cert(path):
    """([(name, arity, [(guard, value)])] in file order, the route= line's route or None)"""
    preds = []
    route = None
    for line in open(path, errors='replace'):
        if not line.startswith(TAG):
            continue
        body = line[len(TAG):].rstrip('\n')
        r = re.match(r'\s*route=(\S+)', body)
        if r:
            route = r.group(1)
        m = re.match(r'\s*pred=(\S+)\s+arity=(\d+)', body)
        if m:
            preds.append((m.group(1), int(m.group(2)), []))
            continue
        fields = dict(f.split('=', 1) for f in body.split('\t') if f.startswith(('smt_guard=', 'smt_value=')))
        if 'smt_guard' in fields and 'smt_value' in fields:
            if not preds:
                sys.exit('stochastic_horn_cert_check: a piece before any pred= line in %s' % path)
            preds[-1][2].append((fields['smt_guard'].strip(), fields['smt_value'].strip()))
    return preds, route


# ---- s-expressions and exact evaluation (for the one-argument cells) ----

def sexp(s):
    toks = re.findall(r'\(|\)|[^\s()]+', s)
    pos = 0

    def rd():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t == '(':
            xs = []
            while toks[pos] != ')':
                xs.append(rd())
            pos += 1
            return xs
        return t
    e = rd()
    if pos != len(toks):
        raise ValueError('trailing tokens in ' + s)
    return e


def num(a):
    return Fraction(a)


def ev_term(e, env):
    if isinstance(e, str):
        return env[e] if e in env else num(e)
    op, args = e[0], [ev_term(a, env) for a in e[1:]]
    if op == '-' and len(args) == 1:
        return -args[0]
    if op == 'ite':
        raise ValueError('ite')
    acc = args[0]
    for b in args[1:]:
        acc = acc + b if op == '+' else acc - b if op == '-' else acc * b if op == '*' else acc / b
    return acc


def ev_fml(e, env):
    if e == 'true':
        return True
    if e == 'false':
        return False
    op = e[0]
    if op == 'and':
        return all(ev_fml(a, env) for a in e[1:])
    if op == 'or':
        return any(ev_fml(a, env) for a in e[1:])
    if op == 'not':
        return not ev_fml(e[1], env)
    if op == '=>':
        return (not ev_fml(e[1], env)) or ev_fml(e[2], env)
    a, b = ev_term(e[1], env), ev_term(e[2], env)
    return {'=': a == b, '<=': a <= b, '>=': a >= b, '<': a < b, '>': a > b}[op]


def atoms(e, out):
    if isinstance(e, list) and e and e[0] in ('=', '<=', '>=', '<', '>'):
        out.append(e)
    elif isinstance(e, list):
        for a in e[1:]:
            atoms(a, out)


def breakpoints(guards, var):
    """the points where an atom of a guard, linear in var, changes sign"""
    pts = set()
    for g in guards:
        acc = []
        atoms(sexp(g), acc)
        for a in acc:
            d0 = ev_term(a[1], {var: Fraction(0)}) - ev_term(a[2], {var: Fraction(0)})
            d1 = ev_term(a[1], {var: Fraction(1)}) - ev_term(a[2], {var: Fraction(1)})
            d2 = ev_term(a[1], {var: Fraction(2)}) - ev_term(a[2], {var: Fraction(2)})
            slope = d1 - d0
            if d2 - d1 != slope:
                raise ValueError('a guard atom not linear in %s' % var)
            if slope != 0:
                pts.add(-d0 / slope)
    return sorted(pts)


# ---- z3 ----

def z3_unsat(z3, decls, assertion, timeout):
    script = decls + '(assert %s)\n(check-sat)\n' % assertion
    try:
        r = subprocess.run([z3, '-in', '-T:%d' % timeout], input=script, capture_output=True, text=True,
                           timeout=timeout + 10)
        out = r.stdout.strip().splitlines()
        if not out:
            return None
        return True if out[0] == 'unsat' else False if out[0] == 'sat' else None
    except subprocess.TimeoutExpired:
        return None


def decls_of(arity):
    return ''.join('(declare-const x%d Real)\n' % i for i in range(arity))


def same_expr(z3, arity, v1, v2, timeout):
    if v1 == v2:
        return True
    return z3_unsat(z3, decls_of(arity), '(not (= %s %s))' % (v1, v2), timeout) is True


def normalise(z3, name, arity, pieces, timeout):
    nonempty = [(g, v) for g, v in pieces
                if z3_unsat(z3, decls_of(arity), g, timeout) is not True]
    pts = None
    if arity == 1 and nonempty:
        try:
            pts = breakpoints([g for g, _ in nonempty], 'x0')
        except (ValueError, ZeroDivisionError, KeyError):
            pts = None  # a non-linear guard: the cells are not intervals; value classes below
    if pts is not None:
        var = 'x0'
        samples = []
        if not pts:
            samples = [('(-inf,inf)', Fraction(0))]
        else:
            samples.append(('(-inf,%s)' % pts[0], pts[0] - 1))
            for i, p in enumerate(pts):
                samples.append(('[%s]' % p, p))
                hi = pts[i + 1] if i + 1 < len(pts) else None
                samples.append(('(%s,%s)' % (p, hi if hi is not None else 'inf'), (p + hi) / 2 if hi is not None else p + 1))
        cells = []
        for label, x in samples:
            idx = next((i for i, (g, _) in enumerate(nonempty) if ev_fml(sexp(g), {var: x})), None)
            cells.append((label, idx))
        runs = []
        for label, idx in cells:
            if runs and idx is not None and runs[-1][1] is not None and \
                    same_expr(z3, arity, nonempty[runs[-1][1]][1], nonempty[idx][1], timeout):
                runs[-1][0].append(label)
            else:
                runs.append(([label], idx))
        merged = [(' u '.join(ls) if len(ls) <= 2 else '%s .. %s' % (ls[0], ls[-1]),
                   nonempty[i][1] if i is not None else 'UNCOVERED') for ls, i in runs]
        return nonempty, merged, 'intervals'
    classes = []
    for g, v in nonempty:
        for c in classes:
            if same_expr(z3, arity, c[1], v, timeout):
                c[0].append(g)
                break
        else:
            classes.append(([g], v))
    merged = [('(or %s)' % ' '.join(gs) if len(gs) > 1 else gs[0], v) for gs, v in classes]
    return nonempty, merged, ('value classes (adjacency not checked)' if arity != 1
                              else 'value classes (a guard is not linear; adjacency not checked)')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('qhes')
    ap.add_argument('cert')
    ap.add_argument('--main', default='./_build/default/main.exe')
    ap.add_argument('--config', default='config/solver/muval_qfl_native_deg1.json')
    ap.add_argument('--prefix', default='')
    ap.add_argument('--timeout', type=int, default=60)
    ap.add_argument('--z3', default='z3')
    ap.add_argument('--no-check', action='store_true')
    a = ap.parse_args()
    preds, route = parse_cert(a.cert)
    print('route: %s' % (route or 'none'))
    if not preds:
        print('check: none (no pred= line in the certificate: the run printed no invariant)')
        print('pieces_raw=0 pieces_merged=0')
        print('DONE')
        return
    if a.no_check:
        print('check: not run (--no-check)')
    else:
        with tempfile.TemporaryDirectory(prefix='shcert_') as d:
            side = os.path.join(d, 'pieces.tsv')
            with open(side, 'w') as f:
                for name, k, ps in preds:
                    for g, v in ps:
                        f.write('%s\t%d\t%s\t%s\n' % (name, k, g, v))
            env = dict(os.environ, QFL_AFFINE_TEMPLATE_DIAG='check', QFL_AFFINE_TEMPLATE_DIAG_CERT=side,
                       QFL_AFFINE_TEMPLATE_DIAG_ONLY='1', QFL_AFFINE_TEMPLATE_DIAG_TIMEOUT=str(a.timeout))
            cmd = shlex.split(a.prefix) + [a.main, '-c', a.config, '-p', 'qfl', a.qhes]
            r = subprocess.run(cmd, env=env, capture_output=True, text=True)
            line = next((l for l in r.stderr.splitlines() if l.startswith('cert_check: ')), None)
            print('check: ' + (line[len('cert_check: '):] if line else
                                'none (no cert_check line; exit %d; stderr tail: %s)'
                                % (r.returncode, ' | '.join(r.stderr.strip().splitlines()[-2:]))))
    raw = merged_n = 0
    for name, k, ps in preds:
        nonempty, merged, how = normalise(a.z3, name, k, ps, a.timeout)
        raw += len(ps)
        merged_n += len(merged)
        classes = []
        for _, v in merged:
            if not any(same_expr(a.z3, k, c, v, a.timeout) for c in classes):
                classes.append(v)
        print('pred=%s arity=%d raw=%d nonempty=%d merged=%d expressions=%d (%s)'
              % (name, k, len(ps), len(nonempty), len(merged), len(classes), how))
        for g, v in merged:
            print('  %s -> %s' % (g, v))
    print('pieces_raw=%d pieces_merged=%d' % (raw, merged_n))
    print('DONE')


if __name__ == '__main__':
    main()
