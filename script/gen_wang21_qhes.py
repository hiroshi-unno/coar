#!/usr/bin/env python3
"""Translate the benchmark programs of Wang, Sun, Fu, Chatterjee and Goharshady, "Quantitative Analysis of
Assertion Violations in Probabilistic Programs", PLDI 2021 (https://doi.org/10.1145/3453483.3454102), into stochastic
Horn questions: benchmarks/QFL/stochastic_horn/wang21/*.qhes, for `-p qfl -c config/solver/mucyc_stochastic_horn.json`.

Input: the programs of the paper's replication package ("Replication Package for Article: Quantitative Analysis of
Assertion Violations in Probabilistic Programs", https://doi.org/10.1145/3410310; the authors' files are under the MIT
licence, Copyright (c) 2021 Jinyi Wang), PLDI21/Benchmarks/<name>.txt, which `script/fetch_benchmarks.sh
wang21-pldi21` places (from a zip downloaded by hand) in SRC below, checked against pinned sha256s.  Each file is a
probabilistic transition system (PTS):

    <n>  then n lines "<var> <initial value>"
    <m>  then m lines "<sampling var> <lo> <hi>"          (unused by every program here; refused if used)
    "<location> # <invariant>"                           (the authors' invariants: not read)
    "<location> * <fork> * <guard>"                      (a guarded transition into a probabilistic fork)
    "<fork> * <location> * prob(<p>) * <update>"         (a branch of the fork; update "<x,y>:=<e1,e2>" or "x:=e")

starting at location `init`; `f` is the violated assertion and `t` a safe exit.

Translation.  Every location other than `f` and `t` becomes a least-fixpoint predicate over all program variables (as
reals: every reachable state is an integer, or a multiple of 1/20 (robot) or 1/10 (3DWalk), so the least fixed point at the
start is unchanged); its body is the chain of its guarded transitions, `if g1 then F1 else if g2 then F2 else 0.0`,
each fork `Fi` the constant-weight sum of its branches, which the stochastic Horn front end reads as one uniform draw.
The bad terminal is worth 1 and the other 0.  The question is an upper bound `Init <= c` on the probability of reaching
the bad terminal: `f` for the upper-bound benchmarks (paper's Table 1), `t` for the hardware benchmarks (Table 3, whose
lower bound L on reaching `f` becomes `Init <= 1 - L` on reaching `t`; those programs terminate almost surely).  Where
two guards of a location hold at once (only the final checks of RdAdder and Robot, at the boundary point), the branch
into the bad terminal is put first, so the boundary counts as a violation, as the paper's questions
(`X - E[X] >= d`) state it and as the authors' pre-fixed-point constraints, one per transition, require.

Labels.  The package holds no result files (its README: results are written only when the tool is run), so every
verdict suffix is decided by the exact value this script computes, never by the paper: by forward propagation of the
exact distribution over the PTS itself (finite acyclic systems), or by a closed form for the three programs where that
is impractical (u1dwalk: a finite cyclic chain, solved by its recurrence; m1dwalk: infinite, the generating function
of a first passage, in 80-digit decimals; robot: x - ex is the noise alone, a binomial), each after checking that the
parsed system has exactly the shape the closed form assumes.  Three kinds of file:

* `*_paper_bound_{valid,invalid}`: the paper's printed bound;
* `*_exact_value_valid` and `*_below_exact_value_invalid` (99/100 of the value): only for finite-horizon programs
  whose exact value, written as a quotient of integers, is at most EXACT_LIMIT digits long.

u2dwalk_* and u3dwalk_* (2DWalk, 3DWalk) are infinite-state with values far below 1e-200 and no exact value.  For them
this script computes a rigorous lower and upper bound on the value (see `walk2d_bounds`, `walk3d_bounds`) and emits only
the paper-bound file: `_invalid` when the paper's bound is below the lower bound, `_valid` when it is at least the upper
bound, and no verdict suffix (expected verdict unknown) when it lies between them.

Run from the repository root: python3 script/gen_wang21_qhes.py [--src DIR] [--manifest TSV] [--check]
(--manifest also writes one row per file: file, query, value, expected (valid, invalid or ? when unlabelled), source,
method; --check compares the generated text with the files on disk and writes nothing).
"""
import os
import sys
import textwrap
from math import gcd
from decimal import Decimal, getcontext, localcontext, ROUND_FLOOR
from fractions import Fraction as F
from math import comb, log10

sys.set_int_max_str_digits(0)

SRC = "benchmarks/QFL/stochastic_horn/wang21-src/Benchmarks"
OUT = "benchmarks/QFL/stochastic_horn/wang21"
EXACT_LIMIT = 10000  # decimal digits of numerator plus denominator for an exact-value pair
CITE = ("Wang, Sun, Fu, Chatterjee and Goharshady, Quantitative Analysis of Assertion Violations in Probabilistic\n"
        "   Programs, PLDI 2021, https://doi.org/10.1145/3453483.3454102")
ORIGIN = ("Translated by script/gen_wang21_qhes.py from PLDI21/Benchmarks/{file} of the paper's replication package\n"
          "   (https://doi.org/10.1145/3410310; MIT licence, Copyright (c) 2021 Jinyi Wang).")


# ------------------------------------------------------------------------------------------------ the PTS reader

def tokens(s):
    out, i = [], 0
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif c.isdigit() or c == '.':
            j = i
            while j < len(s) and (s[j].isdigit() or s[j] == '.'):
                j += 1
            out.append(('num', F(s[i:j])))
            i = j
        elif c.isalpha() or c == '_':
            j = i
            while j < len(s) and (s[j].isalnum() or s[j] == '_'):
                j += 1
            out.append(('id', s[i:j]))
            i = j
        elif s[i:i + 2] in ('<=', '>=', '=='):
            out.append(('op', s[i:i + 2]))
            i += 2
        else:
            out.append(('op', c))
            i += 1
    return out


class Parser:
    """Linear expressions (implicit products such as `10x`), comparisons, `&`, `|`, parentheses, `true`."""

    def __init__(self, s):
        self.t = tokens(s)
        self.i = 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else (None, None)

    def eat(self, v=None):
        tok = self.peek()
        if v is not None and tok[1] != v:
            raise SyntaxError(f"expected {v}, got {tok}")
        self.i += 1
        return tok

    def done(self):
        if self.i != len(self.t):
            raise SyntaxError(f"trailing input {self.t[self.i:]}")

    def lin(self):
        """A linear expression as {var: coefficient}, '' for the constant."""
        acc, sign = {}, 1
        if self.peek()[1] in ('+', '-'):
            sign = -1 if self.eat()[1] == '-' else 1
        while True:
            k, _ = self.peek()
            coef, name = F(1), ''
            if k == 'num':
                coef = self.eat()[1]
                if self.peek()[0] == 'id' and self.peek()[1] != 'true':
                    name = self.eat()[1]
            elif k == 'id':
                name = self.eat()[1]
            else:
                raise SyntaxError(f"term expected at {self.peek()}")
            acc[name] = acc.get(name, 0) + sign * coef
            if self.peek()[1] in ('+', '-'):
                sign = -1 if self.eat()[1] == '-' else 1
            else:
                return acc

    def bexp(self):
        a = self.band()
        while self.peek()[1] == '|':
            self.eat()
            a = ('or', a, self.band())
        return a

    def band(self):
        a = self.batom()
        while self.peek()[1] == '&':
            self.eat()
            a = ('and', a, self.batom())
        return a

    def batom(self):
        if self.peek()[1] == '(':
            self.eat()
            a = self.bexp()
            self.eat(')')
            return a
        if self.peek() == ('id', 'true'):
            self.eat()
            return ('true',)
        lhs = self.lin()
        op = self.eat()[1]
        if op not in ('<=', '>='):
            raise SyntaxError(f"comparison {op} not supported")
        return ('cmp', lhs, op, self.lin())


def parse_update(s):
    s = s.strip()
    if not s:
        return []
    lhs, rhs = s.replace(':=', '=').split('=', 1)
    lhs, rhs = lhs.strip(), rhs.strip()
    if lhs.startswith('<'):
        vs = [v.strip() for v in lhs.strip('<>').split(',')]
        es = [rhs.strip().lstrip('<').rstrip('>').split(',')][0]
    else:
        vs, es = [lhs], [rhs]
    out = []
    for v, e in zip(vs, es, strict=True):
        p = Parser(e)
        out.append((v, p.lin()))
        p.done()
    return out


def load(path):
    lines = [l for l in open(path) if l.strip()]
    n = int(lines[0].split()[0])
    names, init = [], {}
    for l in lines[1:1 + n]:
        a, b = l.split()[:2]
        names.append(a)
        init[a] = F(b)
    m = int(lines[1 + n].split()[0])
    samplers = [l.split()[0] for l in lines[2 + n:2 + n + m]]
    guards, probs = {}, {}
    for l in lines[2 + n + m:]:
        if '*' not in l:
            continue
        f = [x.strip() for x in l.split('*')]
        if f[2].startswith('prob('):
            p = F(f[2][5:f[2].index(')')])
            probs.setdefault(f[0], []).append((p, f[1], parse_update(f[3]) if len(f) > 3 else []))
        else:
            p = Parser(f[2])
            g = p.bexp()
            p.done()
            guards.setdefault(f[0], []).append((g, f[1]))
    used = {v for g in guards.values() for c, _ in g for v in cond_vars(c)} | \
           {v for br in probs.values() for _, _, u in br for x, e in u for v in list(e) + [x]}
    if set(samplers) & used:
        raise SystemExit(f"{path}: sampling variables {samplers} are used; not supported")
    for fork, br in probs.items():
        if sum(p for p, _, _ in br) != 1:
            raise SystemExit(f"{path}: the branches of {fork} do not sum to 1")
    return dict(names=names, init=init, guards=guards, probs=probs)


def cond_vars(c):
    if c[0] == 'true':
        return set()
    if c[0] in ('and', 'or'):
        return cond_vars(c[1]) | cond_vars(c[2])
    return {v for v in list(c[1]) + list(c[3]) if v}


def ordered(pts, loc, bad):
    """The guarded transitions of loc, those whose fork goes only to the bad terminal first (stable)."""
    gs = pts['guards'][loc]
    return sorted(gs, key=lambda gf: 0 if all(d == bad for _, d, _ in pts['probs'][gf[1]]) else 1)


# ------------------------------------------------------------------------------------------------ exact values

def ev_lin(l, env):
    return sum((c * (env[v] if v else 1) for v, c in l.items()), F(0))


def ev_b(b, env):
    if b[0] == 'true':
        return True
    if b[0] == 'and':
        return ev_b(b[1], env) and ev_b(b[2], env)
    if b[0] == 'or':
        return ev_b(b[1], env) or ev_b(b[2], env)
    _, l, op, r = b
    x, y = ev_lin(l, env), ev_lin(r, env)
    return x <= y if op == '<=' else x >= y


def propagate(pts, bad, max_steps=100000):
    """Exact probability of reaching `bad` from init, by forward propagation; for finite acyclic systems.  Masses are
    integers over D^s after s steps (D the common denominator of the branch probabilities), so no step pays for a
    gcd; the absorbed mass is accumulated by Horner's rule over the same powers of D."""
    names = pts['names']
    den = 1
    for br in pts['probs'].values():
        for p, _, _ in br:
            den = den * p.denominator // gcd(den, p.denominator)
    order = {loc: ordered(pts, loc, bad) for loc in pts['guards']}
    dist = {('init', tuple(pts['init'][v] for v in names)): 1}
    acc, steps = 0, 0
    for _ in range(max_steps):
        if not dist:
            return F(acc, den ** steps)
        nd, hit = {}, 0
        for (loc, vals), mass in dist.items():
            env = dict(zip(names, vals))
            fork = next((fk for g, fk in order[loc] if ev_b(g, env)), None)
            if fork is None:
                raise SystemExit(f"no enabled transition at {loc} {env}")
            for p, dst, upd in pts['probs'][fork]:
                m = mass * int(p * den)
                if dst in ('f', 't'):
                    if dst == bad:
                        hit += m
                    continue
                e2 = dict(env)
                for v, e in upd:
                    e2[v] = ev_lin(e, env)
                key = (dst, tuple(e2[v] for v in names))
                nd[key] = nd.get(key, 0) + m
        acc = acc * den + hit
        steps += 1
        dist = nd
    raise SystemExit("not absorbed: the system is not finite and acyclic")


def walk1d_value(pts):
    """u1dwalk: at x >= 0, x > 1000 violates, else x moves -2 or +1 with probability 1/2; x <= -1 exits."""
    br = sorted((p, tuple(sorted(u[0][1].items()))) for p, _, u in pts['probs']['b1.0'])
    assert pts['names'] == ['x'] and br == [(F(1, 2), (('', F(-2)), ('x', F(1)))),
                                            (F(1, 2), (('', F(1)), ('x', F(1))))], br
    x0 = int(pts['init']['x'])
    a = {-2: F(0), -1: F(0), 0: F(1)}  # f(x+1) = 2 f(x) - f(x-2) on 0..1000, scaled so that f(0) = 1
    for x in range(0, 1001):
        a[x + 1] = 2 * a[x] - a[x - 2]
    return a[x0] / a[1001]


def m1dwalk_value(pts):
    """m1dwalk: below 100, exit (t) with probability p, else +1 with (3/4)(1-p) and -1 with (1/4)(1-p)."""
    br = {(dst, tuple(sorted(u[0][1].items())) if u else ()): p for p, dst, u in pts['probs']['init.0']}
    p = br[('t', ())]
    assert pts['names'] == ['x'] and br == {('init', (('', F(1)), ('x', F(1)))): F(3, 4) * (1 - p),
                                            ('init', (('', F(-1)), ('x', F(1)))): F(1, 4) * (1 - p),
                                            ('t', ()): p}, br
    x0 = int(pts['init']['x'])
    getcontext().prec = 80
    s = 1 - Decimal(p.numerator) / Decimal(p.denominator)
    phi = (1 - (1 - 4 * Decimal("0.75") * Decimal("0.25") * s * s).sqrt()) / (2 * Decimal("0.25") * s)
    return 1 - phi ** (100 - x0)  # the bad terminal is t: one minus the chance of reaching 100 without failure


def robot_value(pts):
    """robot: 60 steps; each moves x and ex by the same dxc, and x by +-1/20 more with probability 1/2 each; the end
    check violates when 10x - 10ex <= -d.  So x - ex is the noise alone: (2K - 60)/20 for K ~ Bin(60, 1/2)."""
    assert sorted(pts['names']) == ['dxc', 'ex', 'i', 'x'] and pts['init'] == {'i': 0, 'x': 0, 'ex': 0, 'dxc': 0}
    noise = sorted(ev_lin(dict(u)['x'], {'x': 0, 'dxc': 0}) - ev_lin(dict(u)['ex'], {'ex': 0, 'dxc': 0})
                   for _, _, u in pts['probs']['lp.0'])
    assert noise == [F(-1, 20), F(1, 20)], noise
    (g, _), = [gf for gf in pts['guards']['la'] if pts['probs'][gf[1]][0][1] == 'f']
    _, l, op, r = g
    assert op == '<=' and l == {'x': 10, 'ex': -10} and set(r) == {''}, g
    d = -r[''] / 10  # violation: x - ex <= -d
    k = int((60 - d * 20) // 2)
    assert (60 - d * 20) % 2 == 0
    return F(sum(comb(60, j) for j in range(0, k + 1)), 2 ** 60)


# ------------------------------------------------------------------------------------------------ bounds (2D/3DWalk)

def check_shape(pts, names, guards, probs):
    """Assert that the parsed system is exactly the one written here in the package's own syntax (all locations,
    guards in file order, branches in file order), so that a bound argued for that system applies to the file."""
    def gd(s):
        p = Parser(s)
        g = p.bexp()
        p.done()
        return g
    want_g = {loc: [(gd(g), fk) for g, fk in gs] for loc, gs in guards.items()}
    want_p = {fk: [(F(p), d, parse_update(u)) for p, d, u in br] for fk, br in probs.items()}
    assert pts['names'] == names, pts['names']
    assert pts['guards'] == want_g, pts['guards']
    assert pts['probs'] == want_p, pts['probs']


def walk2d_bounds(pts, m_extra, k_max, y_extra):
    """u2dwalk: from (x0, y0), while y >= 1: with 1/2 an x-step (+1 w.p. 3/4, -1 w.p. 1/4), with 1/2 a y-step (-1 w.p.
    3/4, +1 w.p. 1/4); x <= 0 after a step violates, y <= 0 exits.  Returns (lower, upper) on the violation probability.

    The x- and y-walks are independent given the sequence of coins, so V = sum_m h(m) sum_k NB(m, k) S(k), with h(m)
    the chance that the x-walk first hits 0 at its m-th step (hitting-time theorem: x0/m Pr[S_m = -x0]), NB(m, k) =
    C(m-1+k, k) 2^-(m+k) the chance of exactly k y-steps before the m-th x-step, and S(k) the chance that the y-walk
    stays >= 1 for k steps.  Every term is non-negative, so the sum truncated at m <= x0 + m_extra, k <= k_max and
    y <= y0 + y_extra, with every operation rounded toward zero, is a LOWER bound.  UPPER bound: g(x, y) = r^x s^y
    with rationals 0 < r < 1 < s and 1/2 (3/4 r + 1/4 / r) + 1/2 (3/4 / s + 1/4 s) <= 1, checked exactly, is a
    pre-fixed point (g >= 1 where x = 0 and y >= 1, g >= 0 elsewhere), and the least fixed point is below it."""
    check_shape(pts, ['x', 'y'],
                {'init': [('y >= 1', 'init.0'), ('y <= 0', 'init.1')], 'cx': [('true', 'cx.0')],
                 'cy': [('true', 'cy.0')], 'la': [('x >= 1', 'la.0'), ('x <= 0', 'la.1')]},
                {'init.1': [('1', 't', '')], 'init.0': [('0.5', 'cx', ''), ('0.5', 'cy', '')],
                 'cx.0': [('0.75', 'la', '<x,y>=<x+1,y>'), ('0.25', 'la', '<x,y>=<x-1,y>')],
                 'cy.0': [('0.75', 'la', '<x,y>=<x,y-1>'), ('0.25', 'la', '<x,y>=<x,y+1>')],
                 'la.1': [('1', 'f', '')], 'la.0': [('1', 'init', '')]})
    x0, y0 = int(pts['init']['x']), int(pts['init']['y'])
    assert x0 >= 1 and y0 >= 1 and pts['init']['x'] == x0 and pts['init']['y'] == y0
    # upper: for each r on a grid, the smallest s on a 1e-6 grid that passes the exact check
    D = 10 ** 6
    best = None
    for rn in range(260000, 280001, 50):
        r = F(rn, D)
        rem = 2 - (F(3, 4) * r + F(1, 4) / r)
        disc = 4 * float(rem) ** 2 - 3
        if rem <= 0 or disc < 0:
            continue
        s = F(int((2 * float(rem) - disc ** 0.5) * D) + 1, D)
        while F(1, 2) * (F(3, 4) * r + F(1, 4) / r) + F(1, 2) * (F(3, 4) / s + F(1, 4) * s) > 1:
            s += F(1, D)
        cost = x0 * log10(rn / D) + y0 * log10(float(s))
        if best is None or cost < best[0]:
            best = (cost, r, s)
    _, r, s = best
    assert 0 < r < 1 < s
    upper = r ** x0 * s ** y0
    # lower
    with localcontext() as ctx:
        ctx.prec, ctx.rounding, ctx.Emin = 50, ROUND_FLOOR, -999999
        S, dist = [], {y0: Decimal(1)}
        for k in range(k_max + 1):
            S.append(sum(dist.values(), Decimal(0)))
            nd = {}
            for y, w in dist.items():
                for y2, p in ((y - 1, Decimal(3) / 4), (y + 1, Decimal(1) / 4)):
                    if 1 <= y2 <= y0 + y_extra:
                        nd[y2] = nd.get(y2, Decimal(0)) + w * p
            dist = nd
        total = Decimal(0)
        for m in range(x0, x0 + m_extra + 1, 2):
            d, u = (m + x0) // 2, (m - x0) // 2
            hq = F(x0 * comb(m, d), m) * F(1, 4) ** d * F(3, 4) ** u
            h = Decimal(hq.numerator) / Decimal(hq.denominator)
            nb, inner = Decimal(1) / Decimal(2 ** m), Decimal(0)
            for k in range(k_max + 1):
                inner += nb * S[k]
                nb = nb * (m + k) / (k + 1) / 2
            total += h * inner
    how = (f"lower: the series over the hitting time m of the x-walk and the number k of y-steps before it, truncated at\n"
           f"   m <= x0 + {m_extra}, k <= {k_max}, y <= y0 + {y_extra} and rounded down; upper: the pre-fixed point r^x s^y with\n"
           f"   r = {r}, s = {s}")
    return F(total), upper, how


def walk3d_bounds(pts):
    """u3dwalk: from (x0, y0, z0) >= 0, while all are >= 0 and x+y+z <= 1000: w.p. 9/10 (1/2: x, y -= 1; 1/2: z -= 1),
    w.p. 1/10 (1/2: x += 0.1, y += 0.2; 1/2: z += 0.1); x+y+z >= 1000.1 violates, a negative coordinate exits.

    LOWER bound: the run taking (+0.1, +0.2) at every step (1/20 each) never leaves the region and violates after
    n = ceil((1000.1 - s0) / 0.3) steps.  UPPER bound: without the exit at a negative coordinate (which only stops runs
    early) V is at most the chance that the sum, with increments -2, -1 (9/20 each), +0.3, +0.1 (1/20 each), ever
    reaches 1000.1; g = w^((S - 1000.1) / 0.1) with a rational w > 1 such that 9/20 w^-20 + 9/20 w^-10 + 1/20 w^3 +
    1/20 w <= 1, checked exactly, is a pre-fixed point of that walk, so V <= w^-((1000.1 - s0) / 0.1)."""
    check_shape(pts, ['x', 'y', 'z'],
                {'init': [('x>=0 & y>=0 & z>=0', 'init.0'), ('x<=-0.1 | y <= -0.1 | z <= -0.1', 'init.1')],
                 'la': [('x+y+z<=1000', 'la.0'), ('x+y+z>=1000.1', 'la.1')],
                 'b1': [('true', 'b1.0')], 'b2': [('true', 'b2.0')]},
                {'init.1': [('1', 't', '')], 'init.0': [('1', 'la', '')],
                 'la.0': [('0.9', 'b1', ''), ('0.1', 'b2', '')], 'la.1': [('1', 'f', '')],
                 'b1.0': [('0.5', 'init', '<x,y>:=<x-1,y-1>'), ('0.5', 'init', 'z:=z-1')],
                 'b2.0': [('0.5', 'init', '<x,y>:=<x+0.1,y+0.2>'), ('0.5', 'init', 'z:=z+0.1')]})
    s0 = sum(pts['init'].values())
    assert all(v >= 0 for v in pts['init'].values()) and s0 <= 1000 and (s0 * 10).denominator == 1
    n = -((s0 - F(10001, 10)) // F(3, 10))  # ceil
    lower = F(1, 20) ** n
    w = max(F(wn, 1000) for wn in range(2500, 2720)
            if F(9, 20) * F(wn, 1000) ** -20 + F(9, 20) * F(wn, 1000) ** -10
            + F(1, 20) * F(wn, 1000) ** 3 + F(1, 20) * F(wn, 1000) <= 1)
    assert w > 1
    upper = w ** -int((F(10001, 10) - s0) * 10)
    how = (f"lower: the single run that always takes (+0.1, +0.2), (1/20)^{n}; upper: the pre-fixed point\n"
           f"   w^((x+y+z - 1000.1) / 0.1) of the sum walk with w = {w}")
    return lower, upper, how


# ------------------------------------------------------------------------------------------------ .qhes output

def lit(q):
    q = F(q)
    if q < 0:
        raise ValueError(q)
    return f"{q.numerator}.0" if q.denominator == 1 else f"{q.numerator}.0 / {q.denominator}.0"


def side(l):
    """A non-negative linear combination as text ('0.0' when empty)."""
    parts = []
    for v, c in sorted(l.items(), key=lambda vc: (vc[0] == '', vc[0])):
        if c == 0:
            continue
        if v == '':
            parts.append(lit(c))
        else:
            parts.append(v if c == 1 else f"{lit(c)} * {v}" if c.denominator == 1 else f"({lit(c)}) * {v}")
    return " + ".join(parts) if parts else "0.0"


def expr(l):
    """A linear expression with any signs, as text: positives first, then '- term' for each negative."""
    pos = {v: c for v, c in l.items() if c > 0}
    neg = {v: -c for v, c in l.items() if c < 0}
    s = side(pos)
    for v, c in sorted(neg.items(), key=lambda vc: (vc[0] == '', vc[0])):
        s += " - " + (lit(c) if v == '' else v if c == 1 else f"({lit(c)}) * {v}")
    return s


def cond(c):
    if c[0] == 'true':
        return 'true'
    if c[0] in ('and', 'or'):
        return f"({cond(c[1])} {c[0]} {cond(c[2])})"
    _, l, op, r = c
    diff = dict(l)
    for v, k in r.items():
        diff[v] = diff.get(v, 0) - k
    pos = {v: k for v, k in diff.items() if k > 0}
    neg = {v: -k for v, k in diff.items() if k < 0}
    return f"{side(pos)} {op} {side(neg)}"


def pname(loc):
    return "L_" + loc.replace('.', '_')


def translate(pts, bad, header):
    names = pts['names']
    args = " ".join(names)

    def target(dst, upd):
        if dst in ('f', 't'):
            return "1.0" if dst == bad else "0.0"
        new = dict((v, v) for v in names)
        for v, e in upd:
            new[v] = expr(e)
        a = " ".join(new[v] if new[v] == v else f"({new[v]})" for v in names)
        return f"{pname(dst)} {a}"

    def fork(fk):
        br = pts['probs'][fk]
        if len(br) == 1:
            return target(br[0][1], br[0][2])
        return " + ".join(f"({lit(p)}) * {target(d, u)}" for p, d, u in br)

    for br in pts['probs'].values():
        for _, d, _ in br:
            if d not in ('f', 't') and d not in pts['guards']:
                raise SystemExit(f"branch into {d}, which has no transitions")
    eqs = []
    order = ['init'] + sorted(l for l in pts['guards'] if l != 'init')
    for loc in order:
        chain = ""
        closes = 0
        for g, fk in ordered(pts, loc, bad):
            body = fork(fk)
            if g == ('true',):
                chain += body
                break
            chain += f"if {cond(g)} then {body}\n    else "
            closes += 1
        else:
            chain += "0.0"
        typed = " ".join(f"({v} : real)" for v in names)
        eqs.append(f"{pname(loc)} {typed} : real =mu\n    {chain};")
    start = " ".join(lit(pts['init'][v]) if pts['init'][v] >= 0 else f"(0.0 - {lit(-pts['init'][v])})" for v in names)
    return header, f"{pname('init')} {start} <= {{BOUND}}\ns.t.\n" + "\n".join(eqs) + "\n"


# ------------------------------------------------------------------------------------------------ instances

def paper(mant, exp):
    return F(mant) * F(10) ** exp


UPPER = 'f'
HARD = 't'
# file, name prefix, description, the paper's figure, where it is printed, bad terminal, value method, finite horizon
INSTANCES = [
    ("rdadder_2.txt", "random_adder_501_steps_sum_at_most_225", "RdAdder: 501 fair increments of x; the assertion fails when x <= 225 at the end (the paper's Pr[X - E[X] >= 25])", paper("7.43", -2), "Table 1, RdAdder, Pr[X - E[X] >= 25]"),
    ("rdadder_1.txt", "random_adder_501_steps_sum_at_most_200", "RdAdder: 501 fair increments of x; the assertion fails when x <= 200 at the end (the paper's Pr[X - E[X] >= 50])", paper("3.54", -5), "Table 1, RdAdder, Pr[X - E[X] >= 50]"),
    ("rdadder_3.txt", "random_adder_501_steps_sum_at_most_175", "RdAdder: 501 fair increments of x; the assertion fails when x <= 175 at the end (the paper's Pr[X - E[X] >= 75])", paper("9.17", -11), "Table 1, RdAdder, Pr[X - E[X] >= 75]"),
    ("robot_1.txt", "dead_reckoning_robot_60_steps_drift_1_8", "Robot: 60 dead-reckoning steps with +-1/20 noise; the assertion fails when x - ex <= -1.8 (the paper's Pr[X - E[X] >= 1.8])", paper("9.64", -6), "Table 1, Robot, Pr[X - E[X] >= 1.8]"),
    ("robot_2.txt", "dead_reckoning_robot_60_steps_drift_2_0", "Robot: 60 dead-reckoning steps with +-1/20 noise; the assertion fails when x - ex <= -2.0 (the paper's Pr[X - E[X] >= 2.0])", paper("4.78", -7), "Table 1, Robot, Pr[X - E[X] >= 2.0]"),
    ("robot_3.txt", "dead_reckoning_robot_60_steps_drift_2_2", "Robot: 60 dead-reckoning steps with +-1/20 noise; the assertion fails when x - ex <= -2.2 (the paper's Pr[X - E[X] >= 2.2])", paper("1.51", -8), "Table 1, Robot, Pr[X - E[X] >= 2.2]"),
    ("coupon_1.txt", "coupon_collector_five_over_100_steps", "Coupon: collecting 5 coupons; the assertion t <= 100 follows each step (the paper's Pr[T > 100])", paper("7.01", -5), "Table 1, Coupon, Pr[T > 100]"),
    ("coupon_2.txt", "coupon_collector_five_over_300_steps", "Coupon: collecting 5 coupons; the assertion t <= 300 follows each step (the paper's Pr[T > 300])", paper("7.44", -22), "Table 1, Coupon, Pr[T > 300]"),
    ("coupon_3.txt", "coupon_collector_five_over_500_steps", "Coupon: collecting 5 coupons; the assertion t <= 500 follows each step (the paper's Pr[T > 500])", paper("4.01", -40), "Table 1, Coupon, Pr[T > 500]"),
    ("prspeed_3.txt", "randomized_speed_walk_over_150_steps", "Prspeed: a walk with randomized speed from (x, y) = (10, 5); the assertion t <= 150 follows each step (the paper's Pr[T > 150])", paper("7.43", -23), "Table 1, Prspeed, Pr[T > 150]"),
    ("prspeed_1.txt", "randomized_speed_walk_over_200_steps", "Prspeed: a walk with randomized speed from (x, y) = (10, 5); the assertion t <= 200 follows each step (the paper's Pr[T > 200])", paper("8.03", -36), "Table 1, Prspeed, Pr[T > 200]"),
    ("prspeed_2.txt", "randomized_speed_walk_over_250_steps", "Prspeed: a walk with randomized speed from (x, y) = (10, 5); the assertion t <= 250 follows each step (the paper's Pr[T > 250])", paper("2.71", -49), "Table 1, Prspeed, Pr[T > 250]"),
    ("rdwalk_1.txt", "biased_walk_to_100_over_400_steps", "Rdwalk: a walk from 0 to 100 stepping +1 with probability 3/4; the assertion y <= 400 on the step count follows each step (the paper's Pr[T > 400])", paper("2.12", -7), "Table 1, Rdwalk, Pr[T > 400]"),
    ("rdwalk_2.txt", "biased_walk_to_100_over_500_steps", "Rdwalk: a walk from 0 to 100 stepping +1 with probability 3/4; the assertion y <= 500 on the step count follows each step (the paper's Pr[T > 500])", paper("1.57", -12), "Table 1, Rdwalk, Pr[T > 500]"),
    ("rdwalk_3.txt", "biased_walk_to_100_over_600_steps", "Rdwalk: a walk from 0 to 100 stepping +1 with probability 3/4; the assertion y <= 600 on the step count follows each step (the paper's Pr[T > 600])", paper("4.81", -18), "Table 1, Rdwalk, Pr[T > 600]"),
    ("u1dwalk_1.txt", "walk_down_two_up_one_past_1000_from_10", "1DWalk: from x = 10, a fair walk with steps -2 and +1; the assertion x <= 1000 fails before x drops below 0", paper("7.82", -208), "Table 1, 1DWalk, x = 10"),
    ("u1dwalk_2.txt", "walk_down_two_up_one_past_1000_from_50", "1DWalk: from x = 50, a fair walk with steps -2 and +1; the assertion x <= 1000 fails before x drops below 0", paper("1.79", -199), "Table 1, 1DWalk, x = 50"),
    ("u1dwalk_3.txt", "walk_down_two_up_one_past_1000_from_100", "1DWalk: from x = 100, a fair walk with steps -2 and +1; the assertion x <= 1000 fails before x drops below 0", paper("5.03", -189), "Table 1, 1DWalk, x = 100"),
    ("race_1.txt", "tortoise_hare_race_lead_40", "Race: the tortoise from 40 against the hare from 0; the assertion x >= 100 fails when the hare reaches 100 first", paper("1.52", -7), "Table 1, Race, (x, y) = (40, 0)"),
    ("race_2.txt", "tortoise_hare_race_lead_35", "Race: the tortoise from 35 against the hare from 0; the assertion x >= 100 fails when the hare reaches 100 first", paper("2.16", -5), "Table 1, Race, (x, y) = (35, 0)"),
    ("race_3.txt", "tortoise_hare_race_lead_45", "Race: the tortoise from 45 against the hare from 0; the assertion x >= 100 fails when the hare reaches 100 first", paper("8.65", -11), "Table 1, Race, (x, y) = (45, 0)"),
    ("m1dwalk_1.txt", "unreliable_biased_walk_20_to_100_failure_p_1_in_10000000", "M1DWalk: a walk from 20 to 100 stepping +1 with probability 3/4, the hardware failing each step with p = 1e-7", 1 - F("0.999984"), "Table 3, M1DWalk, p = 1e-7, lower bound 0.999984 on success"),
    ("m1dwalk_2.txt", "unreliable_biased_walk_20_to_100_failure_p_1_in_100000", "M1DWalk: a walk from 20 to 100 stepping +1 with probability 3/4, the hardware failing each step with p = 1e-5", 1 - F("0.998401"), "Table 3, M1DWalk, p = 1e-5, lower bound 0.998401 on success"),
    ("m1dwalk_3.txt", "unreliable_biased_walk_20_to_100_failure_p_1_in_10000", "M1DWalk: a walk from 20 to 100 stepping +1 with probability 3/4, the hardware failing each step with p = 1e-4", 1 - F("0.984126"), "Table 3, M1DWalk, p = 1e-4, lower bound 0.984126 on success"),
    ("newton_1.txt", "unreliable_newton_41_rounds_failure_p_1_in_2000", "Newton: 41 rounds of checks on unreliable hardware, p = 5e-4", 1 - F("0.728492"), "Table 3, Newton, p = 5e-4, lower bound 0.728492 on success"),
    ("newton_2.txt", "unreliable_newton_41_rounds_failure_p_1_in_1000", "Newton: 41 rounds of checks on unreliable hardware, p = 1e-3", 1 - F("0.534989"), "Table 3, Newton, p = 1e-3, lower bound 0.534989 on success"),
    ("newton_3.txt", "unreliable_newton_41_rounds_failure_p_3_in_2000", "Newton: 41 rounds of checks on unreliable hardware, p = 1.5e-3", 1 - F("0.392823"), "Table 3, Newton, p = 1.5e-3, lower bound 0.392823 on success"),
    ("ref_1.txt", "unreliable_searchref_20_rounds_failure_p_1_in_10000000", "Ref: 20 x 16 x 16 inner steps of three checks each, and one check per round, on unreliable hardware, p = 1e-7", 1 - F("0.998463"), "Table 3, Ref, p = 1e-7, lower bound 0.998463 on success"),
    ("ref_2.txt", "unreliable_searchref_20_rounds_failure_p_1_in_1000000", "Ref: 20 x 16 x 16 inner steps of three checks each, and one check per round, on unreliable hardware, p = 1e-6", 1 - F("0.984738"), "Table 3, Ref, p = 1e-6, lower bound 0.984738 on success"),
    ("ref_3.txt", "unreliable_searchref_20_rounds_failure_p_1_in_100000", "Ref: 20 x 16 x 16 inner steps of three checks each, and one check per round, on unreliable hardware, p = 1e-5", 1 - F("0.857443"), "Table 3, Ref, p = 1e-5, lower bound 0.857443 on success"),
]


# 2DWalk and 3DWalk (Table 1, StoInv): no exact value; labelled by rigorous bounds (walk2d_bounds, walk3d_bounds).  The
# last field of a 2DWalk row is the truncation of its lower-bound series (m_extra, k_max, y_extra).
U2 = ("2DWalk: from (x, y) = ({x}, {y}), each step moves x (+1 w.p. 3/4, -1 w.p. 1/4) or y (-1 w.p. 3/4, +1 w.p. 1/4),"
      " each with 1/2, while y >= 1; the assertion fails when x reaches 0")
U3 = ("3DWalk: from (x, y, z) = ({x}, {y}, {z}), while all are >= 0 and x + y + z <= 1000, w.p. 9/10 x and y drop by 1"
      " or z by 1, w.p. 1/10 x and y grow by 0.1 and 0.2 or z by 0.1; the assertion x + y + z <= 1000 fails when the"
      " sum passes it")
WALKS = [
    ("u2dwalk_1.txt", "two_walks_x_to_zero_before_y_from_1000_10", U2.format(x=1000, y=10), paper("1", -655),
     "Table 1, 2DWalk, (x, y) = (1000, 10)", (2500, 5000, 300)),
    ("u2dwalk_2.txt", "two_walks_x_to_zero_before_y_from_500_40", U2.format(x=500, y=40), paper("9.61", -278),
     "Table 1, 2DWalk, (x, y) = (500, 40)", (1500, 3000, 300)),
    ("u2dwalk_3.txt", "two_walks_x_to_zero_before_y_from_400_50", U2.format(x=400, y=50), paper("1.02", -218),
     "Table 1, 2DWalk, (x, y) = (400, 50)", (1200, 2500, 300)),
    ("u3dwalk_1.txt", "three_coordinate_walk_sum_past_1000_from_100_100_100", U3.format(x=100, y=100, z=100),
     paper("1", -3230), "Table 1, 3DWalk, (x, y, z) = (100, 100, 100)", None),
    ("u3dwalk_2.txt", "three_coordinate_walk_sum_past_1000_from_100_150_200", U3.format(x=100, y=150, z=200),
     paper("1", -2538), "Table 1, 3DWalk, (x, y, z) = (100, 150, 200)", None),
    ("u3dwalk_3.txt", "three_coordinate_walk_sum_past_1000_from_300_100_150", U3.format(x=300, y=100, z=150),
     paper("1", -2076), "Table 1, 3DWalk, (x, y, z) = (300, 100, 150)", None),
]


def value_of(fname, pts, bad):
    kind = fname.rsplit('_', 1)[0]
    if kind == 'u1dwalk':
        return walk1d_value(pts), False, "the recurrence f(x+1) = 2 f(x) - f(x-2) on 0..1000 (f(-2) = f(-1) = 0, f(1001) = 1)"
    if kind == 'm1dwalk':
        return (m1dwalk_value(pts), False,
                "1 - phi^(100 - x0), phi the generating function at 1-p of the first passage one level up\n"
                "   (80-digit decimals; the value is irrational)")
    if kind == 'robot':
        return robot_value(pts), True, "a binomial tail of the noise (x - ex does not depend on the headings)"
    return propagate(pts, bad), True, "forward propagation of the exact distribution over the transition system"


def sci(q, digits=6):
    if isinstance(q, Decimal):
        return f"{q:.{digits - 1}e}"
    q = F(q)
    if q == 0:
        return "0"
    getcontext().prec = 40
    return f"{Decimal(q.numerator) / Decimal(q.denominator):.{digits - 1}e}"


def decide(value, bound):
    if isinstance(value, F):
        return value <= bound
    getcontext().prec = 80
    b = Decimal(bound.numerator) / Decimal(bound.denominator)
    if abs(value - b) < Decimal(10) ** -60:
        raise SystemExit("value and bound too close to decide in 80 digits")
    return value <= b


def ndigits(n):
    d = int(n.bit_length() * 0.30102999566398) + 1
    return d if n >= 10 ** (d - 1) else d - 1


def files(src):
    """The generated files by name, and one manifest row (query, value, expected, source, method) per file."""
    res, rows = {}, {}
    for fname, prefix, desc, bound, where in INSTANCES:
        pts = load(os.path.join(src, fname))
        bad = HARD if where.startswith("Table 3") else UPPER
        v, finite, how = value_of(fname, pts, bad)
        q = ("probability of a hardware failure (reaching t)" if bad == HARD
             else "probability that the assertion fails (reaching f)")
        head = (f"/* After {CITE}.\n   {desc}.\n   {ORIGIN.format(file=fname)}\n"
                f"   Asked: an upper bound on the {q}.\n"
                f"   The paper's figure: {where}" + (", read as an upper bound 1 - L on failure" if bad == HARD else "")
                + f".\n   Exact value at the start: {sci(v)}, by {how}.\n")
        ok = decide(v, bound)
        verdict = "valid" if ok else "invalid"
        _, body = translate(pts, bad, head)
        src_txt = f"{where}; {fname} of the replication package"
        how1 = " ".join(how.split())
        rows[f"{prefix}_paper_bound_{verdict}.qhes"] = (f"Init <= {sci(bound)}", sci(v), verdict,
                                                        src_txt + ", the paper's bound", how1)
        res[f"{prefix}_paper_bound_{verdict}.qhes"] = (
            head + f"   This file asks the paper's bound, c = {sci(bound)}, {'at least' if ok else 'below'} the exact value:"
            f" {verdict}\n   (decided by the exact value, not by the paper). */\n" + body.replace("{BOUND}", lit(bound)))
        if finite and isinstance(v, F) and ndigits(v.numerator) + ndigits(v.denominator) <= EXACT_LIMIT:
            rows[f"{prefix}_exact_value_valid.qhes"] = ("Init <= the exact value", sci(v), "valid",
                                                         src_txt + ", the exact value", how1)
            rows[f"{prefix}_below_exact_value_invalid.qhes"] = ("Init <= 99/100 of the exact value", sci(v), "invalid",
                                                                src_txt + ", 99/100 of the exact value", how1)
            res[f"{prefix}_exact_value_valid.qhes"] = (
                head + "   This file asks the exact value itself (holds with equality); the sibling\n"
                f"   {prefix}_below_exact_value_invalid.qhes asks 99/100 of it. */\n" + body.replace("{BOUND}", lit(v)))
            res[f"{prefix}_below_exact_value_invalid.qhes"] = (
                head + "   This file asks 99/100 of the exact value, which the value exceeds; the sibling\n"
                f"   {prefix}_exact_value_valid.qhes asks the value. */\n" + body.replace("{BOUND}", lit(v * F(99, 100))))
    for fname, prefix, desc, bound, where, trunc in WALKS:
        pts = load(os.path.join(src, fname))
        lo, up, how = walk2d_bounds(pts, *trunc) if trunc else walk3d_bounds(pts)
        assert lo <= up
        if bound < lo:
            suffix, verdict, rel = "_invalid", "invalid", "below the lower bound"
        elif bound >= up:
            suffix, verdict, rel = "_valid", "valid", "at least the upper bound"
        else:
            suffix, verdict, rel = "", "unknown (no verdict suffix)", "between the two bounds"
        desc_text = textwrap.fill(desc + ".", width=117, initial_indent="   ", subsequent_indent="   ")
        head = (f"/* After {CITE}.\n{desc_text}\n   {ORIGIN.format(file=fname)}\n"
                f"   Asked: an upper bound on the probability that the assertion fails (reaching f).\n"
                f"   The paper's figure: {where}.\n"
                f"   No exact value (infinite state).  Rigorous bounds on it: {sci(lo)} <= value <= {sci(up)},\n"
                f"   {how}.\n"
                f"   This file asks the paper's bound, c = {sci(bound)}, {rel}: {verdict}\n"
                f"   (decided by the bounds, not by the paper). */\n")
        _, body = translate(pts, UPPER, head)
        res[f"{prefix}_paper_bound{suffix}.qhes"] = head + body.replace("{BOUND}", lit(bound))
        rows[f"{prefix}_paper_bound{suffix}.qhes"] = (
            f"Init <= {sci(bound)}", f"between {sci(lo)} and {sci(up)}", suffix[1:] or "?",
            f"{where}; {fname} of the replication package, the paper's bound", " ".join(how.split()))
    return res, rows


def main():
    args = sys.argv[1:]
    check = "--check" in args
    src = args[args.index("--src") + 1] if "--src" in args else SRC
    if not os.path.isdir(src):
        raise SystemExit(f"{src} is missing: run script/fetch_benchmarks.sh wang21-pldi21 first")
    res, rows = files(src)
    manifest = args[args.index("--manifest") + 1] if "--manifest" in args else None
    bad = 0
    if manifest:
        text = "file\tquery\tvalue\texpected\tsource\tmethod\n" + "".join(
            f"{n}\t" + "\t".join(rows[n]) + "\n" for n in sorted(rows))
        if check:
            try:
                with open(manifest) as f:
                    same = f.read() == text
            except FileNotFoundError:
                same = False
            if not same:
                bad += 1
                print("DIFFERS", manifest)
        else:
            os.makedirs(os.path.dirname(manifest) or ".", exist_ok=True)
            with open(manifest, "w") as f:
                f.write(text)
    if check:
        on_disk = {n for n in os.listdir(OUT) if n.endswith(".qhes")} if os.path.isdir(OUT) else set()
        for extra in sorted(on_disk - set(res)):
            bad += 1
            print("NOT GENERATED", os.path.join(OUT, extra))
    else:
        os.makedirs(OUT, exist_ok=True)
    for name, text in sorted(res.items()):
        path = os.path.join(OUT, name)
        if check:
            try:
                with open(path) as f:
                    same = f.read() == text
            except FileNotFoundError:
                same = False
            if not same:
                bad += 1
                print("DIFFERS", path)
        else:
            with open(path, "w") as f:
                f.write(text)
    print(f"{len(res)} files, {sum(n.endswith('_valid.qhes') for n in res)} valid, "
          f"{sum(n.endswith('_invalid.qhes') for n in res)} invalid, "
          f"{sum(not n.endswith(('_valid.qhes', '_invalid.qhes')) for n in res)} unlabelled"
          + (f", {bad} differ" if check else ""))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
