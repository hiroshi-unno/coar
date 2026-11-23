#!/usr/bin/env python3
"""Turn the Amber, Absynth, Exist, KoAT and eco-imp programs whose question is a bound into queries of CoAR's pGCL (`-p pgcl`).

    python3 -I script/gen_probprog_pgcl.py amber AMBER_SRC OUT_DIR
    python3 -I script/gen_probprog_pgcl.py absynth ABSYNTH_SRC OUT_DIR
    python3 -I script/gen_probprog_pgcl.py exist EXIST_SRC OUT_DIR
    python3 -I script/gen_probprog_pgcl.py koat KOAT_SRC OUT_DIR
    python3 -I script/gen_probprog_pgcl.py ecoimp ECOIMP_SRC OUT_DIR ABSYNTH_SRC KOAT_SRC

AMBER_SRC is the directory script/fetch_benchmarks.sh amber-termination fills (benchmarks/, tests/benchmarks/),
ABSYNTH_SRC the one absynth-pldi18 fills (demo/).  OUT_DIR receives one .pgcl per translated program, `refused.tsv`
(each input not translated, and why) and `translated.tsv` (each output, its source, the expected verdict of each of its
queries and the reason for it).  Nothing is solved.

AMBER.  A file is a Prob-solvable loop: initial assignments, `while P > Q:` and a body of updates
`x = e1 @ p1; e2 @ p2; ...; en`, the last weight being 1 minus the others (Amber's README).  Its question is
almost-sure termination (AST), positive AST (PAST) or their negation, given by the directory the file is in:
`ast/`, `past/`, `non-ast/` (tests/test_benchmarks.py asserts these for tests/benchmarks/).  AST from the initial
assignments is `?Ex [1] >= 1`: the probability of termination is the weakest preexpectation of the constant 1.  PAST
from the initial assignments is `?Ert [0] < \\infty` with a `tick(1)` at the head of every loop body, so that the
expected runtime is the expected number of iterations; a `past/` file asks it, and so does a file whose comment states
PAST; a `non-ast/` file asks AST, expecting it not to hold (a `valid` there is a wrong answer).  A file in another directory (`old/`, `rvs/`, `symb/`,
`paper1`-`paper3`) asks the same query, expecting what its comment states ("The program is PAST", "does not terminate
almost surely", ...; AMBER_COMMENT_VERDICTS) or nothing.  Every file is written, copies of another file's text
included (each with its own directory's verdict; an experiment removes duplicates from its input list).  The reading:
  * every variable is `real` (Amber's values are rationals); a power with a natural exponent is written as a product,
    and `2x` (which Amber's parser reads as a product) as `2*x`;
  * a choice among n options becomes nested binary choices whose weights multiply out to the stated ones; a weight over
    the state is kept as written (the reduction refuses such a weight inside a loop today; the file is still the
    program);
  * `RV(dist, ...)` is the distribution of Amber's mora/utils.py: gauss(mu, sigma^2) becomes normal_var(mu, sigma^2)
    (CoAR's normal by its variance, so no square root is taken; the variance may be a symbolic constant),
    uniform(l, u) unif_c(l, u), geometric(p) (support 1, 2, ...) CoAR's geometric(p) plus 1, exponential(rate),
    beta(a, b), chi-squared(k), laplace(mu, b) and rayleigh(s) CoAR's samplers of the same parametrisation
    (exponential, beta and chi_squared with constant parameters), and bernoulli, binomial and hypergeometric with
    constant parameters a finite choice with their exact weights;
  * a variable read before any assignment is an input when the file assigns it later (Amber initialises it to
    RV(unknown), an arbitrary value: asked at every value), and a symbolic constant when it never does.  A symbolic
    constant is read as positive, `if (c > 0) { P } else { skip }`, as Amber reads it: its mora/utils.py
    (make_symbols_positive) makes every symbol other than a program variable a positive real, in updates, weights,
    distribution parameters and initial values.  The alternative, every value, was rejected because it is not Amber's
    question and makes directory verdicts false (a walk `x + c @ 1/2; x - c` does not move at c = 0).

ABSYNTH.  A file is a procedure in Absynth's Python-like language whose cost is the sum of its `tick`s; the tool
infers an upper bound on the expected cost, and no file states a bound to check except the few whose comment states
the expected cost or a tight bound, listed in BOUNDS below with the comment's words.  Those are asked as
`?Ert [0] <= b` (and `?Ert [0] >= b` where the comment gives the exact value, in a file of its own).  Every other
program whose text has a run of Absynth on record (ABSYNTH_RUN: KoAT's tool page, which ran Absynth on a copy of the
program) is asked Absynth's own bound, `?Ert [0] <= B`, each printed number raised by one unit in its sixth significant
digit so that B is at least the bound Absynth found: a sound Absynth makes it `valid`.  Queries hold at every initial
state; a variable the procedure does not assign is an input.  Variables are `int` (Absynth's values are integers; the
stated bounds use that: rdwalk's random walk ends at n or n + 1 only because its steps are integers).  The reading:
a tab advances to the next multiple of four columns (the files mix tabs and spaces in one block); `prob(a, b):` is a
choice of weight a/(a+b), without `else` against `skip`; `if *:` and `if random:` are a nondeterministic choice
(`{ A }[]{ B }`, the maximum under an upper bound); `unif(a, b)`, `ber(p, q)`, `bin(n, p, q)`
and `hyper(n, r, m)` inside an assignment are finite choices over their outcomes (uniform on the integers a..b; 1 with
probability p/q; binomial; hypergeometric); `assume c` before the first statement restricts the initial states
(`if (c) { P } else { skip }`), and one later stops the run when c is false (KoAT's copies have no enabled transition
there), through a flag that every later statement and loop guard tests; `break` and `while true:` likewise use a flag
per loop, and `while random:` (or `*`) repeats the body or leaves, chosen nondeterministically (`{ body }[]{ leave }`).
Refused: a recursive procedure call, and a program with neither a stated bound nor a run on record.
Global `var` lines above the procedure are its variables; several procedures without parameters are inlined into the
entry `start` (exact when no call recurses; a recursive call is refused).

KOAT.  KOAT_SRC holds KoAT's release examples (script/fetch_benchmarks.sh koat-prob-tacas21): 75 programs, each as a
.koat transition system and as the .imp copies given to Absynth and eco-imp.  Each program is read from its Absynth
copy as ABSYNTH above, and asked, one query per file, the expected cost bounds the tool page of KoAT's paper records:
KoAT's own (its .koat start term's i-th argument is Arg_i, read as an absolute value) and Absynth's on that copy
(KOAT_PAGE; eco-imp's are not legible there).

ECOIMP.  ECOIMP_SRC holds eco-imp's examples (script/fetch_benchmarks.sh ecoimp-examples); its examples/NCH-18 are
Absynth's programs re-encoded in eco-imp's dialect (ecoimp_line: tab width 8, `nondet:`, invariant hints, `=>`,
`rand(k)`, `abort`, `skip`).  Each is compared with the copies of the same name already asked through ABSYNTH and KOAT
(canonical, ecoimp_merge_samples); one of those programs goes to duplicates.tsv and is not written again, any other
has no bound on record and is refused.  No query is written.

EXIST.  EXIST_SRC holds Exist's ex_prog.py (script/fetch_benchmarks.sh exist-cav22); the programs are written in pGCL
in EXIST_PROGRAMS below (read from that file, which is code, not input), and the questions come from the paper's
tables and text, as EXIST_EXACT and EXIST_SUB say.  Each query is a file of its own.  The subset read: `var`,
assignment, `tick e`, `prob(a, b):` with or without an `else:` (the first branch with probability a/(a+b)), `if`/`else` and
`while` over comparisons joined by `and`/`or`.  Anything else is refused by name.
"""
import ast
import hashlib
import os
import re
import sys
from fractions import Fraction

RESERVED = set("bool nat int real const rparam nparam skip while if else tick observe event loop unif_d unif unif_c "
               "geometric poisson logdist binomial bernoulli iid true false not".split())


class Refuse(Exception):
    pass


def vname(x):
    return "v_" + x if x in RESERVED else x


def num(q):
    q = Fraction(q)
    if q.denominator == 1:
        return "%d.0" % q.numerator if q >= 0 else "(0.0 - %d.0)" % -q.numerator
    s = "%d.0/%d.0" % (abs(q.numerator), q.denominator)
    return "(%s)" % s if q > 0 else "(0.0 - %s)" % s


def inum(q):
    q = Fraction(q)
    if q.denominator != 1:
        raise Refuse("a non-integer constant in an integer program")
    return "%d" % q.numerator if q >= 0 else "(0 - %d)" % -q.numerator


class Expr:
    """A polynomial expression read with Python's parser and printed for CoAR's pGCL."""

    def __init__(self, text, integer=False, state_division=False):
        """`state_division`: a division by a term over the state is kept (real programs only; pGCL's `/` on reals
        is exact division) instead of refused."""
        self.integer = integer
        self.state_division = state_division and not integer
        try:
            self.tree = ast.parse(text.strip().replace("^", "**"), mode="eval").body
        except SyntaxError:
            raise Refuse("an expression Python's syntax does not read: %r" % text.strip())
        self.vars = set()
        self.const = self._const(self.tree)

    def _const(self, n):
        """The value of a constant subexpression, or None; collects variables."""
        if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)) and not isinstance(n.value, bool):
            return Fraction(str(n.value))
        if isinstance(n, ast.Name):
            self.vars.add(n.id)
            return None
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.UAdd)):
            v = self._const(n.operand)
            return None if v is None else (-v if isinstance(n.op, ast.USub) else v)
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult, ast.Div, ast.Pow)):
            a, b = self._const(n.left), self._const(n.right)
            if isinstance(n.op, ast.Pow):
                if b is None or b.denominator != 1 or b < 0:
                    raise Refuse("a power whose exponent is not a natural number")
            if isinstance(n.op, ast.Div) and b is None and not getattr(self, "state_division", False):
                raise Refuse("a division by a term that depends on the state")
            if a is None or b is None:
                return None
            if isinstance(n.op, ast.Add):
                return a + b
            if isinstance(n.op, ast.Sub):
                return a - b
            if isinstance(n.op, ast.Mult):
                return a * b
            if isinstance(n.op, ast.Div):
                return a / b
            return a ** int(b)
        raise Refuse("an expression outside the polynomial subset: %s" % ast.dump(n)[:60])

    def show(self, n=None):
        n = self.tree if n is None else n
        c = Expr._value(n)
        if c is not None:
            return inum(c) if self.integer else num(c)
        if isinstance(n, ast.Name):
            return vname(n.id)
        if isinstance(n, ast.UnaryOp):
            s = self.show(n.operand)
            return s if isinstance(n.op, ast.UAdd) else "(%s - %s)" % ("0" if self.integer else "0.0", s)
        if isinstance(n.op, ast.Pow):
            k = int(Expr._value(n.right))
            if k == 0:
                return "1" if self.integer else "1.0"
            return "(" + " * ".join([self.show(n.left)] * k) + ")"
        op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/"}[type(n.op)]
        if self.integer and op == "/":
            raise Refuse("a division in an integer program")
        return "(%s %s %s)" % (self.show(n.left), op, self.show(n.right))

    @staticmethod
    def _value(n):
        try:
            e = Expr.__new__(Expr)
            e.vars = set()
            return e._const(n)
        except Refuse:
            return None


def guard(text, integer=False):
    """A guard: comparisons of polynomials joined by `and`/`or` (Python's syntax), as a pGCL Boolean term."""
    try:
        tree = ast.parse(text.strip().replace("^", "**"), mode="eval").body
    except SyntaxError:
        raise Refuse("a guard Python's syntax does not read: %r" % text.strip())
    seg = ast.get_source_segment
    src = text.strip().replace("^", "**")
    vs = set()

    def go(n):
        if isinstance(n, ast.BoolOp):
            j = " & " if isinstance(n.op, ast.And) else " || "
            return "(" + j.join(go(v) for v in n.values) + ")"
        if isinstance(n, ast.Compare) and len(n.ops) == 1:
            ops = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "="}
            if type(n.ops[0]) not in ops:
                if isinstance(n.ops[0], ast.NotEq):
                    a, b = Expr(seg(src, n.left), integer), Expr(seg(src, n.comparators[0]), integer)
                    vs.update(a.vars | b.vars)
                    return "(not (%s = %s))" % (a.show(), b.show())
                raise Refuse("a comparison outside <, <=, >, >=, =, !=")
            a, b = Expr(seg(src, n.left), integer), Expr(seg(src, n.comparators[0]), integer)
            vs.update(a.vars | b.vars)
            return "%s %s %s" % (a.show(), ops[type(n.ops[0])], b.show())
        raise Refuse("a guard outside comparisons joined by and/or: %r" % text.strip())

    return go(tree), vs


def nested_choice(arms, indent):
    """[(statement text, weight)] with weights summing to 1, as nested binary pGCL choices."""
    if len(arms) == 1:
        return indent + arms[0][0]
    rest = sum((w for _, w in arms[1:]), Fraction(0))
    head, w = arms[0]
    if rest == 0:
        return indent + head
    inner = nested_choice([(s, v / rest) for s, v in arms[1:]], "")
    return "%s{ %s }[%s]{ %s }" % (indent, head, num(w), inner)


# ---------------------------------------------------------------- Amber

def amber_lines(text):
    out = []
    for line in text.split("\n"):
        s = line.split("#", 1)[0].rstrip()
        if s.strip():
            out.append((len(s) - len(s.lstrip()), s.strip()))
    return out


def sym_choice(arms, indent, used=()):
    """[(statement text, weight)] as nested binary choices, where a weight is a Fraction or a pGCL term over the
    state (a string) and the last arm's weight is 1 minus the others: arm i is taken with probability
    w_i / (1 - w_1 - ... - w_(i-1)) of what the earlier arms left, so it gets w_i in all."""
    if len(arms) == 1:
        return indent + arms[0][0]
    head, w = arms[0]
    ws = num(w) if isinstance(w, Fraction) else w
    q = ws if not used else "(%s / (1.0 - %s))" % (ws, " - ".join(used))
    return "%s{ %s }[%s]{ %s }" % (indent, head, q, sym_choice(arms[1:], "", used + (ws,)))


def split_args(text):
    out, depth, cur = [], 0, ""
    for ch in text:
        depth += ch == "("
        depth -= ch == ")"
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    out.append(cur.strip())
    return out


def amber_constant(e, what, lo=None, hi=None, natural=False):
    """The value of `e`, which must be a rational constant (in [lo, hi], a natural number when `natural`)."""
    c = Expr(e).const
    if c is None or (lo is not None and c < lo) or (hi is not None and c > hi) or (natural and c.denominator != 1):
        raise Refuse("%s %r is not a %s" % (what, e, "natural number" if natural else "constant in range"))
    return c


def amber_draw(x, dist, args, read):
    """`x = RV(dist, args)` as pGCL statements (a list of lines), each draw by its distribution as Amber's
    mora/utils.py defines it (RandomVar.compute_moment and get_support): gauss(mu, sigma^2), uniform(l, u) continuous
    on [l, u], bernoulli(p) on {0, 1}, geometric(p) on {1, 2, ...} with P(k) = p (1 - p)^(k - 1), binomial(n, p),
    hypergeometric(N, K, n).  CoAR's pGCL samples geometric (on {0, 1, ...}), poisson, normal(mean, standard
    deviation) and unif_c; a finite distribution becomes a choice.  `read` checks the variables an argument reads."""
    from math import comb
    xv = vname(x)
    if dist in ("gauss", "normal") and len(args) == 2:
        m = Expr(args[0], state_division=True)
        v = Expr(args[1], state_division=True)
        read(m.vars | v.vars)
        if v.const is not None and v.const < 0:
            raise Refuse("a normal draw with the negative variance %r" % args[1])
        # by its variance: Amber's gauss takes sigma^2, and sqrt(2) is not a number pGCL writes
        return ["%s := normal_var(%s, %s);" % (xv, m.show(), v.show())]
    if dist in ("exponential", "chi-squared") and len(args) == 1:
        c = amber_constant(args[0], "the parameter of %s" % dist, 0)
        if c == 0:
            raise Refuse("%s(0)" % dist)
        return ["%s := %s(%s);" % (xv, dist.replace("-", "_"), num(c))]
    if dist == "beta" and len(args) == 2:
        a, b = (amber_constant(e, "a parameter of beta", 0) for e in args)
        if a == 0 or b == 0:
            raise Refuse("beta with a zero parameter")
        return ["%s := beta(%s, %s);" % (xv, num(a), num(b))]
    if dist == "laplace" and len(args) == 2:
        m, b = Expr(args[0], state_division=True), Expr(args[1], state_division=True)
        read(m.vars | b.vars)
        return ["%s := laplace(%s, %s);" % (xv, m.show(), b.show())]
    if dist == "rayleigh" and len(args) == 1:
        sc = Expr(args[0], state_division=True)
        read(sc.vars)
        return ["%s := rayleigh(%s);" % (xv, sc.show())]
    if dist == "uniform" and len(args) == 2:
        a, b = Expr(args[0], state_division=True), Expr(args[1], state_division=True)
        read(a.vars | b.vars)
        if a.const is not None and b.const is not None and not a.const < b.const:
            raise Refuse("a uniform draw on an empty interval")
        return ["%s := unif_c(%s, %s);" % (xv, a.show(), b.show())]
    if dist == "bernoulli" and len(args) == 1:
        p = amber_constant(args[0], "the parameter of bernoulli", 0, 1)
        return [nested_choice([(a, w) for a, w in [("%s := 1.0;" % xv, p), ("%s := 0.0;" % xv, 1 - p)] if w != 0], "")]
    if dist == "geometric" and len(args) == 1:
        p = amber_constant(args[0], "the parameter of geometric", 0, 1)
        if p == 0:
            raise Refuse("geometric(0)")
        # Amber's geometric starts at 1, CoAR's at 0
        return ["%s := geometric(%s);" % (xv, num(p)), "%s := (%s + 1.0);" % (xv, xv)]
    if dist == "binomial" and len(args) == 2:
        n = int(amber_constant(args[0], "the number of trials of binomial", 0, natural=True))
        p = amber_constant(args[1], "the parameter of binomial", 0, 1)
        arms = [("%s := %s;" % (xv, num(k)), comb(n, k) * p ** k * (1 - p) ** (n - k)) for k in range(n + 1)]
        return [nested_choice([(a, w) for a, w in arms if w != 0], "")]
    if dist == "hypergeometric" and len(args) == 3:
        N, K, n = (int(amber_constant(a, "a parameter of hypergeometric", 0, natural=True)) for a in args)
        if K > N or n > N:
            raise Refuse("hypergeometric parameters out of range")
        arms = [("%s := %s;" % (xv, num(k)), Fraction(comb(K, k) * comb(N - K, n - k), comb(N, n)))
                for k in range(max(0, n + K - N), min(n, K) + 1)]
        return [nested_choice([(a, w) for a, w in arms if w != 0], "")]
    raise Refuse("a draw from %s with %d argument(s), which CoAR's pGCL has no sampler for" % (dist, len(args)))


AMBER_ASSIGN = re.compile(r"^([A-Za-z_][A-Za-z_0-9]*)\s*=\s*(.*)$")
AMBER_RV = re.compile(r"^RV\(\s*([A-Za-z_-]+)\s*(?:,(.*))?\)$")


def amber_program(text, tick=False):
    """(declarations, statements, symbolic constants, inputs, notes) of an Amber program.  A variable read before any
    assignment is either an input (the file assigns it later: Amber gives it the initial value RV(unknown), an
    arbitrary one) or a symbolic constant (the file never assigns it), whose range the file does not state.  `tick`:
    each loop body starts with `tick(1)`, so that the expected runtime is the expected number of iterations."""
    lines = amber_lines(text)
    declared = []
    assigned = set()
    every_assigned = {m.group(1) for _, s in lines for m in [AMBER_ASSIGN.match(s)] if m}
    consts, inputs, notes = [], [], []

    def note(x):
        if x not in declared:
            declared.append(x)

    def check_read(vs):
        for v in sorted(vs):
            if v in assigned:
                continue
            if v in every_assigned:
                if v not in inputs:
                    inputs.append(v)
            elif v not in consts:
                consts.append(v)
            note(v)

    def block(i, ind, depth):
        stmts = []
        while i < len(lines) and lines[i][0] == ind:
            _, s = lines[i]
            pad = "\t" * depth
            m = re.match(r"^while\s+(.*):$", s)
            if m:
                g, vs = guard(re.sub(r"(\d)\s*([A-Za-z_(])", r"\1*\2", m.group(1)))
                check_read(vs)
                if i + 1 >= len(lines) or lines[i + 1][0] <= ind:
                    raise Refuse("a loop with an empty body")
                body, i = block(i + 1, lines[i + 1][0], depth + 1)
                if tick:
                    body = [pad + "\ttick(1);"] + body
                stmts.append("%swhile (%s) {\n%s\n%s}" % (pad, g, "\n".join(body), pad))
                continue
            m = AMBER_ASSIGN.match(s)
            if not m:
                raise Refuse("a statement outside assignments and while: %r" % s)
            x, rhs = m.groups()
            # Amber reads `2x` as a product (diofant's parser); Python's does not
            rhs = re.sub(r"(\d)\s*([A-Za-z_(])", r"\1*\2", rhs)
            rv = AMBER_RV.match(rhs.strip())
            if rv:
                draw = amber_draw(x, rv.group(1), split_args(rv.group(2) or ""), check_read)
                stmts.extend(pad + d for d in draw)
            else:
                if "RV(" in rhs:
                    raise Refuse("a draw inside an expression")
                opts = [o.strip() for o in rhs.split(";")]
                arms, total, symbolic = [], Fraction(0), False
                for k, o in enumerate(opts):
                    if "@" in o:
                        e, p = o.rsplit("@", 1)
                        pe = Expr(p, state_division=True)
                        if pe.const is None:
                            check_read(pe.vars)
                            w, symbolic = pe.show(), True
                        else:
                            w = pe.const
                    elif k == len(opts) - 1:
                        e, w = o, None
                    else:
                        raise Refuse("an option without a weight before the last")
                    ee = Expr(e, state_division=True)
                    check_read(ee.vars)
                    arms.append(["%s := %s;" % (vname(x), ee.show()), w])
                    if isinstance(w, Fraction):
                        total += w
                if symbolic:
                    # a weight over the state is kept as written, the last arm taking what the others leave (Amber's
                    # README: the last probability may be omitted); that it lies in [0, 1] is the program's matter
                    stmts.append(sym_choice([(a, w) for a, w in arms], pad))
                    notes.append("a choice weight over the state, kept as written")
                else:
                    if arms[-1][1] is None:
                        arms[-1][1] = 1 - total
                    if any(w < 0 for _, w in arms) or sum(w for _, w in arms) != 1:
                        raise Refuse("choice weights that are not a distribution")
                    stmts.append(nested_choice([(a, w) for a, w in arms if w != 0], pad))
            note(x)
            assigned.add(x)
            i += 1
        return stmts, i

    if not lines:
        raise Refuse("an empty file")
    stmts, i = block(0, lines[0][0], 0)
    if i != len(lines):
        raise Refuse("indentation the reader does not follow at line %r" % lines[i][1])
    if not any(s.lstrip().startswith("while") for s in stmts):
        raise Refuse("no loop")
    return ["real %s;" % vname(x) for x in declared], stmts, consts, inputs, notes


# A verdict a file outside the verdict directories states in its comment, by the comment's words; checked by hand
# where the claim was read against the program.
AMBER_COMMENT_VERDICTS = [
    (re.compile(r"does not terminate almost surely|non-terminating|program diverges", re.I), "not valid"),
    (re.compile(r"the program is (PAST|AST)\b|which is PAST|does terminate almost surely", re.I), "valid"),
]
AMBER_BY_HAND = {
    "benchmarks/old/counter_example_drift_pos_inf":
        ("not valid", "the comment claims PAST, but from x = 100 a step of 2 can jump from 1 to -1, after which "
                      "x**2 > 0 holds forever: the termination probability is below 1 (by hand)"),
}


def amber_expected(rel, kind, text):
    """(expected verdict, why, question) for an Amber file: the question is "PAST" (`?Ert [0] < \\infty`) where the
    directory is past/ or the comment states PAST, and "AST" (`?Ex [1] >= 1`) otherwise."""
    if rel in AMBER_BY_HAND:
        return AMBER_BY_HAND[rel] + ("AST",)
    verdict = {"ast": "valid", "past": "valid", "non-ast": "not valid"}
    if kind in verdict:
        return (verdict[kind], "the directory %s/ (%s %s)" % (kind, "PAST" if kind == "past" else "AST",
                                                            "holds" if kind != "non-ast" else "fails"),
                "PAST" if kind == "past" else "AST")
    comment = " ".join(l.split("#", 1)[1].strip() for l in text.split("\n") if "#" in l)
    for pat, v in AMBER_COMMENT_VERDICTS:
        m = pat.search(comment)
        if m:
            past = v == "valid" and re.search(r"PAST", m.group(0)) is not None
            return v, "the file's comment: %r" % m.group(0), "PAST" if past else "AST"
    return "none stated", "no verdict directory and no stated verdict", "AST"


def run_amber(src, out):
    """Every Amber program, one output per file (copies of another file's text included, each with its own
    directory's verdict: duplicates are left to an experiment's input list)."""
    rows, refused, seen = [], [], {}
    for d, _, fs in sorted(os.walk(src)):
        for f in sorted(fs):
            if f == "LICENSE" or not os.path.relpath(d, src).split(os.sep)[0] in ("benchmarks", "tests"):
                continue
            p = os.path.join(d, f)
            rel = os.path.relpath(p, src)
            kind = os.path.basename(d)
            text = open(p, encoding="utf-8").read()
            key = hashlib.sha256("\n".join(s for _, s in amber_lines(text)).encode()).hexdigest()
            first = seen.setdefault(key, (rel, kind))
            expect, why, question = amber_expected(rel, kind, text)
            try:
                decls, stmts, consts, inputs, notes = amber_program(text, tick=question == "PAST")
            except Refuse as e:
                refused.append((rel, str(e)))
                continue
            name = rel.replace("/", "__").replace("-", "_") + ".pgcl"
            if kind in ("ast", "past", "non-ast"):
                hdr = ["# Amber's %s (github.com/probing-lab/amber at 5ccd9ad577), whose directory states %s." % (rel, kind.upper())]
            else:
                hdr = ["# Amber's %s (github.com/probing-lab/amber at 5ccd9ad577), in a directory that states no verdict." % rel]
            if question == "PAST":
                hdr += ["# Translated by script/gen_probprog_pgcl.py: every variable real, every update as written; the query is",
                        "# positive almost-sure termination from the initial assignments, a finite expected number of loop",
                        "# iterations (one tick each) (expected: %s)." % expect]
            else:
                hdr += ["# Translated by script/gen_probprog_pgcl.py: every variable real, every update as written; the query is",
                        "# almost-sure termination from the initial assignments (expected: %s)." % expect]
            if kind not in ("ast", "past", "non-ast") or rel in AMBER_BY_HAND:
                hdr.append("# Expected verdict from %s." % why)
            if first[0] != rel:
                hdr.append("# Same program text as %s (directory %s)." % first)
            if inputs:
                hdr.append("# %s read before any assignment: an arbitrary initial value (Amber's RV(unknown)), asked at every value."
                           % ", ".join(inputs))
            if consts:
                hdr.append("# %s never assigned: a symbolic constant, read as positive, as Amber reads every symbol that is not a" % ", ".join(consts))
                hdr.append("# program variable (mora/utils.py, make_symbols_positive); other values ask nothing.")
            for n in sorted(set(notes)):
                hdr.append("# Note: %s." % n)
            if consts:
                g = " & ".join("%s > 0.0" % vname(c) for c in consts)
                body = "if (%s) {\n%s\n} else {\n\tskip\n}" % (g, "\n".join("\t" + l for s in stmts for l in s.split("\n")))
            else:
                body = "\n".join(stmts)
            query = "?Ert [0] < \\infty" if question == "PAST" else "?Ex [1] >= 1"
            text_out = "\n".join(hdr) + "\n" + "\n".join(decls) + "\n\n" + body + "\n\n" + query + "\n"
            open(os.path.join(out, name), "w").write(text_out)
            rows.append((name, rel, expect, why))
    return rows, refused


# ---------------------------------------------------------------- Absynth

# The bound a file's comment states, in the comment's own words, and the queries it gives.
BOUNDS = {
    "examples/no_loop.imp": ("Thus the expected resource usage is 1/3*3 + 1/3*5 + 1/3*7 = 5.", [("<=", "5"), (">=", "5")]),
    "linear/no_loop.imp": ("Thus the expected resource usage is 1/3*3 + 1/3*5 + 1/3*7 = 5", [("<=", "5"), (">=", "5")]),
    "examples/rdwalk.imp": ("Tight bound is 2 max(0, 1 + n - x)", [("<=", "2 * [0 <= 1 + n - x] * (1 + n - x)")]),
    "linear/cowboy_duel.imp": ("Exact answer ... lim Sn = 5/6(6/5 + 6/25) = 1 + 1/5 = 1.2", [("<=", "1.2"), (">=", "1.2")]),
    "examples/trapped_miner.imp": ("E(X) = E(X_1) + ... + E(X_n) = 15*1/2*n = 7.5*n (linear/'s copy: 'if n > 0, 0 otherwise')",
                                   [("<=", "[0 < n] * 7.5 * n"), (">=", "[0 < n] * 7.5 * n")]),
}


# Absynth's own bound for a program, as KoAT's authors ran Absynth on it: the "Water mark bound" of
# aprove-developers.github.io/ExpectedUpperBounds/examples/detailed_output/absynth/<name>.html (read 2026-11-11), the
# tool page of Meyer, Hark and Giesl (TACAS 2021), whose input_absynth/Absynth-Suite/<name>.imp in its release v1.1
# examples.zip has this file's text up to comments and blanks.  Keyed by this file's path under demo/; the value is
# (KoAT's name, the bound as printed).
ABSYNTH_RUN = {
    "examples/no_loop.imp": ("no_loop", "5"),
    "examples/prnes.imp": ("prnes", "68.4795 max(0, -n) + 0.0526316 max(0, y)"),
    "examples/race.imp": ("race", "0.666667 max(0, 9 - h + t)"),
    "examples/rdbub.imp": ("rdbub", "max(0, n) + max(0, n)²"),
    "examples/rdwalk.imp": ("rdwalk", "2 max(0, 1 + n - x)"),
    "examples/simple_recursive.imp": ("simple_recursive", "1.5 max(0, n)"),
    "linear/2drwalk.imp": ("2drwalk", "2 max(0, 1 - d + n)"),
    "linear/C4B_t09.imp": ("C4B_t09", "17 max(0, x)"),
    "linear/C4B_t13.imp": ("C4B_t13", "1.25 max(0, x) + max(0, y)"),
    "linear/C4B_t15.imp": ("C4B_t15", "1.33333 max(0, x)"),
    "linear/C4B_t19.imp": ("C4B_t19", "max(0, 51 + i + k) + 2 max(0, i)"),
    "linear/C4B_t30.imp": ("C4B_t30", "0.5 max(0, 2 + x) + 0.5 max(0, 2 + y)"),
    "linear/C4B_t61.imp": ("C4B_t61", "0.5 max(0, -1 + l) + max(0, l)"),
    "linear/bayesian_network.imp": ("bayesian", "5 max(0, n)"),
    "linear/ber.imp": ("ber", "2 max(0, n - x)"),
    "linear/bin.imp": ("bin", "0.2 max(0, 9 + n)"),
    "linear/condand.imp": ("condand", "max(0, m) + max(0, n)"),
    "linear/cooling.imp": ("cooling", "0.42 max(0, 5 + t) + max(0, mt - st)"),
    "linear/coupon.imp": ("coupon", "21"),
    "linear/cowboy_duel.imp": ("cowboy_duel", "1.2"),
    "linear/cowboy_duel_3way.imp": ("cowboy_duel_3way", "2.08333"),
    "linear/fcall.imp": ("fcall", "2 max(0, n - x)"),
    "linear/filling_vol.imp": ("filling", "0.0172643 max(0, 2 + volToFill)"),
    "linear/geo.imp": ("geo", "5"),
    "linear/hyper.imp": ("hyper", "5 max(0, n - x)"),
    "linear/linear01.imp": ("linear01", "0.6 max(0, x)"),
    "linear/no_loop.imp": ("no_loop", "5"),
    "linear/prdwalk.imp": ("prdwalk", "1.14286 max(0, 4 + n - x)"),
    "linear/prnes.imp": ("prnes", "68.4795 max(0, -n) + 0.0526316 max(0, y)"),
    "linear/prseq.imp": ("prseq", "1.65 max(0, x - y) + 0.15 max(0, y)"),
    "linear/prspeed.imp": ("prspeed", "2 max(0, m - y) + 0.666667 max(0, n - x)"),
    "linear/race.imp": ("race", "0.666667 max(0, 9 - h + t)"),
    "linear/rdseql.imp": ("rdseql", "2.25 max(0, x) + max(0, y)"),
    "linear/rdspeed.imp": ("rdspeed", "2 max(0, m - y) + 0.666667 max(0, n - x)"),
    "linear/rdwalk.imp": ("rdwalk", "2 max(0, 1 + n - x)"),
    "linear/rejection_sampling.imp": ("sampling", "2 max(0, n)"),
    "linear/rfind_lv.imp": ("rfind_lv", "2"),
    "linear/rfind_mc.imp": ("rfind_mc", "max(0, k)"),
    "linear/robot.imp": ("robot", "0.384615 max(0, 6 + N)"),
    "linear/roulette.imp": ("roulette", "4.93333 max(0, 20 - n)"),
    "linear/sprdwalk.imp": ("sprdwalk", "2 max(0, n - x)"),
    "linear/trapped_miner.imp": ("miner", "7.5 max(0, n)"),
    "polynomial/complex.imp": ("complex", "18 max(0, M) max(0, N) + 9 max(0, N) + max(0, w)"),
    "polynomial/multirace.imp": ("multirace", "2 max(0, m) max(0, n) + 4 max(0, n)"),
    "polynomial/pol05.imp": ("pol05", "max(0, 2 + x) max(0, x) + 0.125 max(0, 2 + x)²"),
    "polynomial/pol06.imp": ("pol06", "2.05808e-06 + 0.624998 max(0, -minPrice + sPrice)"),
    "polynomial/pol07.imp": ("pol07", "1.5 max(0, -2 + n) max(0, -1 + n)"),
    "polynomial/rdbub.imp": ("rdbub", "max(0, n) + max(0, n)²"),
}


def round_up_printed(s):
    """A decimal at least the number a printed with six significant digits (C's %g) may have stood for: the
    printed value plus one unit in its sixth significant digit, as an exact decimal string."""
    from decimal import Decimal
    d = Decimal(s)
    if d == 0:
        return "0"
    up = d + Decimal(1).scaleb(d.adjusted() - 5)
    t = format(up, "f")
    return t if "." in t else t + ".0"


def absynth_bound(text):
    """Absynth's printed bound (`c max(0, e) max(0, e)² + ...`) as a pGCL expectation over int variables, each
    coefficient and constant rounded up (round_up_printed) so the result is at least the bound Absynth found."""
    terms, depth, cur = [], 0, ""
    for ch in text:
        depth += ch == "("
        depth -= ch == ")"
        if ch == "+" and depth == 0:
            terms.append(cur.strip())
            cur = ""
        else:
            cur += ch
    terms.append(cur.strip())
    out = []
    for t in terms:
        m = re.match(r"^([0-9.]+(?:e[-+]?\d+)?)?\s*(.*)$", t)
        coef, rest = m.group(1), m.group(2).strip()
        factors = []
        while rest:
            f = re.match(r"^max\(0,\s*([^()]*)\)(²?)\s*", rest)
            if not f:
                raise Refuse("a bound term outside c max(0, e)...: %r" % t)
            e = Expr(f.group(1), True).show()
            factors += ["([0 <= %s] * %s)" % (e, e)] * (2 if f.group(2) else 1)
            rest = rest[f.end():]
        parts = ([round_up_printed(coef)] if coef else []) + factors
        if not parts:
            raise Refuse("an empty bound term in %r" % text)
        out.append(" * ".join(parts))
    return " + ".join(out)


def absynth_draw(call, args):
    """The outcomes [(value, probability)] of Absynth's sampling call: unif(a, b) uniform on the integers a..b,
    ber(p, q) 1 with probability p/q and 0 otherwise, bin(n, p, q) binomial with n trials of probability p/q,
    hyper(n, r, m) hypergeometric (below) (KoAT's
    translations of the same programs read ber and bin so: BERNOULLI(1/2) for ber(1, 2), BINOMIAL(10, 0.5) for
    bin(10, 1, 2))."""
    from math import comb
    try:
        a = [int(x) for x in args]
    except ValueError:
        raise Refuse("a sampling call with arguments that are not integer constants: %s(%s)" % (call, ", ".join(args)))
    if call == "unif" and len(a) == 2 and a[0] <= a[1]:
        n = a[1] - a[0] + 1
        return [(v, Fraction(1, n)) for v in range(a[0], a[1] + 1)]
    if call == "ber" and len(a) == 2 and 0 <= a[0] <= a[1] and a[1] > 0:
        p = Fraction(a[0], a[1])
        return [(v, w) for v, w in ((1, p), (0, 1 - p)) if w != 0]
    if call == "bin" and len(a) == 3 and a[0] >= 0 and 0 <= a[1] <= a[2] and a[2] > 0:
        p = Fraction(a[1], a[2])
        return [(k, comb(a[0], k) * p ** k * (1 - p) ** (a[0] - k)) for k in range(a[0] + 1)
                if comb(a[0], k) * p ** k * (1 - p) ** (a[0] - k) != 0]
    if call == "hyper" and len(a) == 3 and 0 <= a[1] <= a[0] and 0 <= a[2] <= a[0]:
        # hypergeometric: the number of marked items among m drawn without replacement from n of which r are marked
        # (the file's comment: `hyper(n, r, m) where m <= n and r <= n`; KoAT's copy writes HYPERGEOMETRIC(30,3,2)
        # for hyper(30, 3, 2)).  The law is symmetric in r and m, so the order of those two cannot change it.
        n, r, m = a
        return [(k, Fraction(comb(r, k) * comb(n - r, m - k), comb(n, m))) for k in range(min(r, m) + 1)
                if comb(r, k) * comb(n - r, m - k) != 0]
    raise Refuse("a sampling call outside unif(a, b), ber(p, q), bin(n, p, q), hyper(n, r, m): %s(%s)"
                 % (call, ", ".join(args)))


def inline_procedures(lines):
    """Several procedures without parameters (Absynth's procedures share the global variables): the entry `start`
    with every call of another procedure replaced by that procedure's body, re-indented to the call's column, and
    every procedure's `var` line hoisted to the top.  Exact for calls that do not recurse; a recursive call (direct or
    through others) is refused, since pGCL has no procedures."""
    procs, cur = {}, None
    for ind, s in lines:
        m = re.match(r"^def\s+(\w+)\(\):$", s)
        if m and ind == 0:
            cur = m.group(1)
            procs[cur] = []
        elif cur is None:
            raise Refuse("a statement before the first procedure: %r" % s)
        else:
            procs[cur].append((ind, s))
    if "start" not in procs:
        raise Refuse("several procedures and none named start (the entry is not known)")
    decls = []

    def expand(name, stack):
        body = procs[name]
        if not body:
            raise Refuse("an empty procedure %s" % name)
        base = body[0][0]
        out = []
        for ind, s in body:
            if s.startswith("var "):
                decls.append(s[4:])
                continue
            m = re.match(r"^(\w+)\(\)$", s)
            if m and m.group(1) in procs:
                if m.group(1) in stack:
                    raise Refuse("a recursive procedure call: %s" % " -> ".join(stack + [m.group(1)]))
                out.extend((ind - base + i2, s2) for i2, s2 in expand(m.group(1), stack + [m.group(1)]))
                continue
            out.append((ind - base, s))
        return out

    body = expand("start", ["start"])
    head = [(4, "var " + ", ".join(decls))] if decls else []
    return [(0, "def start():")] + head + [(4 + i, s) for i, s in body]


def seal(items):
    """[(statement text, flags it may raise)] as statement texts: every statement after one that may raise a control
    flag (a `break`, a failed `assume`) runs only while those flags are 0, so it is wrapped in an `if` on them."""
    out = []
    for k, (t, raised) in enumerate(items):
        out.append(t)
        if raised and k + 1 < len(items):
            pad = re.match(r"^\t*", t).group(0)
            rest = "\n".join("\t" + l for s in seal(items[k + 1:]) for l in s.split("\n"))
            cond = " & ".join("%s = 0" % f for f in sorted(raised))
            out.append("%sif (%s) {\n%s\n%s} else {\n%s\tskip\n%s}" % (pad, cond, rest, pad, pad, pad))
            break
    return out


def ecoimp_line(s):
    """One statement of eco-imp's dialect (its src/PWhile/Parser.hs) in the Absynth spelling the reader takes: an
    invariant hint `while [inv] g:` / `if [inv] g:` dropped (the tool's hint, not part of the program's meaning),
    `nondet:` (a nondeterministic choice between its block and its `else:`) as `if *:`, `=>` as `>=`, and
    `x = rand(k)` for a constant k as `unif(0, k - 1)` (eco-imp's expectation of `rand n` is uniform on 0..n-1)."""
    s = re.sub(r"^(while|if)\s*\[[^\]]*\]\s*", r"\1 ", s)
    if re.match(r"^nondet\s*:$", s):
        return "if *:"
    s = s.replace("=>", ">=")
    m = re.match(r"^([A-Za-z_][A-Za-z_0-9]*)\s*=\s*rand\s*\(\s*(\d+)\s*\)$", s)
    if m:
        return "%s = unif(0, %d)" % (m.group(1), int(m.group(2)) - 1)
    return s


def absynth_program(text, ecoimp=False):
    # Absynth's files mix tabs and spaces within one block (`    var x` above `\twhile ...:`), consistently only
    # when a tab advances to the next multiple of four columns.  eco-imp's parser (megaparsec's indentation, default
    # tab width 8) advances a tab to the next multiple of eight, and its files need that (`\t\tx = ...` beside a
    # sixteen-space line in one block); `ecoimp` also reads the rest of its dialect (ecoimp_line).
    lines = amber_lines(text.expandtabs(8 if ecoimp else 4))
    if ecoimp:
        lines = [(i, ecoimp_line(s)) for i, s in lines]
    decls, assumes = [], []
    # global `var` lines may precede the procedure (KoAT's copies: `var x, n, z` above `def start():`); with a
    # single procedure a global is just one more variable of it
    while lines and lines[0][0] == 0 and lines[0][1].startswith("var "):
        decls.extend("int %s;" % vname(v.strip()) for v in lines[0][1][4:].split(","))
        lines = lines[1:]
    if sum(1 for _, s in lines if s.startswith("def ")) > 1:
        lines = inline_procedures(lines)
    if not lines or not re.match(r"^def\s+\w+\(\):$", lines[0][1]):
        raise Refuse("not a single procedure `def f():`")
    started = [False]
    # Control flags, all int and set to 0 at the start: HALT is raised by an `assume` that fails after the first
    # statement (the run stops there, as in KoAT's copies, where no transition is enabled when the guard is false),
    # and each loop that has a `break` or a nondeterministic guard has a flag of its own.  A loop's guard is conjoined
    # with `flag = 0` for each flag its body may raise, and the statements after one that may raise a flag run under
    # an `if` on it (seal), so a program that raises none is printed as before.
    HALT = "ctl_halt"
    flags = []

    def use(f):
        if f not in flags:
            flags.append(f)
        return f

    def block(i, ind, depth, loops):
        items = []
        pad = "\t" * depth
        while i < len(lines) and lines[i][0] == ind:
            _, s = lines[i]
            m = re.match(r"^var\s+(.*)$", s)
            if m:
                decls.extend("int %s;" % vname(v.strip()) for v in m.group(1).split(","))
                i += 1
                continue
            m = re.match(r"^assume\s+(.*)$", s)
            if m:
                g = guard(m.group(1).replace(" = ", " == "), True)[0]
                if not started[0] and depth == 0:
                    # an assumption before the first statement restricts the initial states
                    assumes.append(g)
                else:
                    items.append(("%sif (%s) {\n%s\tskip\n%s} else {\n%s\t%s := 1;\n%s}" % (pad, g, pad, pad, pad, use(HALT), pad),
                                  frozenset([HALT])))
                i += 1
                continue
            started[0] = True
            if s == "skip":
                items.append(("%sskip;" % pad, frozenset()))
                i += 1
                continue
            if s == "abort":
                # eco-imp's `abort`: the run stops and costs nothing more (its expected cost is 0), as a failed assume
                items.append(("%s%s := 1;" % (pad, use(HALT)), frozenset([HALT])))
                i += 1
                continue
            if s == "break":
                if not loops:
                    raise Refuse("a break outside a loop")
                items.append(("%s%s := 1;" % (pad, use(loops[-1])), frozenset([loops[-1]])))
                i += 1
                continue
            m = re.match(r"^tick(?![A-Za-z_0-9])\s*\(?(.*?)\)?$", s)
            if m:
                items.append(("%stick(%s);" % (pad, Expr(m.group(1), True).show()), frozenset()))
                i += 1
                continue
            m = re.match(r"^(while|if)\s+(.*):$", s)
            if m:
                cond = m.group(2).strip()
                nondet = cond in ("*", "random")
                if m.group(1) == "while":
                    brk = "ctl_brk%d" % (sum(1 for l in lines[:i] if re.match(r"^while\s", l[1])) + 1)
                    g = None if nondet or cond == "true" else guard(cond.replace(" = ", " == "), True)[0]
                    body, i, raised = block(i + 1, lines[i + 1][0], depth + 1, loops + [brk])
                    body = seal(body)
                    if nondet:
                        # `while random:` repeats the body or leaves, chosen nondeterministically at each test
                        # (KoAT's copies: an unweighted exit transition beside the loop's); pGCL's `{ body }[]{ exit }`
                        inner = "\n".join("\t" + l for b in body for l in b.split("\n"))
                        body = ["%s\t{\n%s\n%s\t}[]{\n%s\t\t%s := 1;\n%s\t}" % (pad, inner, pad, pad, use(brk), pad)]
                        raised = raised | {brk}
                    parts = ([g] if g else []) + ["%s = 0" % f for f in sorted(raised)]
                    if not parts:
                        raise Refuse("a `while true` loop that never leaves (no break)")
                    text = "%swhile (%s) {\n%s\n%s}" % (pad, " & ".join(parts), "\n".join(body), pad)
                    if brk in raised:
                        text += "\n%s%s := 0;" % (pad, brk)  # the loop may be entered again
                    items.append((text, frozenset(raised - {brk})))
                    continue
                g = None if nondet else guard(cond.replace(" = ", " == "), True)[0]
                body, i, r1 = block(i + 1, lines[i + 1][0], depth + 1, loops)
                els, r2 = [], frozenset()
                if i < len(lines) and lines[i] == (ind, "else:"):
                    els, i, r2 = block(i + 1, lines[i + 1][0], depth + 1, loops)
                body, els = seal(body), seal(els)
                if nondet:
                    # `if *` / `if random`: a nondeterministic branch (KoAT's translations make it two unweighted
                    # transitions); pGCL's `{ A }[]{ B }`, which an upper bound reads as the maximum
                    items.append(("%s{\n%s\n%s}[]{\n%s\n%s}" % (pad, "\n".join(body), pad,
                                                               "\n".join(els) or pad + "\tskip", pad), r1 | r2))
                else:
                    items.append(("%sif (%s) {\n%s\n%s} else {\n%s\n%s}" % (pad, g, "\n".join(body), pad,
                                                                          "\n".join(els) or pad + "\tskip", pad), r1 | r2))
                continue
            m = re.match(r"^prob\s*\((\d+)\s*,\s*(\d+)\):$", s)
            if m:
                a, b = int(m.group(1)), int(m.group(2))
                left, i, r1 = block(i + 1, lines[i + 1][0], depth + 1, loops)
                right, r2 = [(pad + "\tskip", frozenset())], frozenset()  # without else: skip with the other probability
                if i < len(lines) and lines[i] == (ind, "else:"):
                    right, i, r2 = block(i + 1, lines[i + 1][0], depth + 1, loops)
                items.append(("%s{\n%s\n%s}[%s]{\n%s\n%s}" % (pad, "\n".join(seal(left)), pad, num(Fraction(a, a + b)),
                                                             "\n".join(seal(right)), pad), r1 | r2))
                continue
            m = re.match(r"^([A-Za-z_][A-Za-z_0-9]*)\s*=\s*(.*)$", s)
            if m:
                x, rhs = m.groups()
                if re.search(r"\b(rand|random)\b|\*\s*$", rhs):
                    raise Refuse("a sampling or nondeterministic assignment outside unif, ber, bin and hyper")
                calls = list(re.finditer(r"\b(unif|ber|bin|hyper)\s*\(([^()]*)\)", rhs))
                if len(calls) > 1:
                    raise Refuse("two sampling calls in one assignment")
                if calls:
                    c = calls[0]
                    outcomes = absynth_draw(c.group(1), [a.strip() for a in c.group(2).split(",")])
                    arms = [("%s := %s;" % (vname(x), Expr(rhs[:c.start()] + "(%d)" % v + rhs[c.end():], True).show()), w)
                            for v, w in outcomes]
                    items.append((nested_choice(arms, pad), frozenset()))
                else:
                    items.append(("%s%s := %s;" % (pad, vname(x), Expr(rhs, True).show()), frozenset()))
                i += 1
                continue
            if re.match(r"^\w+\(\)$", s):
                raise Refuse("a procedure call (recursion): %s" % s)
            raise Refuse("a statement outside the subset read: %r" % s)
        return items, i, frozenset().union(*[r for _, r in items])

    start = 1
    while start < len(lines) and lines[start][1].startswith("var "):
        # the declarations need not share the body's indentation (pol05: `\tvar` above six-space statements)
        decls.extend("int %s;" % vname(v.strip()) for v in lines[start][1][4:].split(","))
        start += 1
    if start >= len(lines):
        raise Refuse("an empty procedure")
    items, i, _ = block(start, lines[start][0], 0, [])
    stmts = seal(items)
    if i != len(lines):
        raise Refuse("indentation the reader does not follow at line %r" % lines[i][1])
    # a variable assigned but missing from `var` (bayesian_network, rfind_mc, multirace) is declared too: Absynth
    # reads every variable as an integer whether listed or not, and the pGCL reader refuses an undeclared one
    declared = {d.split()[1].rstrip(";") for d in decls}
    for s in stmts:
        for x in re.findall(r"^\s*([A-Za-z_][A-Za-z_0-9]*) :=", s, re.M):
            if x not in declared:
                declared.add(x)
                decls.append("int %s;" % x)
    # and so is one only read (KoAT's selectsort reads an input `I` it never lists): an input, as every unassigned
    # variable is
    for s in stmts:
        for x in re.findall(r"\b[A-Za-z_][A-Za-z_0-9]*\b", s):
            if x not in declared and x not in RESERVED:
                declared.add(x)
                decls.append("int %s;" % x)
    if assumes:
        body = "\n".join("\t" + l for s in stmts for l in s.split("\n"))
        stmts = ["if (%s) {\n%s\n} else {\n\tskip\n}" % (" & ".join(assumes), body)]
    stmts = ["%s := 0;" % f for f in flags] + stmts
    return decls, stmts


def run_absynth(src, out):
    rows, refused = [], []
    root = os.path.join(src, "demo")
    for d, _, fs in sorted(os.walk(root)):
        for f in sorted(fs):
            if not f.endswith(".imp"):
                continue
            rel = os.path.relpath(os.path.join(d, f), root)
            if rel not in BOUNDS and rel not in ABSYNTH_RUN:
                refused.append((rel, "no bound stated and no run of Absynth on this text found: the question is to infer "
                                     "an upper bound on the expected cost"))
                continue
            text = open(os.path.join(d, f), encoding="utf-8").read()
            try:
                decls, stmts = absynth_program(text)
            except Refuse as e:
                refused.append((rel, str(e)))
                continue
            if rel in BOUNDS:
                words, qs = BOUNDS[rel]
                stem = rel.replace("/", "__").replace(".imp", "")
                queries = [(stem + ("_ub" if op == "<=" else "_lb") + ".pgcl", op, b, "valid",
                            "?Ert [0] %s %s: the file's comment" % (op, b),
                            ["# Absynth's demo/%s (tool_benchmark.zip, PLDI 2018), whose comment states: %s" % (rel, words),
                             "# Translated by script/gen_probprog_pgcl.py: every variable int, the cost the sum of the ticks, the query",
                             "# that statement as an expected-runtime bound at every initial state (expected: valid)."])
                           for op, b in qs]
            else:
                koat, printed = ABSYNTH_RUN[rel]
                b = absynth_bound(printed)
                queries = [(rel.replace("/", "__").replace(".imp", "") + "_absynth_ub.pgcl", "<=", b, "valid",
                            "?Ert [0] <= %s: Absynth's bound %s as KoAT's authors ran it (%s), rounded up" % (b, printed, koat),
                            ["# Absynth's demo/%s (tool_benchmark.zip, PLDI 2018), whose question is to infer an upper bound on the" % rel,
                             "# expected cost.  Translated by script/gen_probprog_pgcl.py: every variable int, the cost the sum of the",
                             "# ticks; the query is Absynth's own bound, %s, from its run on KoAT's copy %s.imp of this program" % (printed, koat),
                             "# (aprove-developers.github.io/ExpectedUpperBounds, Meyer, Hark and Giesl, TACAS 2021), each printed",
                             "# number raised by one unit in its sixth significant digit, at every initial state (expected: valid)."])]
            for name, op, b, expect, why, hdr in queries:
                # One query per file: two queries whose bounds multiply an int variable by a non-integer constant
                # (7.5 * n) stop the reader with a sort unification failure, though each alone is read.
                body = "\n".join(hdr) + "\n" + "\n".join(decls) + "\n\n" + "\n".join(stmts) + "\n\n" + \
                    "?Ert [0] %s %s\n" % (op, b)
                open(os.path.join(out, name), "w").write(body)
                rows.append((name, "demo/" + rel, expect, why))
    return rows, refused


# ---------------------------------------------------------------- KoAT (probabilistic)

# The bounds the tool page of Meyer, Hark and Giesl (TACAS 2021; aprove-developers.github.io/ExpectedUpperBounds, read
# 2026-11-14) prints for each of its 75 programs: KoAT's "Overall expected costbound" (None where it printed `inf`) and
# Absynth's "Water mark bound" (None where the page has no Absynth result).  eco-imp's bounds, the page's third column,
# are not used: the page's text has lost the `>=` of every `[e | e >= 0]` and the operator of its products (`MN`,
# `minPricesPrice`), so they cannot be read back without guessing.  Keyed by the page's program name.
KOAT_PAGE = {
    '2drwalk': ('43/3+43/3*Arg_2+43/3*Arg_3', '2 max(0, 1 - d + n)'),
    'C4B_t09': ('1+41*(1+7*Arg_2)+49*Arg_2', '17 max(0, x)'),
    'C4B_t13': ('10*(1+Arg_0)+2+2*(1+Arg_0+Arg_1)', '1.25 max(0, x) + max(0, y)'),
    'C4B_t132': ('10*(1+Arg_0)+2+2*(1+Arg_0+Arg_1)', None),
    'C4B_t15': ('3*Arg_0+Arg_1', '1.33333 max(0, x)'),
    'C4B_t19': ('151+Arg_1+2*Arg_0', 'max(0, 51 + i + k) + 2 max(0, i)'),
    'C4B_t30': ('2+2*(2+Arg_0+Arg_1)+3*(1+Arg_0+Arg_1)+3*(Arg_0+Arg_1)+Arg_0+Arg_1', '0.5 max(0, 2 + x) + 0.5 max(0, 2 + y)'),
    'C4B_t61': ('10*Arg_0+8', '0.5 max(0, -1 + l) + max(0, l)'),
    'alain.c': ('12*Arg_7+212+5*(1+max([max([2*Arg_10, 2*Arg_10*Arg_7+Arg_10+max([Arg_10, Arg_11])]), Arg_8]))*Arg_7', None),
    'bayesian': ('6*(1+Arg_0)+9+62*Arg_0', '5 max(0, n)'),
    'ber': ('2*Arg_0+2*Arg_1', '2 max(0, n - x)'),
    'bin': ('1/5*Arg_1+9/5', '0.2 max(0, 9 + n)'),
    'complex': ('2*(2*Arg_1+3*Arg_3+6*Arg_3*Arg_4)+Arg_2', '18 max(0, M) max(0, N) + 9 max(0, N) + max(0, w)'),
    'complex2': ('2*(2*Arg_1+3*Arg_3+6*Arg_3*Arg_4)+Arg_2', None),
    'condand': ('Arg_0+Arg_1', 'max(0, m) + max(0, n)'),
    'cooling': ('12*Arg_2+15*Arg_0+15*Arg_1', '0.42 max(0, 5 + t) + max(0, mt - st)'),
    'coupon': ('637/12', '21'),
    'cousot9': ('10+4*(1+2*Arg_0)*Arg_0+6*Arg_0+8*Arg_2', None),
    'cowboy_duel': ('6/5', '1.2'),
    'cowboy_duel_3way': ('9/2', '2.08333'),
    'ex_paper1.c': ('(1+Arg_11)*(Arg_10+Arg_9)+10*Arg_9+116+3*(Arg_10+Arg_9)*Arg_11+5*(Arg_10+Arg_9)+Arg_10+8*(1+Arg_10+Arg_9)', None),
    'fcall': ('1+2*Arg_0+2*Arg_1', '2 max(0, n - x)'),
    'fib_exp_size': ('2+2*max([1, 2^(Arg_3)])', None),
    'fig5': ('2*Arg_0+23', None),
    'fig6': ('50', None),
    'fig7': ('2', '2'),
    'filling': ('2/5*Arg_0+23/5', '0.0172643 max(0, 2 + volToFill)'),
    'geo': ('5', '5'),
    'geo_race': ('2*Arg_0+20+2*Arg_1', None),
    'hyper': ('5*Arg_0+5*Arg_1', '5 max(0, n - x)'),
    'knuth_morris_pratt.c': ('129+2*(1+2*(2+Arg_8))+26*(2+Arg_8)', None),
    'leading': ('2*Arg_0+2*Arg_0*Arg_0+2*Arg_1', None),
    'leading.1': ('2*Arg_0+2*Arg_0*Arg_2+2*Arg_1', None),
    'linear01': ('2*Arg_0', '0.6 max(0, x)'),
    'miner': ('9*Arg_2', '7.5 max(0, n)'),
    'multirace': ('(1+Arg_3)*(2*Arg_2+4)', '2 max(0, m) max(0, n) + 4 max(0, n)'),
    'multirace2': ('(1+Arg_3)*(2*Arg_2+4)+2*Arg_3', None),
    'neg_init_upd': ('2*Arg_0+2*Arg_1+4*Arg_2', None),
    'nested_break': ('(2*(2*max([max([1+Arg_1, 12]), 2+Arg_1])+24*(1+Arg_0)+3/2+Arg_1)+24)*(2+24*(1+Arg_0))+3+12*(1+Arg_0)', None),
    'nested_rdwalk': ('1+17/3*Arg_0', '0.666667 max(0, -1 + x) + 1.33333 max(0, x)'),
    'nested_size': ('(2+Arg_0+Arg_1)*Arg_1*Arg_1+2*((2+Arg_0+Arg_1)*Arg_1*Arg_1*Arg_1*Arg_1+2*Arg_2)', None),
    'no_loop': ('15', '5'),
    'nondet_countdown': ('1+8*Arg_0', None),
    'pol04': (None, '7.5 max(0, x) + 4.5 max(0, x)²'),
    'pol05': (None, 'max(0, 2 + x) max(0, x) + 0.125 max(0, 2 + x)²'),
    'pol06': (None, '2.05808e-06 + 0.624998 max(0, -minPrice + sPrice)'),
    'pol07': ('2*(2+2*Arg_2)*(2+2*Arg_2)+5+4*Arg_2', '1.5 max(0, -2 + n) max(0, -1 + n)'),
    'prdwalk': ('2*(16/7+4/7*Arg_0+4/7*Arg_1)', '1.14286 max(0, 4 + n - x)'),
    'prnes': ('10*(1/95*Arg_1+2000/171*(1+Arg_0))+9+40*(1+Arg_0)', '68.4795 max(0, -n) + 0.0526316 max(0, y)'),
    'prob_loop': (None, '5 + 2 max(0, s)'),
    'prseq': ('3*(10+Arg_0)+3/20*(3*(10+Arg_0)+Arg_1)', '1.65 max(0, x - y) + 0.15 max(0, y)'),
    'prseq2': ('3*(Arg_0+Arg_1)+3/20*(3*(Arg_0+Arg_1)+Arg_1)', None),
    'prseq_bin': ('3*(1/2+1/2*Arg_0+1/2*Arg_1)+3/20*(2*(1/2+1/2*Arg_0+1/2*Arg_1)+2*Arg_1)', '1.65 max(0, 1 + x - y) + 0.15 max(0, y)'),
    'prspeed': ('2*Arg_1+2*Arg_2+2/3*Arg_0+2/3*Arg_3', '2 max(0, m - y) + 0.666667 max(0, n - x)'),
    'race': ('2/3*Arg_0+7+2/3*Arg_1', '0.666667 max(0, 9 - h + t)'),
    'rank3.c': ('2*(2*Arg_5+2*Arg_5*max([4, 6*Arg_5]))+2*Arg_5*max([10, 15*Arg_5])+4*Arg_5*Arg_5+5*(2*Arg_5*max([12*Arg_5, 8])+4*Arg_5)+97+57*Arg_5', None),
    'rdbub': (None, 'max(0, n) + max(0, n)²'),
    'rdseql': ('8*Arg_0+Arg_1', '2.25 max(0, x) + max(0, y)'),
    'rdseql2': ('6*Arg_0+Arg_1', None),
    'rdspeed': ('8/3*Arg_0+8/3*Arg_3', '2 max(0, m - y) + 0.666667 max(0, n - x)'),
    'rdwalk': ('2+2*Arg_0+2*Arg_1', '2 max(0, 1 + n - x)'),
    'realheapsort': ('(1+Arg_0)*max([18, 6*Arg_0])+(2*(1+max([1+4*Arg_0, 13]))+Arg_0)*max([2*Arg_0, 6])+(3+max([1+4*Arg_0, 13]))*max([2*Arg_0, 6])+2*(1+Arg_0)+2*(1+Arg_0)*(1+Arg_0)+2*(1+Arg_0)*Arg_0+2*(1+Arg_0)*max([12, 4*Arg_0])+2*(2+2*(1+max([1+4*Arg_0, 13])))*max([2*Arg_0, 6])+2*Arg_0+24+3*max([3*Arg_0, 9])+6*(1+Arg_0)*(1+max([2*Arg_0, 6]))+max([1+4*Arg_0, 13])+max([2*Arg_0, 6])', None),
    'rfind_lv': ('2', '2'),
    'rfind_mc': ('2+3*Arg_0', 'max(0, k)'),
    'robot': ('254/9*Arg_8+77/9', '0.384615 max(0, 6 + N)'),
    'roulette': ('296/3+74/15*Arg_1', '4.93333 max(0, 20 - n)'),
    'sampling': ('3*Arg_3+3/4', '2 max(0, n)'),
    'selectsort': ('2*(1+Arg_2)*(2*(1+Arg_2)+2*Arg_2)+5+4*Arg_2', '4 + 1.5 max(0, -1 + C) max(0, C) + max(0, C)²'),
    'simple_nested': (None, None),
    'simple_recursive': ('3/2*Arg_0', '1.5 max(0, n)'),
    'spctrm': ('12*(2+2*Arg_13+2*Arg_14)+24*(1+Arg_13+Arg_14)+25+27*(1+Arg_16)+3*(1+2*Arg_13+2*Arg_14)+3*(1+Arg_16)*(2+2*Arg_9+3*(1+Arg_9+2*Arg_3)+4*Arg_3+6*(6*Arg_3+Arg_9))+4*Arg_9+6*Arg_3', None),
    'sprdwalk': ('2*Arg_0+2*Arg_1', '2 max(0, n - x)'),
    'trader': (None, '1.5 max(0, -minPrice + sPrice)'),
    'trunc_selectsort': ('(1+Arg_2)*(2*(1+Arg_2)+2*Arg_2)+3*Arg_2+4+4*(1+Arg_2)*Arg_2', None),
    'two_arrays2': ('282*Arg_4+9', '9 + 14 max(0, E)'),
}


def koat_start_args(text):
    """The argument names of the start term of a probabilistic .koat file, in order: KoAT's bounds name them Arg_0,
    Arg_1, ... by position."""
    m = re.search(r"\(STARTTERM\s*\(FUNCTIONSYMBOLS\s+([A-Za-z_0-9.]+)\)\)", text)
    if not m:
        raise Refuse("no start term in the .koat copy")
    a = re.search(r"^\s*" + re.escape(m.group(1)) + r"\(([^)]*)\)", text, re.M)
    if not a:
        raise Refuse("no rule of the start symbol in the .koat copy")
    return [x.strip() for x in a.group(1).split(",") if x.strip()]


def koat_bound(text, args, imp_vars):
    """KoAT's printed expected cost bound (`43/3+43/3*Arg_2`, products, parentheses, `max([a, b])`) as a pGCL
    expectation.  KoAT's bounds are functions of the absolute values of the initial values (its size bounds are on
    |x|), so Arg_i is the absolute value of the i-th argument of the .koat start term, whose name, compared without
    case, must be a variable of the .imp copy.  A power (`2^(Arg_3)`) is refused."""
    toks = re.findall(r"Arg_\d+|\d+|max\(\[|\]\)|[-+*/(),^]", text.replace(" ", ""))
    if "".join(toks) != text.replace(" ", ""):
        raise Refuse("a KoAT bound with a token the reader does not know: %r" % text)
    lower = {v.lower(): v for v in imp_vars}
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def eat(t=None):
        x = peek()
        if t is not None and x != t:
            raise Refuse("a KoAT bound the reader does not parse: %r" % text)
        pos[0] += 1
        return x

    def expr():
        out = [term()]
        while peek() == "+":
            eat()
            out.append(term())
        return out[0] if len(out) == 1 else "(" + " + ".join(out) + ")"

    def term():
        out = [factor()]
        while peek() == "*":
            eat()
            out.append(factor())
        return out[0] if len(out) == 1 else "(" + " * ".join(out) + ")"

    def factor():
        t = peek()
        if t is None:
            raise Refuse("a KoAT bound that ends early: %r" % text)
        if t == "^" or (pos[0] + 1 < len(toks) and toks[pos[0] + 1] == "^"):
            raise Refuse("a KoAT bound with a power: %r" % text)
        if t.isdigit():
            eat()
            q = Fraction(int(t))
            if peek() == "/":
                eat()
                q /= int(eat())
            return num(q)
        if t.startswith("Arg_"):
            eat()
            i = int(t[4:])
            if i >= len(args):
                raise Refuse("a KoAT bound naming Arg_%d of a start term with %d arguments" % (i, len(args)))
            v = lower.get(args[i].lower())
            if v is None:
                raise Refuse("the .koat argument %s (Arg_%d) is not a variable of the .imp copy" % (args[i], i))
            v = vname(v)
            return "([0 <= %s] * %s + [%s < 0] * (0 - %s))" % (v, v, v, v)
        if t == "(":
            eat()
            e = expr()
            eat(")")
            return e
        if t == "max([":
            eat()
            items = [expr()]
            while peek() == ",":
                eat()
                items.append(expr())
            eat("])")
            m = items[0]
            for b in items[1:]:
                m = "([%s >= %s] * %s + [%s < %s] * %s)" % (m, b, m, m, b, b)
            return m
        raise Refuse("a KoAT bound the reader does not parse: %r" % text)

    e = expr()
    if pos[0] != len(toks):
        raise Refuse("a KoAT bound the reader does not parse: %r" % text)
    return e


def run_koat(src, out):
    """KOAT_SRC is the directory script/fetch_benchmarks.sh koat-prob-tacas21 fills.  Each of the 75 programs is read
    from the copy KoAT's authors gave Absynth (input_absynth/<suite>/<name>.imp, Absynth's language, read as ABSYNTH
    above), and asked each bound the tool page records for it, one query per file: KoAT's own expected cost bound on
    its .koat copy (input_probabilistic_koat/<suite>/<name>.koat), and Absynth's bound on this .imp copy (each printed
    number raised in its sixth significant digit, as for Absynth's set)."""
    rows, refused = [], []
    for suite in ("Absynth-Suite", "KoAT-Suite"):
        d = os.path.join(src, "input_absynth", suite)
        for f in sorted(os.listdir(d)):
            if not f.endswith(".imp"):
                continue
            name = f[:-4]
            rel = "input_absynth/%s/%s" % (suite, f)
            if name not in KOAT_PAGE:
                refused.append((rel, "the tool page lists no program of this name"))
                continue
            kb, ab = KOAT_PAGE[name]
            try:
                decls, stmts = absynth_program(open(os.path.join(d, f), encoding="utf-8").read())
            except Refuse as e:
                refused.append((rel, str(e)))
                continue
            imp_vars = [x.split()[1].rstrip(";") for x in decls]
            imp_vars = [x[2:] if x.startswith("v_") and x[2:] in RESERVED else x for x in imp_vars]
            stem = "%s__%s" % (suite, name.replace(".", "_"))
            queries = []
            if kb is None:
                refused.append((rel + " (KoAT's bound)", "KoAT printed no finite expected cost bound (inf)"))
            else:
                kp = os.path.join(src, "input_probabilistic_koat", suite, name + ".koat")
                try:
                    b = koat_bound(kb, koat_start_args(open(kp, encoding="utf-8").read()), imp_vars)
                    queries.append((stem + "_koat_ub.pgcl", b, "valid",
                                    "?Ert [0] <= KoAT's bound %s on its .koat copy, Arg_i read as |x_i| (assumes the .koat "
                                    "and the .imp copy are one program; not checked file by file)" % kb,
                                    "KoAT's own expected cost bound on its .koat copy, %s, Arg_i being the absolute value of the" % kb,
                                    "i-th argument of the .koat start term (KoAT bounds absolute values)"))
                except Refuse as e:
                    refused.append((rel + " (KoAT's bound)", str(e)))
            if ab is None:
                refused.append((rel + " (Absynth's bound)", "the tool page has no Absynth bound for this program"))
            else:
                try:
                    b = absynth_bound(ab)
                    queries.append((stem + "_absynth_ub.pgcl", b, "valid",
                                    "?Ert [0] <= Absynth's bound %s on this .imp copy, rounded up" % ab,
                                    "Absynth's bound on this .imp copy, %s, each printed number raised by one unit in its" % ab,
                                    "sixth significant digit"))
                except Refuse as e:
                    refused.append((rel + " (Absynth's bound)", str(e)))
            for qname, b, expect, why, h1, h2 in queries:
                hdr = ["# KoAT's probabilistic example %s (KoAT2-Releases v1.1 examples.zip; Meyer, Hark and Giesl, TACAS 2021)," % name,
                       "# read from %s, the copy its authors gave Absynth.  The question is to infer an upper" % rel,
                       "# bound on the expected cost.  Translated by script/gen_probprog_pgcl.py koat: every variable int, the",
                       "# cost the sum of the ticks; the query is %s" % h1,
                       "# %s, from aprove-developers.github.io/ExpectedUpperBounds (read 2026-11-14)," % h2,
                       "# at every initial state (expected: valid)."]
                body = "\n".join(hdr) + "\n" + "\n".join(decls) + "\n\n" + "\n".join(stmts) + "\n\n" + \
                    "?Ert [0] <= %s\n" % b
                open(os.path.join(out, qname), "w").write(body)
                rows.append((qname, rel, expect, why))
    return rows, refused


# ---------------------------------------------------------------- eco-imp (NCH-18)

def ecoimp_merge_samples(text):
    """For comparison only: eco-imp's files sample into a temporary, `r = D(args)` then `x = x + r`, where Absynth's
    write `x = x + D(args)`.  When every statement that reads r is directly preceded, at its own indentation, by such
    a sampling into r (so r is never read across a loop's back edge or a branch), each pair becomes the one statement
    with D(args) in r's place.  The two programs then differ only in r's values, which no cost and no guard reads."""
    code = [l.split("#", 1)[0].rstrip() for l in text.expandtabs(8).split("\n")]
    samp = re.compile(r"^(\s*)([A-Za-z_][A-Za-z_0-9]*)\s*=\s*((?:unif|ber|bin|hyper)\s*\([^()]*\))\s*$")
    for r in sorted({m.group(2) for m in map(samp.match, code) if m}):
        word = re.compile(r"\b%s\b" % re.escape(r))
        ok, pairs = True, []
        for i, c in enumerate(code):
            m = samp.match(c)
            if (m and m.group(2) == r) or re.match(r"^\s*var\s", c):
                continue
            if word.search(c):
                prev = samp.match(code[i - 1]) if i else None
                if not (prev and prev.group(2) == r and len(word.findall(c)) == 1
                        and len(c) - len(c.lstrip()) == len(prev.group(1)) and not re.match(r"^\s*%s\s*=" % re.escape(r), c)):
                    ok = False
                    break
                pairs.append(i)
        if ok and pairs:
            for i in pairs:
                code[i] = word.sub(samp.match(code[i - 1]).group(3), code[i])
                code[i - 1] = ""
            code = [c for c in code if c.strip() or c == ""]
    return "\n".join(code)


def canonical(decls, stmts):
    """A program text up to the case of variable names (when that renames bijectively) and up to declared
    variables that no statement mentions: the comparison under which two copies are one program."""
    body = "\n".join(stmts)
    # an `assume a and b` is one conjunction in parentheses, two `assume` lines a bare one
    body = re.sub(r"^if \(\((.*)\)\) \{$", r"if (\1) {", body, flags=re.M)
    used = sorted({x for x in re.findall(r"\b[A-Za-z_][A-Za-z_0-9]*\b", body) if x not in RESERVED})
    if len({x.lower() for x in used}) == len(used):
        body = re.sub(r"\b[A-Za-z_][A-Za-z_0-9]*\b", lambda m: m.group(0) if m.group(0) in RESERVED else m.group(0).lower(), body)
    return body


def run_ecoimp(src, out, absynth_src, koat_src):
    """ECOIMP_SRC is the directory script/fetch_benchmarks.sh ecoimp-examples fills; its examples/NCH-18 are
    Absynth's programs as eco-imp's authors re-encoded them.  Each is read in eco-imp's dialect and compared with the
    copies whose bounds are on record and already asked (Absynth's demo/ and KoAT's input_absynth/ copies, and KoAT's
    input_ecoimp/ copy, which KoAT's authors give as the same program): a file that is one of those programs is
    recorded in duplicates.tsv and not written again; any other is a program with no bound on record, refused."""
    rows, refused, dups = [], [], []
    have = {}
    for d, _, fs in sorted(os.walk(os.path.join(absynth_src, "demo"))):
        for f in sorted(fs):
            rel = os.path.relpath(os.path.join(d, f), os.path.join(absynth_src, "demo"))
            if f.endswith(".imp") and (rel in BOUNDS or rel in ABSYNTH_RUN):
                try:
                    have.setdefault(f, []).append(("absynth demo/" + rel, canonical(*absynth_program(open(os.path.join(d, f)).read()))))
                except Refuse:
                    pass
    for suite in ("Absynth-Suite", "KoAT-Suite"):
        for sub, eco in (("input_absynth", False), ("input_ecoimp", True)):
            d = os.path.join(koat_src, sub, suite)
            for f in sorted(os.listdir(d)) if os.path.isdir(d) else []:
                if f.endswith(".imp") and f[:-4] in KOAT_PAGE:
                    try:
                        txt = open(os.path.join(d, f)).read()
                        prog = absynth_program(ecoimp_merge_samples(txt) if eco else txt, ecoimp=eco)
                        absynth_program(open(os.path.join(koat_src, "input_absynth", suite, f)).read())  # asked?
                    except (Refuse, OSError):
                        continue
                    have.setdefault(f, []).append(("koat-prob %s/%s/%s" % (sub, suite, f), canonical(*prog)))
    root = os.path.join(src, "examples", "NCH-18")
    for d, _, fs in sorted(os.walk(root)):
        for f in sorted(fs):
            if not f.endswith(".imp"):
                continue
            rel = "examples/NCH-18/" + os.path.relpath(os.path.join(d, f), root)
            text = open(os.path.join(d, f), encoding="utf-8").read()
            try:
                absynth_program(text, ecoimp=True)
                mine = canonical(*absynth_program(ecoimp_merge_samples(text), ecoimp=True))
            except Refuse as e:
                refused.append((rel, "eco-imp's dialect not read: %s" % e))
                continue
            same = [w for w, c in have.get(f, []) if c == mine]
            if same:
                dups.append((rel, "; ".join(same)))
            elif f in have:
                refused.append((rel, "a program different from the copies of the same name whose bounds are asked (%s); no "
                                     "bound on record for this text (eco-imp's own bounds are in its OOPSLA 2020 paper, not read)"
                                % ", ".join(w for w, _ in have[f])))
            else:
                refused.append((rel, "no copy of this name with a bound on record; no bound on record for this text (eco-imp's "
                                     "own bounds are in its OOPSLA 2020 paper, not read)"))
    with open(os.path.join(out, "duplicates.tsv"), "w") as fh:
        fh.write("source\tthe same program as (already asked there)\n")
        for r in dups:
            fh.write("\t".join(r) + "\n")
    return rows, refused


# ---------------------------------------------------------------- Exist

# Exist (Bao, Trivedi, Pathak, Hsu, Roy, CAV 2022) samples each program as a Python function of its repository's
# ex_prog.py; the loops below are those functions written in CoAR's pGCL, with the variable kinds of each program's
# configuration file (configuration_files/<name>.json): a "Probs" name is the choice weight p, p1 or p2, fixed per
# instantiation below; an "Integers" or "Booleans" name is `nat`, because the paper takes expectations over states
# whose variables are non-negative, except where the program makes it negative (Mart's c, Prinsys's x: `int`).
# The postexpectation is the configuration file's ("post"), which for Bin1 is x where the paper's table prints n.
EXIST_PROGRAMS = {
    "Geo0": ("nat flip;\nnat z;", "while (flip = 0) {\n\t{ flip := 1; }[p1]{ z := z + 1; }\n}", "z"),
    "Geo1": ("nat flip;\nnat z;\nnat x;", "while (flip = 0) {\n\t{ flip := 1; }[p1]{ x := x * 2; z := z + 1; }\n}", "z"),
    "Geo2": ("nat flip;\nnat z;\nnat x;", "while (flip = 0) {\n\t{ flip := 1; }[p1]{ x := x + 1; z := z + 1; }\n}", "z"),
    "Fair": ("nat c1;\nnat c2;\nnat count;",
             "while (c1 + c2 = 0) {\n\t{ c1 := 1; count := count + 1; }[p1]{ c1 := 0; }\n"
             "\t{ c2 := 1; count := count + 1; }[p2]{ c2 := 0; }\n}", "count"),
    "Mart": ("nat rounds;\nnat b;\nint c;",
             "while (b > 0) {\n\t{ c := c + b; b := 0; }[p]{ c := c - b; b := 2 * b; }\n\trounds := rounds + 1;\n}", "rounds"),
    "BiasDir": ("nat x;\nnat y;",
                "while (x = y) {\n\t{ x := 1; }[p]{ x := 0; }\n\t{ y := 1; }[p]{ y := 0; }\n}", "x"),
    "Prinsys": ("int x;", "while (x = 0) {\n\t{ x := 0; }[p1]{ { x := 0 - 1; }[p2]{ x := 1; } }\n}", "[x = 1]"),
    "RevBin": ("nat x;\nnat z;", "while (x > 0) {\n\t{ x := x - 1; }[p]{ skip }\n\tz := z + 1;\n}", "z"),
    "Detm": ("nat count;\nnat x;", "while (x <= 10) {\n\tx := x + 1;\n\tcount := count + 1;\n}", "count"),
    "Bin0": ("nat n;\nnat x;\nnat y;", "while (n > 0) {\n\t{ x := x + y; }[p]{ skip }\n\tn := n - 1;\n}", "x"),
    "Bin1": ("nat x;\nnat n;\nnat M;", "while (n < M) {\n\t{ x := x + 1; }[p]{ skip }\n\tn := n + 1;\n}", "x"),
    "Bin2": ("nat n;\nnat x;\nnat y;", "while (n > 0) {\n\t{ x := x + n; }[p]{ x := x + y; }\n\tn := n - 1;\n}", "x"),
    "Sum0": ("nat n;\nnat x;", "while (n > 0) {\n\t{ x := x + n; }[p]{ skip }\n\tn := n - 1;\n}", "x"),
    "Gambler": ("nat z;\nnat x;\nnat y;",
                "while (x > 0 & y > x) {\n\t{ x := x + 1; }[0.5]{ x := x - 1; }\n\tz := z + 1;\n}", "z"),
    "DepRV": ("nat n;\nnat x;\nnat y;", "while (n > 0) {\n\t{ x := x + 1; }[0.5]{ y := y + 1; }\n\tn := n - 1;\n}", "x * y"),
    "LinExp": ("nat n;\nnat z;\nnat x1;\nnat x2;\nnat x3;",
               "while (n > 0) {\n\t{ x1 := 1; }[0.5]{ x1 := 0; }\n\t{ x2 := 1; }[0.5]{ x2 := 0; }\n"
               "\t{ x3 := 1; }[0.5]{ x3 := 0; }\n"
               "\tif (x1 + x2 + x3 >= 1) { z := z + 1; } else { skip }\n"
               "\tif (x1 + (1 - x2) + x3 >= 1) { z := z + 1; } else { skip }\n"
               "\tif ((1 - x1) + x2 + x3 >= 1) { z := z + 1; } else { skip }\n\tn := n - 1;\n}", "z"),
    "GeoAr": ("nat z;\nnat x;\nnat y;",
              "while (not (z = 0)) {\n\ty := y + 1;\n\t{ z := 0; }[p]{ x := x + y; }\n}", "x"),
    "Duel": ("nat t;\nnat c;",
             "while (c = 1) {\n\tif (t = 1) { { c := 0; }[p1]{ t := 0; } } else { { c := 0; }[p2]{ t := 1; } }\n}", "t"),
}

# The weights each program is instantiated at: CoAR's pGCL refuses a bound on a loop whose choice weight is a
# variable (an `rparam` included), so p is fixed.
EXIST_INST = {1: [{"p": "0.5", "p1": "0.5", "p2": "0.5"}, {"p": "0.25", "p1": "0.25", "p2": "0.75"}]}

# The exact invariants: Table 1 of the paper (arXiv 2106.05421v4, p. 22), except LinExp and DepRV, whose correct
# invariants the text states (p. 23).  Each becomes two queries, wp >= I and wp <= I, at every initial state.
# `expect` is our own derivation of the true wp, given where it differs from the paper.
EXIST_EXACT = [
    ("BiasDir", "x + [x = y] * (0.5 - 0.2 * x * x - 0.2 * y * y - 0.2 * x * y - 0.2 * x - 0.2 * y)", None,
     "Table 1; equals the true wp (1/2 at x = y) only where x and y are 0 or 1, so asked at those states"),
    ("Bin0", "x + [n > 0] * ([not (y = 0)] * p * n * y)", None, "Table 1"),
    ("Bin1", "x + [n < M] * (M * p - n * p)", None, "Table 1 (post x, as the configuration file says)"),
    ("Bin2", "x + [n > 0] * (p * n * n - p * n * y + n * y)", ("valid", "not valid"),
     "Table 1; our derivation gives x + [n > 0] * (p * n * (n + 1) / 2 + (1 - p) * n * y), below the table's for n >= 2"),
    ("Detm", "count + [x <= 10] * (11 - x)", None, "Table 1"),
    ("Fair", "count + [c1 + c2 = 0] * (p1 + p2) / (p1 + p2 - p1 * p2)", None, "Table 1"),
    ("Gambler", "z + [x > 0 & y > x] * x * (y - x)", None, "Table 1"),
    ("Geo0", "z + [flip = 0] * (1 - p1) / p1", None, "Table 1"),
    ("Geo1", "z + [flip = 0] * (1 - p1) / p1", None, "Table 1"),
    ("Geo2", "z + [flip = 0] * (1 - p1) / p1", None, "Table 1"),
    ("Mart", "rounds + [b > 0] * (1 / p)", None, "Table 1"),
    ("Prinsys", "[x = 1] + [x = 0] * (1 - p2)", None, "Table 1"),
    ("RevBin", "z + [x > 0] * (x / p)", None, "Table 1"),
    ("Sum0", "x + [n > 0] * (0.5 * p * n * n + 0.5 * p * n)", None, "Table 1"),
    ("LinExp", "z + [n > 0] * 2.625 * n", None, "the text, p. 23"),
    ("DepRV", "x * y + [n > 0] * (0.25 * n * n + 0.5 * n * x + 0.5 * n * y - 0.25 * n)", None, "the text, p. 23"),
]

# The sub-invariant questions of Tables 3-4 (pp. 25-26): is preE <= wp at every initial state, `?Ex [post] >= preE`,
# at the second instantiation.  The paper designed four preEs not to be sub-invariants (p. 24: BiasDir [x != y] * x,
# DepRV, Gambler x * (y - x), Geo0 [flip = 0] * (1 - p1)); not being a sub-invariant is an inductiveness property,
# so the bound itself may still hold: `expect` is our derivation over non-negative states.
EXIST_SUB = [
    ("BiasDir", "[not (x = y)] * x", "valid", "designed not a sub-invariant (p. 24); the bound holds: wp is x off the diagonal, 1/2 on it"),
    ("BiasDir", "[x = y] * 0.5", "valid", "Table 3"),
    ("Bin0", "x + [n > 0] * (p * n * y)", "valid", "Table 3 (Exist found none)"),
    ("Bin0", "x", "valid", "Table 3"),
    ("Bin1", "x + [n < M] * (p * M - p * n)", "valid", "Table 3, post x (Exist found none)"),
    ("Bin1", "x", "valid", "Table 3, post x (the table prints preE n)"),
    ("Bin2", "x + [n > 0] * ((1 - p) * n * y)", "valid", "Table 3 (Exist found none)"),
    ("Bin2", "x", "valid", "Table 3"),
    ("DepRV", "x * y + [n > 0] * (0.25 * n * n)", "not valid",
     "designed not a sub-invariant (p. 24); the bound fails at x = y = 0, n >= 1, where wp is n * n / 4 - n / 4"),
    ("DepRV", "x * y", "valid", "Table 3"),
    ("Detm", "count + [x <= 10]", "valid", "Table 3"),
    ("Detm", "count", "valid", "Table 3"),
    ("Duel", "c * (0 - p1 + p2 - p1 * p2) + 1", "no source", "Table 3 (Exist found none; no ground truth stated)"),
    ("Fair", "count + [c1 + c2 = 0] * (p1 + p2)", "valid", "Table 3"),
    ("Fair", "count", "valid", "Table 3"),
    ("Mart", "rounds + [b > 0]", "valid", "Table 3"),
    ("Mart", "rounds", "valid", "Table 3"),
    ("Gambler", "z", "valid", "Table 4"),
    ("Gambler", "x * (y - x)", "valid", "designed not a sub-invariant (p. 24); the bound holds: x * (y - x) > 0 only inside the guard, where wp adds it to z >= 0"),
    ("Geo0", "z + [flip = 0] * (1 - p1)", "valid", "Table 4"),
    ("Geo0", "z", "valid", "Table 4"),
    ("Geo0", "[flip = 0] * (1 - p1)", "valid", "designed not a sub-invariant (p. 24); the bound holds: (1 - p1) <= (1 - p1) / p1 and z >= 0"),
    ("Geo1", "z", "valid", "Table 4"),
    ("Geo2", "z", "valid", "Table 4"),
    ("GeoAr", "x + [not (z = 0)] * y * (1 - p) / p", "valid", "Table 4 (Exist found none); wp adds a non-negative term to it"),
    ("GeoAr", "x", "valid", "Table 4"),
    ("LinExp", "z + [n > 0] * 2", "valid", "Table 4"),
    ("LinExp", "z + [n > 0] * 2 * n", "valid", "Table 4"),
    ("Prinsys", "[x = 1]", "valid", "Table 4"),
    ("RevBin", "z + [x > 0] * x", "valid", "Table 4"),
    ("RevBin", "z", "valid", "Table 4"),
    ("Sum0", "x + [n > 0] * (p * n * n / 2)", "valid", "Table 4 (Exist found none); p n n / 2 <= p n (n + 1) / 2"),
    ("Sum0", "x + [n > 0] * (p * n / 2)", "valid", "Table 4"),
]


def subst(text, inst):
    return re.sub(r"\b(p1|p2|p)\b", lambda m: inst[m.group(1)], text)


def exist_file(name, inst, query, hdr):
    decls, body, post = EXIST_PROGRAMS[name]
    return "\n".join("# " + h for h in hdr) + "\n" + decls + "\n\n" + subst(body, inst) + "\n\n" + subst(query, inst) + "\n"


def run_exist(src, out):
    rows, refused = [], []
    if not os.path.exists(os.path.join(src, "ex_prog.py")):
        sys.exit("no ex_prog.py under %s" % src)
    where = "Exist's %s (github.com/JialuJialu/Exist at 7823c929a9, ex_prog.py), written in pGCL by script/gen_probprog_pgcl.py"
    for name, inv, expect, why in EXIST_EXACT:
        weighted = re.search(r"\bp[12]?\b", EXIST_PROGRAMS[name][1] + inv)
        for k, inst in enumerate(EXIST_INST[1] if weighted else EXIST_INST[1][:1]):
            tag = "p%d" % (k + 1)
            if name == "BiasDir":
                # the table's invariant is the wp only on {0,1}-valued states: ask there, as numbers
                cases = [("x00", "x := 0;\ny := 0;\n"), ("x11", "x := 1;\ny := 1;\n")]
            else:
                cases = [("", "")]
            for suffix, init in cases:
                for op, d in (("<=", "ub"), (">=", "lb")):
                    q = "?Ex [%s] %s %s" % (EXIST_PROGRAMS[name][2], op, "0.5" if init else inv)
                    exp = expect[0 if op == "<=" else 1] if expect else "valid"
                    hdr = [where % name + ".",
                           "Exact invariant (%s): wp = %s; weights %s.  Expected: %s." %
                           (why, inv if not init else "0.5 at x = y in {0, 1}", ", ".join("%s = %s" % kv for kv in sorted(inst.items())), exp)]
                    fname = "exact_%s_%s%s_%s.pgcl" % (name, tag, "_" + suffix if suffix else "", d)
                    text = exist_file(name, inst, q, hdr)
                    if init:
                        decls, body, post = EXIST_PROGRAMS[name]
                        text = "\n".join("# " + h for h in hdr) + "\n" + decls + "\n\n" + init + subst(body, inst) + "\n\n" + q + "\n"
                    open(os.path.join(out, fname), "w").write(text)
                    rows.append((fname, "ex_prog.py:" + name, exp, why))
    inst = EXIST_INST[1][1]
    for i, (name, pre, expect, why) in enumerate(EXIST_SUB):
        q = "?Ex [%s] >= %s" % (EXIST_PROGRAMS[name][2], pre)
        hdr = [where % name + ".", "Sub-invariant question (%s): preE <= wp; weights %s.  Expected: %s." %
               (why, ", ".join("%s = %s" % kv for kv in sorted(inst.items())), expect)]
        fname = "sub_%s_%02d.pgcl" % (name, i)
        open(os.path.join(out, fname), "w").write(exist_file(name, inst, q, hdr))
        rows.append((fname, "ex_prog.py:" + name, expect, why))
    for name in sorted(EXIST_PROGRAMS):
        if name not in {n for n, *_ in EXIST_EXACT}:
            refused.append((name, "no exact invariant stated by the paper (Table 1: '-'); only its sub-invariant rows are asked"))
    return rows, refused


def main():
    if not ((len(sys.argv) == 4 and sys.argv[1] in ("amber", "absynth", "exist", "koat"))
            or (len(sys.argv) == 6 and sys.argv[1] == "ecoimp")):
        sys.exit(__doc__)
    tool, src, out = sys.argv[1:4]
    os.makedirs(out, exist_ok=True)
    if tool == "ecoimp":
        rows, refused = run_ecoimp(src, out, sys.argv[4], sys.argv[5])
    else:
        rows, refused = {"amber": run_amber, "absynth": run_absynth, "exist": run_exist, "koat": run_koat}[tool](src, out)
    with open(os.path.join(out, "translated.tsv"), "w") as fh:
        fh.write("output\tsource\texpected\twhy\n")
        for r in rows:
            fh.write("\t".join(r) + "\n")
    with open(os.path.join(out, "refused.tsv"), "w") as fh:
        fh.write("source\treason\n")
        for r in refused:
            fh.write("\t".join(r) + "\n")
    print("%s: %d outputs, %d refused" % (tool, len({r[0] for r in rows}), len(refused)))


if __name__ == "__main__":
    main()
