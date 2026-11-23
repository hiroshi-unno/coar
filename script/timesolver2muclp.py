#!/usr/bin/env python3
"""Translate a TimeSolver input (a timed automaton and a predicate equation system, PES) into muCLP.

    python3 -I script/timesolver2muclp.py IN.in [-o OUT.hes] [--header FILE] [--report]

TimeSolver (github.com/jkeiren/TimeSolver; Zhang and Cleaveland, RTSS 2005; Fontana and Cleaveland, FORMATS 2014)
reads a file with sections #define, CLOCKS, CONTROL, INITIALLY, PREDICATE, START, EQUATIONS, INVARIANT and
TRANSITIONS (its lexer pes.l and grammar pes.y define them).  A state is a valuation of the control variables
(integers, initially 0 or the value CONTROL gives) and of the clocks (non-negative reals, initially 0, or any
valuation of the INITIALLY zone).  The answer is "valid" when every initial state satisfies the START predicate.

The translation, what it assumes and what it guarantees:
  * every predicate variable X becomes a muCLP predicate X (p1: int) .. (pm: int) (x1: real) .. (xn: real) over all
    control variables and clocks, in declaration order; the equations keep the input's order and fixpoint signs (in
    TimeSolver's semantics, as in muCLP's, the first equation is the outermost); TimeSolver's equation numbers are
    not read by its prover and are ignored here;
  * a formula is translated against an environment mapping each state variable to a term: a reset [x] maps the
    clock to 0, [p=c] the control variable to c, [x=y] and [p=q] copy; each is applied to the state before the
    formula under it is read, so (F[A1])[A2] reads F at A1(A2(s)), as the prover's forward reading does;
  * \\forall time(F) is forall d >= 0. INV(s + d) => F(s + d) and \\exists time(F) is exists d >= 0. INV(s + d) /\\
    F(s + d), INV being the location invariant (the conjunction of the INVARIANT lines whose condition holds).  This
    is the timed automaton's time advance (every point of [0, d] satisfies the invariant) because every invariant
    constraint is past-closed (an upper bound x < c or x <= c on one clock, or a difference x - y ~ c): an invariant
    with any other constraint is refused, since the two readings then differ;
  * \\exists time\\rel[F1](F2) is exists d >= 0. INV(s+d) /\\ F2(s+d) /\\ (forall e. 0 <= e < d => F1(s+e)), and
    \\forall time\\rel[F1](F2) is forall d >= 0. INV(s+d) => (F2(s+d) \\/ exists e. 0 <= e < d /\\ F1(s+e))
    (Fontana's relativised operators, the second the dual of the first);
  * \\forall time({P}) and \\exists time({P}) are P, as TimeSolver's grammar reads them (a control proposition does not
    change with time); this agrees with the quantified reading at every state that satisfies its invariant;
  * \\AllAct(F) is the conjunction, over every transition, of (source condition /\\ guard /\\ INV(target)) =>
    F(target), and \\ExistAct(F) the disjunction of source condition /\\ guard /\\ INV(target) /\\ F(target); the target
    applies the transition's clock copies [[x=y],..] (the last listed first), then its resets, then its control
    assignments, the order TimeSolver's prover applies them in; the source's invariant is not required (an action
    needs its guard and the target's invariant only);
  * the body of an action operator that itself holds an action operator is written once, as an auxiliary
    predicate AuxN_X over the same parameters with a non-recursive equation placed after the input's equations
    (sign: that of X, the equation it came from), and applied at each transition's target; without it, nested
    operators multiply the output by the number of transitions per level.  Substituting a non-recursive equation's
    body for its predicate does not change any solution, so this is exact;
  * AbleWaitInf, "every delay keeps the invariant", is written without a quantifier as INV(s) /\\ no satisfied
    INVARIANT line bounds a single clock from above (exact for past-closed invariants); UnableWaitInf is its
    negation;
  * L -> R needs a left side free of predicate variables and of time and action operators, as TimeSolver requires,
    and is (not L) \\/ R; || and |s| are both disjunction;
  * the query is forall x1 .. xn: real. (x >= 0 /\\ INITIALLY) => START(p_init, x), or START(p_init, 0, .., 0) when
    there is no INITIALLY section (TimeSolver's default zone, every clock 0).
It refuses, with exit status 2 and the reason on stderr: a syntax error, an undeclared name, an undefined macro, a
predicate used without an equation or with two, an implication whose left side has a predicate variable or a time or
action operator, and an invariant constraint that is not past-closed.  --report prints facts about the input on
stderr ("note: ..." lines: alternation between fixpoint signs, |s| between two non-propositional formulas, an
implication whose left side TimeSolver's prover evaluates differently from the implication, INITIALLY, diagonal
constraints, clock copies) for the generator's census; it changes nothing in the output.
"""
import argparse
import re
import sys


class Refuse(Exception):
    pass


# ---------------------------------------------------------------- lexer (TimeSolver's pes.l)
KEYWORDS = {"CLOCKS", "CONTROL", "PREDICATE", "EQUATIONS", "TRUE", "FALSE", "START", "mu", "nu", "INITIALLY",
            "INVARIANT", "TRANSITIONS", "AbleWaitInf", "UnableWaitInf", "time"}
TOKEN_RE = re.compile(r"""
   (?P<ws>[ \t\r\n]+)
 | (?P<comment2>//[^\n]*)
 | (?P<comment1>/\*)
 | (?P<bs>\\forall|\\exists|\\AllAct|\\ExistAct)
 | (?P<timerel>time\\rel)
 | (?P<define>\#define)
 | (?P<sym>!=|==|>=|<=|&&|\|\||\|s\||->|[:,;\[\](){}+\-=<>])
 | (?P<int>[0-9]+)
 | (?P<word>[A-Za-z][A-Za-z0-9]*)
""", re.X)


def lex(text):
    toks = []
    i, n = 0, len(text)
    while i < n:
        m = TOKEN_RE.match(text, i)
        if not m:
            raise Refuse("lexical error at %r" % text[i:i + 20])
        kind = m.lastgroup
        s = m.group(kind)
        if kind == "comment1":
            j = text.find("*/", m.end())
            if j < 0:
                raise Refuse("unterminated comment")
            i = j + 2
            continue
        i = m.end()
        if kind in ("ws", "comment2"):
            continue
        if kind == "word":
            # flex takes the longest match and, between equal lengths, the earlier rule: keywords first; then an
            # identifier's class is fixed by its first letter (X-Z predicate variables, p and q control variables,
            # C macros, the other lower-case letters followed by digits only clocks)
            if s in KEYWORDS:
                toks.append(("kw", s))
            elif re.fullmatch(r"[X-Z][A-Za-z0-9]*", s):
                toks.append(("pred", s))
            elif re.fullmatch(r"[pq][A-Za-z0-9]*", s):
                toks.append(("ctl", s))
            elif re.fullmatch(r"C[A-Za-z0-9]*", s):
                toks.append(("const", s))
            elif re.fullmatch(r"[a-or-z][0-9]*", s):
                toks.append(("clk", s))
            else:
                raise Refuse("token %r is no identifier of TimeSolver's language" % s)
        elif kind == "int":
            toks.append(("int", int(s)))
        elif kind == "bs":
            toks.append(("kw", s))
        elif kind == "timerel":
            toks.append(("kw", "time\\rel"))
        elif kind == "define":
            toks.append(("kw", "#define"))
        else:
            toks.append(("sym", s))
    toks.append(("eof", None))
    return toks


# ---------------------------------------------------------------- parser (TimeSolver's pes.y)
CMP = ("<", "<=", "==", ">=", ">")
BINOP = {"->": (1, "imply"), "||": (2, "or"), "|s|": (3, "ors"), "&&": (4, "and")}


def unbrace(e):
    return e[1] if e[0] == "brace" else e


def propositional(e):
    k = e[0]
    if k in ("bool", "catom"):
        return True
    if k in ("and", "or", "ors"):
        return propositional(e[1]) and propositional(e[2])
    return False


def predicate_free(e):
    k = e[0]
    if k in ("bool", "catom", "clk"):
        return True
    if k in ("and", "or", "ors"):
        return predicate_free(e[1]) and predicate_free(e[2])
    return False


class Parser:
    def __init__(self, toks):
        self.t = toks
        self.i = 0
        self.defines = {}
        self.clocks = []
        self.controls = []  # (name, initial value)
        self.initially = None  # list of clock atoms
        self.preds = []
        self.start = None
        self.eqs = []  # (number, sign, name, expr)
        self.invs = []  # (condition, clock atom)
        self.trans = []  # dict(src, guard, dest, resets, assigns)

    def peek(self, k=0):
        return self.t[min(self.i + k, len(self.t) - 1)]

    def at(self, kind, val=None, k=0):
        tk = self.peek(k)
        return tk[0] == kind and (val is None or tk[1] == val)

    def take(self, kind, val=None):
        tk = self.peek()
        if tk[0] != kind or (val is not None and tk[1] != val):
            raise Refuse("syntax error: expected %s %s, found %s %s" % (kind, val or "", tk[0], tk[1]))
        self.i += 1
        return tk[1]

    def ctl_names(self):
        return [c for c, _ in self.controls]

    def need_clock(self, x):
        if x not in self.clocks:
            raise Refuse("undeclared clock %s" % x)
        return x

    def need_ctl(self, p):
        if p not in self.ctl_names():
            raise Refuse("undeclared control variable %s" % p)
        return p

    def comma_list(self, item):
        xs = [item()]
        while self.at("sym", ","):
            self.take("sym")
            xs.append(item())
        return xs

    # x ~ c and x - y ~ c (pes.y's "constraints"; a macro is accepted in x ~ C only, as there)
    def clock_atom(self):
        x = self.need_clock(self.take("clk"))
        y = None
        if self.at("sym", "-"):
            self.take("sym")
            y = self.need_clock(self.take("clk"))
        op = self.take("sym")
        if op not in CMP:
            raise Refuse("syntax error: comparison expected after a clock, found %s" % op)
        if y is None and self.at("const"):
            c = self.take("const")
            if c not in self.defines:
                raise Refuse("macro %s not defined" % c)
            return ("clk", x, y, op, self.defines[c])
        return ("clk", x, y, op, self.take("int"))

    def ctl_atom(self):
        p = self.need_ctl(self.take("ctl"))
        op = self.take("sym")
        if op not in CMP + ("!=",):
            raise Refuse("syntax error: comparison expected after a control variable")
        return ("catom", p, op, self.take("int"))

    def parse(self):
        while self.at("kw", "#define"):
            self.take("kw")
            c = self.take("const")
            self.defines[c] = self.take("int")
        self.take("kw", "CLOCKS"); self.take("sym", ":"); self.take("sym", "{")
        self.clocks = self.comma_list(lambda: self.take("clk"))
        self.take("sym", "}")
        self.take("kw", "CONTROL"); self.take("sym", ":"); self.take("sym", "{")
        while self.at("ctl"):
            p = self.take("ctl")
            v = 0
            if self.at("sym", "("):  # the number of values, for the reader only (pes.y)
                self.take("sym"); self.take("int"); self.take("sym", ")")
            elif self.at("sym", "="):
                self.take("sym"); v = self.take("int")
            self.controls.append((p, v))
            if not self.at("sym", ","):
                break
            self.take("sym")
        self.take("sym", "}")
        if self.at("kw", "INITIALLY"):
            self.take("kw"); self.take("sym", ":")
            self.initially = [self.clock_atom()]
            while self.at("sym", "&&"):
                self.take("sym")
                self.initially.append(self.clock_atom())
        self.take("kw", "PREDICATE"); self.take("sym", ":"); self.take("sym", "{")
        self.preds = self.comma_list(lambda: self.take("pred"))
        self.take("sym", "}")
        self.take("kw", "START"); self.take("sym", ":")
        self.start = self.take("pred")
        self.take("kw", "EQUATIONS"); self.take("sym", ":"); self.take("sym", "{")
        while self.at("int"):
            n = self.take("int"); self.take("sym", ":")
            sign = self.take("kw")
            if sign not in ("mu", "nu"):
                raise Refuse("syntax error: mu or nu expected")
            name = self.take("pred")
            if name not in self.preds:
                raise Refuse("undeclared predicate %s" % name)
            self.take("sym", "=")
            self.eqs.append((n, sign, name, unbrace(self.expr())))
            if self.at("sym", ";"):
                self.take("sym")
        self.take("sym", "}")
        if self.at("kw", "INVARIANT"):
            self.take("kw"); self.take("sym", ":")
            while not self.at("eof") and not self.at("kw", "TRANSITIONS"):
                cond = self.src_or()
                self.take("sym", "->")
                self.invs.append((cond, self.clock_atom()))
        if self.at("kw", "TRANSITIONS"):
            self.take("kw"); self.take("sym", ":")
            while self.at("sym", "("):
                self.transition()
        self.take("eof")

    # trans_source_list: control atoms under && and || with parentheses (&& binding tighter, as %left gives)
    def src_or(self):
        e = self.src_and()
        while self.at("sym", "||"):
            self.take("sym")
            e = ("or", e, self.src_and())
        return e

    def src_and(self):
        e = self.src_prim()
        while self.at("sym", "&&"):
            self.take("sym")
            e = ("and", e, self.src_prim())
        return e

    def src_prim(self):
        if self.at("sym", "("):
            self.take("sym")
            e = self.src_or()
            self.take("sym", ")")
            return e
        return self.ctl_atom()

    def guard_list(self):
        g = [self.clock_atom()]
        while self.at("sym", "&&"):
            self.take("sym")
            g.append(self.clock_atom())
        return g

    def transition(self):
        self.take("sym", "(")
        src, guard = ("bool", True), []
        if not self.at("sym", ")"):
            if self.at("clk"):
                guard = self.guard_list()
            else:
                src = self.src_or()
                if self.at("sym", ","):
                    self.take("sym")
                    guard = self.guard_list()
        self.take("sym", ")")
        self.take("sym", "->")
        dest, resets, assigns = [], [], []
        if self.at("sym", "("):
            self.take("sym")

            def item():
                p = self.need_ctl(self.take("ctl"))
                self.take("sym", "=")
                return (p, self.take("int"))
            dest = self.comma_list(item)
            self.take("sym", ")")
        if self.at("sym", "{"):
            self.take("sym")
            resets = self.comma_list(lambda: self.need_clock(self.take("clk")))
            self.take("sym", "}")
        if self.at("sym", "["):
            self.take("sym")

            def item2():
                self.take("sym", "[")
                x = self.need_clock(self.take("clk"))
                self.take("sym", "=")
                y = self.need_clock(self.take("clk"))
                self.take("sym", "]")
                return (x, y)
            assigns = self.comma_list(item2)
            self.take("sym", "]")
        self.take("sym", ";")
        self.trans.append(dict(src=src, guard=guard, dest=dest, resets=resets, assigns=assigns))

    # expr: binary operators by precedence (low to high ->, ||, |s|, &&), all left-associative, and postfix [..]
    # binding tighter than any of them (pes.y's %left declarations)
    def expr(self, minp=1):
        e = self.postfix()
        while self.at("sym") and self.peek()[1] in BINOP and BINOP[self.peek()[1]][0] >= minp:
            prec, name = BINOP[self.take("sym")]
            r = self.expr(prec + 1)
            e = (name, unbrace(e), unbrace(r))
        return e

    def postfix(self):
        e = self.primary()
        while self.at("sym", "["):
            self.take("sym")
            if self.at("clk") and self.at("sym", "=", 1):
                x = self.need_clock(self.take("clk")); self.take("sym", "=")
                e = ("assign", unbrace(e), x, self.need_clock(self.take("clk")))
            elif self.at("clk"):
                e = ("reset", unbrace(e), self.comma_list(lambda: self.need_clock(self.take("clk"))))
            elif self.at("ctl") and self.at("sym", "=", 1) and self.at("ctl", None, 2):
                p = self.need_ctl(self.take("ctl")); self.take("sym", "=")
                e = ("replace", unbrace(e), p, self.need_ctl(self.take("ctl")))
            else:
                def item():
                    p = self.need_ctl(self.take("ctl"))
                    self.take("sym", "=")
                    return (p, self.take("int"))
                e = ("sub", unbrace(e), self.comma_list(item))
            self.take("sym", "]")
        return e

    def primary(self):
        tk = self.peek()
        if tk in (("kw", "\\forall"), ("kw", "\\exists")):
            q = self.take("kw")
            if self.at("kw", "time"):
                self.take("kw")
                self.take("sym", "(")
                body = self.expr()
                self.take("sym", ")")
                if body[0] == "brace":  # \forall time({P}) is P (pes.y)
                    return body[1]
                return ("forall" if q == "\\forall" else "exists", body)
            self.take("kw", "time\\rel")
            self.take("sym", "[")
            rel = unbrace(self.expr())
            self.take("sym", "]")
            self.take("sym", "(")
            body = unbrace(self.expr())
            self.take("sym", ")")
            return ("forall_rel" if q == "\\forall" else "exists_rel", rel, body)
        if tk in (("kw", "\\AllAct"), ("kw", "\\ExistAct")):
            q = self.take("kw")
            self.take("sym", "(")
            body = unbrace(self.expr())
            self.take("sym", ")")
            return ("allact" if q == "\\AllAct" else "existact", body)
        if tk == ("kw", "AbleWaitInf"):
            self.take("kw")
            return ("able",)
        if tk == ("kw", "UnableWaitInf"):
            self.take("kw")
            return ("unable",)
        if tk == ("kw", "TRUE"):
            self.take("kw")
            return ("bool", True)
        if tk == ("kw", "FALSE"):
            self.take("kw")
            return ("bool", False)
        if tk[0] == "pred":
            p = self.take("pred")
            if p not in self.preds:
                raise Refuse("undeclared predicate %s" % p)
            return ("pred", p)
        if tk[0] == "clk":
            return self.clock_atom()
        if tk[0] == "ctl":
            return self.ctl_atom()
        if tk == ("sym", "("):
            self.take("sym")
            e = unbrace(self.expr())
            self.take("sym", ")")
            return e
        if tk == ("sym", "{"):
            # {exprProp}: control propositions only (pes.y), before || or as the whole body of a time quantifier
            self.take("sym")
            e = unbrace(self.expr())
            self.take("sym", "}")
            if not propositional(e):
                raise Refuse("{..} holds more than control propositions")
            return ("brace", e)
        raise Refuse("syntax error at %s %s" % tk)


# ---------------------------------------------------------------- formulas of the output
# ("T",) ("F",) ("atom", lhs, op, rhs) ("and", [..]) ("or", [..]) ("imp", a, b) ("q", "forall"|"exists", var, body)
# ("app", X, [args])
T, F = ("T",), ("F",)
NEG = {"<": ">=", "<=": ">", "=": "!=", "!=": "=", ">=": "<", ">": "<="}


def mk_and(xs):
    out = []
    for x in xs:
        if x == F:
            return F
        if x != T:
            out.extend(x[1] if x[0] == "and" else [x])
    return T if not out else out[0] if len(out) == 1 else ("and", out)


def mk_or(xs):
    out = []
    for x in xs:
        if x == T:
            return T
        if x != F:
            out.extend(x[1] if x[0] == "or" else [x])
    return F if not out else out[0] if len(out) == 1 else ("or", out)


def mk_imp(a, b):
    if a == F or b == T:
        return T
    if a == T:
        return b
    if b == F:
        return neg(a)
    return ("imp", a, b)


def neg(f):
    k = f[0]
    if k == "T":
        return F
    if k == "F":
        return T
    if k == "atom":
        return ("atom", f[1], NEG[f[2]], f[3])
    if k == "and":
        return mk_or([neg(x) for x in f[1]])
    if k == "or":
        return mk_and([neg(x) for x in f[1]])
    if k == "imp":
        return mk_and([f[1], neg(f[2])])
    raise Refuse("internal: negation of a formula with a predicate or a quantifier")


def quant(q, d, body):
    # a quantifier whose body is constant is that constant (the range of reals is not empty)
    return body if body in (T, F) else ("q", q, d, body)


def cmp_static(a, op, b):
    return {"<": a < b, "<=": a <= b, "=": a == b, "!=": a != b, ">=": a >= b, ">": a > b}[op]


def show(f, top=True):
    k = f[0]
    if k == "T":
        return "true"
    if k == "F":
        return "false"
    if k == "atom":
        s = "%s %s %s" % (f[1], f[2], f[3])
    elif k == "and":
        s = " /\\ ".join(show(x, False) for x in f[1])
    elif k == "or":
        s = " \\/ ".join(show(x, False) for x in f[1])
    elif k == "imp":
        s = "%s => %s" % (show(f[1], False), show(f[2], False))
    elif k == "q":
        s = "%s (%s: real). %s" % (f[1], f[2], show(f[3], True))
    elif k == "app":
        return f[1] + "".join(" (%s)" % a for a in f[2])
    else:
        raise AssertionError(k)
    return s if top else "(" + s + ")"


def real(c):
    return "%d.0" % c


# ---------------------------------------------------------------- translation
class Translator:
    def __init__(self, ps):
        self.ps = ps
        self.ctl = ps.ctl_names()
        self.clk = list(ps.clocks)
        self.fresh = 0
        self.aux, self.aux_names = [], {}
        self.cur_eq, self.cur_sign = None, None
        for _, a in ps.invs:
            _, x, y, op, c = a
            if y is None and op not in ("<", "<="):
                raise Refuse("invariant constraint %s %s %d is not past-closed: reading time advance at its end "
                             "point (TimeSolver) and on the whole interval (the timed automaton) differ" % (x, op, c))

    def aux_pred(self, body):
        """The name of a predicate whose equation is `body` read at the predicate's own parameters.  Its equation is
        placed after every equation of the input and does not mention itself (a body defines only predicates for
        strictly smaller bodies), so its fixpoint sign is immaterial: it gets the sign of the equation it came from,
        which keeps every dependency cycle through it of one sign."""
        key = (self.cur_sign, repr(body))
        if key not in self.aux_names:
            name = "Aux%d_%s" % (len(self.aux_names) + 1, self.cur_eq)
            self.aux_names[key] = name
            saved = self.fresh
            self.fresh = 0
            text = show(self.tr(body, self.initial_env()))
            self.fresh = saved
            self.aux.append((name, self.cur_sign, text))
        return self.aux_names[key]

    def new_delay(self):
        self.fresh += 1
        return "dt_%d" % self.fresh

    # environment: a control variable -> an int literal or a variable name; a clock -> (base variable or None,
    # the delays added since), i.e. base + d1 + .. + dk, or d1 + .. + dk after a reset
    def initial_env(self):
        env = {p: p for p in self.ctl}
        env.update({x: (x, ()) for x in self.clk})
        return env

    def order(self, v):
        return (0, self.clk.index(v)) if v in self.clk else (1, int(v[3:]))

    def lin(self, env, x):
        base, ds = env[x]
        out = {}
        for v in ((base,) if base is not None else ()) + ds:
            out[v] = out.get(v, 0) + 1
        return out

    def catom(self, env, p, op, c):
        op = "=" if op == "==" else op
        v = env[p]
        if isinstance(v, int):
            return T if cmp_static(v, op, c) else F
        return ("atom", v, op, str(c))

    def cond(self, env, e):
        k = e[0]
        if k == "bool":
            return T if e[1] else F
        if k == "catom":
            return self.catom(env, e[1], e[2], e[3])
        if k == "and":
            return mk_and([self.cond(env, e[1]), self.cond(env, e[2])])
        if k in ("or", "ors"):
            return mk_or([self.cond(env, e[1]), self.cond(env, e[2])])
        raise Refuse("internal: not a control condition")

    def clk_atom(self, env, x, y, op, c):
        op = "=" if op == "==" else op
        lin = self.lin(env, x)
        if y is not None:
            for v, k in self.lin(env, y).items():
                lin[v] = lin.get(v, 0) - k
        lin = sorted(((v, k) for v, k in lin.items() if k != 0), key=lambda t: self.order(t[0]))
        if not lin:
            return T if cmp_static(0, op, c) else F
        pos = [v for v, k in lin for _ in range(max(k, 0))]
        lhs = " + ".join(pos) if pos else "0.0"
        for v, k in lin:
            lhs += "".join(" - " + v for _ in range(max(-k, 0)))
        return ("atom", lhs, op, real(c))

    def inv(self, env):
        return mk_and([mk_imp(self.cond(env, cd), self.clk_atom(env, *a[1:])) for cd, a in self.ps.invs])

    def elapse(self, env, d):
        out = dict(env)
        for x in self.clk:
            b, ds = env[x]
            out[x] = (b, ds + (d,))
        return out

    def target(self, env, t):
        e = dict(env)
        for x, y in reversed(t["assigns"]):
            e[x] = e[y]
        for x in t["resets"]:
            e[x] = (None, ())
        for p, v in t["dest"]:
            e[p] = v
        return e

    def able(self, env):
        parts = [self.inv(env)]
        for cd, a in self.ps.invs:
            if a[2] is None:  # an upper bound on one clock: time cannot pass it
                parts.append(neg(self.cond(env, cd)))
        return mk_and(parts)

    def args(self, env):
        out = [str(env[p]) for p in self.ctl]
        for x in self.clk:
            lin = sorted(self.lin(env, x).items(), key=lambda t: self.order(t[0]))
            out.append(" + ".join(v for v, k in lin for _ in range(k)) if lin else "0.0")
        return out

    def tr(self, e, env):
        k = e[0]
        if k == "bool":
            return T if e[1] else F
        if k == "catom":
            return self.catom(env, e[1], e[2], e[3])
        if k == "clk":
            return self.clk_atom(env, *e[1:])
        if k == "and":
            return mk_and([self.tr(e[1], env), self.tr(e[2], env)])
        if k in ("or", "ors"):
            return mk_or([self.tr(e[1], env), self.tr(e[2], env)])
        if k == "imply":
            if not predicate_free(e[1]):
                raise Refuse("the left side of an implication has a predicate variable or a time or action operator")
            return mk_imp(self.tr(e[1], env), self.tr(e[2], env))
        if k == "pred":
            return ("app", e[1], self.args(env))
        if k in ("reset", "sub", "assign", "replace"):
            env2 = dict(env)
            if k == "reset":
                for x in e[2]:
                    env2[x] = (None, ())
            elif k == "sub":
                for p, v in e[2]:
                    env2[p] = v
            else:
                env2[e[2]] = env[e[3]]
            return self.tr(e[1], env2)
        if k in ("forall", "exists"):
            d = self.new_delay()
            env2 = self.elapse(env, d)
            guard = mk_and([("atom", d, ">=", "0.0"), self.inv(env2)])
            body = self.tr(e[1], env2)
            if k == "forall":
                return quant("forall", d, mk_imp(guard, body))
            return quant("exists", d, mk_and([guard, body]))
        if k in ("exists_rel", "forall_rel"):
            d, d2 = self.new_delay(), self.new_delay()
            env2, env3 = self.elapse(env, d), self.elapse(env, d2)
            before = mk_and([("atom", d2, ">=", "0.0"), ("atom", d2, "<", d)])
            guard = mk_and([("atom", d, ">=", "0.0"), self.inv(env2)])
            if k == "exists_rel":
                rel = quant("forall", d2, mk_imp(before, self.tr(e[1], env3)))
                return quant("exists", d, mk_and([guard, self.tr(e[2], env2), rel]))
            rel = quant("exists", d2, mk_and([before, self.tr(e[1], env3)]))
            return quant("forall", d, mk_imp(guard, mk_or([self.tr(e[2], env2), rel])))
        if k in ("allact", "existact"):
            aux = None
            if any(x[0] in ("allact", "existact") for x in subterms(e[1])):
                # the body holds another action operator: written out under each transition it would multiply the
                # output by the number of transitions per nesting level (FISCHER-8-M4 nests five), so the body
                # becomes a predicate of its own, defined once by a non-recursive equation
                aux = self.aux_pred(e[1])
            parts = []
            for t in self.ps.trans:
                env2 = self.target(env, t)
                enabled = mk_and([self.cond(env, t["src"])] + [self.clk_atom(env, *g[1:]) for g in t["guard"]] +
                                 [self.inv(env2)])
                if enabled == F:
                    continue
                body = ("app", aux, self.args(env2)) if aux else self.tr(e[1], env2)
                parts.append(mk_imp(enabled, body) if k == "allact" else mk_and([enabled, body]))
            return mk_and(parts) if k == "allact" else mk_or(parts)
        if k == "able":
            return self.able(env)
        if k == "unable":
            return neg(self.able(env))
        raise Refuse("internal: unknown node %s" % k)


# ---------------------------------------------------------------- census facts
def subterms(e):
    yield e
    for x in e[1:]:
        if isinstance(x, tuple) and x and isinstance(x[0], str):
            yield from subterms(x)


def report(ps):
    sign = {n: s for _, s, n, _ in ps.eqs}
    deps = {n: {x[1] for x in subterms(e) if x[0] == "pred"} for _, _, n, e in ps.eqs}
    reach = {n: set(deps[n]) for n in deps}
    changed = True
    while changed:
        changed = False
        for n in reach:
            new = set().union(*[reach.get(m, set()) for m in reach[n]]) if reach[n] else set()
            if not new <= reach[n]:
                reach[n] |= new
                changed = True
    alt = sorted({n for n in reach for m in reach[n] if n in reach.get(m, set()) and sign[n] != sign[m]})

    def or_with_clock(x):
        if x[0] in ("or", "ors"):
            return not (propositional(x[1]) and propositional(x[2])) or or_with_clock(x[1]) or or_with_clock(x[2])
        if x[0] == "and":
            return or_with_clock(x[1]) or or_with_clock(x[2])
        return False
    allsub = [x for _, _, _, e in ps.eqs for x in subterms(e)]
    ors = sum(1 for x in allsub if x[0] == "ors" and not (propositional(x[1]) or propositional(x[2])))
    imp = sum(1 for x in allsub if x[0] == "imply" and or_with_clock(x[1]))
    diag = any(a[2] is not None for a in [i[1] for i in ps.invs] + [g for t in ps.trans for g in t["guard"]] +
               [x for x in allsub if x[0] == "clk"] + (ps.initially or []))
    return ["alternation: %s" % ("yes (" + " ".join(alt) + ")" if alt else "no"),
            "or_simple_nonpropositional: %d" % ors,
            "imply_left_or_with_clock: %d" % imp,
            "initially: %s" % ("yes" if ps.initially else "no"),
            "diagonal_constraints: %s" % ("yes" if diag else "no"),
            "clock_copies_in_transitions: %d" % sum(len(t["assigns"]) for t in ps.trans),
            "transitions: %d" % len(ps.trans),
            "equations: %d" % len(ps.eqs)]


def translate(text, header=None):
    ps = Parser(lex(text))
    ps.parse()
    names = [n for _, _, n, _ in ps.eqs]
    if len(set(names)) != len(names):
        raise Refuse("a predicate variable has two equations")
    # a declared predicate variable may lack an equation as long as no formula uses it (TimeSolver reads such files)
    for _, _, _, e in ps.eqs:
        for x in subterms(e):
            if x[0] == "pred" and x[1] not in names:
                raise Refuse("predicate %s is used and has no equation" % x[1])
    if ps.start not in names:
        raise Refuse("START predicate %s has no equation" % ps.start)
    tr = Translator(ps)
    params = " ".join(["(%s: int)" % p for p in tr.ctl] + ["(%s: real)" % x for x in tr.clk])
    eqs = []
    for _, sign, name, e in ps.eqs:
        tr.fresh = 0
        tr.cur_eq, tr.cur_sign = name, sign
        eqs.append("%s %s: bool =%s %s;" % (name, params, sign, show(tr.tr(e, tr.initial_env()))))
    for name, sign, text in tr.aux:
        eqs.append("%s %s: bool =%s %s;" % (name, params, sign, text))
    init = dict(ps.controls)
    env = {p: init[p] for p in tr.ctl}
    if ps.initially:
        env.update({x: (x, ()) for x in tr.clk})
        zone = mk_and([("atom", x, ">=", "0.0") for x in tr.clk] + [tr.clk_atom(env, *a[1:]) for a in ps.initially])
        query = "forall %s. %s" % (" ".join("(%s: real)" % x for x in tr.clk),
                                   show(mk_imp(zone, ("app", ps.start, tr.args(env)))))
    else:
        env.update({x: (None, ()) for x in tr.clk})
        query = show(("app", ps.start, tr.args(env)))
    out = []
    if header:
        out.append("/*\n" + header.replace("*/", "* /").rstrip("\n") + "\n*/")
    out += [query, "s.t."] + eqs
    return "\n".join(out) + "\n", report(ps)


def main():
    ap = argparse.ArgumentParser(description="TimeSolver PES to muCLP")
    ap.add_argument("input")
    ap.add_argument("-o", "--output")
    ap.add_argument("--header")
    ap.add_argument("--report", action="store_true")
    a = ap.parse_args()
    with open(a.input, encoding="utf-8") as f:
        text = f.read()
    header = None
    if a.header:
        with open(a.header, encoding="utf-8") as f:
            header = f.read()
    try:
        out, rep = translate(text, header)
    except Refuse as e:
        print("refused: %s" % e, file=sys.stderr)
        sys.exit(2)
    if a.report:
        for line in rep:
            print("note: " + line, file=sys.stderr)
    if a.output:
        with open(a.output, "w", encoding="utf-8") as f:
            f.write(out)
    else:
        sys.stdout.write(out)


if __name__ == "__main__":
    main()
