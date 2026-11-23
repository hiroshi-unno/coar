#!/usr/bin/env python3
"""Translate the `.prob` programs of the LexRSM benchmark set into QFL almost-sure termination questions (`.qhes`).

    python3 -I script/gen_lexrsm_qhes.py [--source acn] [--pgcl PGCL_DIR] SRC_DIR OUT_DIR

SRC_DIR is LazyLexRSM's `examples/` directory (fetched by script/fetch_benchmarks.sh lazylexrsm), or with
`--source acn` the `examples/` of Agrawal, Chatterjee and Novotny's own artifact (script/fetch_benchmarks.sh
acn-popl18, the same language: LazyLexRSM's copies of its three experiment directories are byte-identical); OUT_DIR receives
`<dir>/<stem>.qhes` per program and `refused.tsv`.  Nothing is solved.

SOURCE.  Takisaka, Zhang, Wang and Liu, "Lexicographic Ranking Supermartingales with Lazy Lower Bounds", CAV 2024
(doi:10.1007/978-3-031-65633-0_19), whose set extends that of Agrawal, Chatterjee and Novotny, "Lexicographic ranking
supermartingales", POPL 2018 (doi:10.1145/3158122).  The question of every program is almost-sure termination (AST)
from every initial valuation (the papers' Section 3).  The language, as the artifact's parser (files/Parser.cpp)
reads it: `var x, y;`, an optional assumption `[c]` on the initial valuation, `x := e` (`e / k` with a constant k), `skip`, `;`, `if c then S else S fi`, `if prob(p) then S else S fi`,
`if * then S else S fi` (nondeterminism), `while c do S od`, conditions with `and`, `or` and comparisons, linear
expressions, `[a, b]` (a sample from the uniform distribution on [a, b]) and `[m, l, u]` (a sample from some
distribution with mean m and support [l, u]).

TRANSLATION.  AST from a state is wp[P](1) = 1 there, and with nondeterminism the probability is the infimum over
schedulers, so a nondeterministic choice is `min`.  The program becomes, as in script/gen_sar_pgcl.py, one `mu`
function per loop over the whole state (`if c then wp(body, F) else k`), assignments substituting, `prob` a weighted
sum, `[a, b]` the integral `unif r. ...` at a + (b - a) * r, and termination the call `Y` of `Y : real =nu Y`, the
accepting sink.  The question is `forall (v_x : real) ... . P v_x ... >= 1.0`: the probability of reaching Y is 1
from every valuation at the program's entry, under every scheduler; the almost-sure procedure synthesises an invariant
of the states reached from there (Kura and Unno, PLDI 2026, Theorem 5.10, with the invariant of its Appendix E.1).
The variables are universal (`forall`).  Under `exists` they would be parameters the solver chooses (unknowns of its
constraint problem, like the template coefficients), so that form asks whether SOME initial valuation terminates, and
a first version of this script, which asked it, was answered by choosing one outside the loop.  Asked of every
reachable state, not of every state of every loop head as the second version did (with no initial call): the
reachable ones are what the question is about, and what the source papers certify given their invariants.  An
assumption `[c]` sends the initial valuations outside it to Y from P.  `[m, l, u]` determines only a mean and a support, and the source's question is AST
for every such distribution; the translation asks it for one of them, the uniform distribution on the widest interval
centred on m inside [l, u] (on [m - 1, m + 1] when both ends are infinite), an approximation implied by the source's
question and recorded in the file's header.  A variable that is read but neither declared nor assigned (realshellsort's
`array_size`, for which the paper's Table 2 reports results) is a constant of the state and becomes one more argument.
"""
import os
import re
import sys
from fractions import Fraction

TOK = re.compile(r"\s*(?:(-?infty)|(\d+\.\d*|\.\d+|\d+)|([A-Za-z_][A-Za-z_0-9]*)|(:=|<=|>=|==|!=|[-+*/<>=;,()\[\]]))")
KEYWORDS = {"var", "if", "then", "else", "fi", "while", "do", "od", "skip", "prob", "and", "or", "not", "true", "false"}


class Refuse(Exception):
    pass


def tokenize(text):
    toks, pos = [], 0
    text = re.sub(r"#[^\n]*|//[^\n]*", " ", text)
    while pos < len(text):
        m = TOK.match(text, pos)
        if not m:
            if text[pos:].strip() == "":
                break
            raise Refuse("cannot read %r" % text[pos:pos + 15])
        pos = m.end()
        if m.group(1):
            toks.append(("inf", m.group(1)))
        elif m.group(2):
            toks.append(("num", m.group(2)))
        elif m.group(3):
            toks.append(("kw" if m.group(3) in KEYWORDS else "id", m.group(3)))
        else:
            toks.append(("op", m.group(4)))
    return toks


class P:
    def __init__(self, toks):
        self.t, self.i, self.vars, self.notes = toks, 0, [], []

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else ("eof", "")

    def eat(self, v=None):
        t = self.peek()
        if v is not None and t[1] != v:
            raise Refuse("expected %r, found %r" % (v, t[1]))
        self.i += 1
        return t

    def program(self):
        self.eat("var")
        while True:
            self.vars.append(self.eat()[1])
            if self.peek()[1] == ",":
                self.eat(",")
                continue
            break
        self.eat(";")
        self.assume = None
        if self.peek()[1] == "[":
            # `[c]` right after the declaration: an assumption on the initial valuation
            self.eat("[")
            self.assume = self.cond()
            self.eat("]")
        body = self.seq(("eof",))
        return body

    def seq(self, stops):
        out = [self.stmt()]
        while self.peek()[1] == ";":
            self.eat(";")
            if self.peek()[1] in stops or self.peek()[0] == "eof":
                break
            out.append(self.stmt())
        return out

    def stmt(self):
        t = self.peek()
        if t[1] == "skip":
            self.eat()
            return ("skip",)
        if t[1] == "while":
            self.eat()
            g = self.cond()
            self.eat("do")
            b = self.seq(("od",))
            self.eat("od")
            return ("while", g, b)
        if t[1] == "if":
            self.eat()
            if self.peek()[1] == "prob":
                self.eat()
                self.eat("(")
                p = Fraction(self.eat()[1])
                self.eat(")")
                kind, g = "prob", p
            elif self.peek()[1] == "*":
                self.eat()
                kind, g = "nondet", None
            else:
                kind, g = "if", self.cond()
            self.eat("then")
            a = self.seq(("else", "fi"))
            b = [("skip",)]
            if self.peek()[1] == "else":
                self.eat()
                b = self.seq(("fi",))
            self.eat("fi")
            return (kind, g, a, b)
        if t[0] == "id":
            self.eat()
            self.eat(":=")
            return ("assign", t[1], self.expr())
        raise Refuse("unexpected %r" % (t[1],))

    def cond(self):
        if self.peek()[1] == "*":
            self.eat()
            return ("star",)
        a = self.cand()
        while self.peek()[1] == "or":
            self.eat()
            a = ("or", a, self.cand())
        return a

    def cand(self):
        a = self.catom()
        while self.peek()[1] == "and":
            self.eat()
            a = ("and", a, self.catom())
        return a

    def catom(self):
        t = self.peek()
        if t[1] == "not":
            self.eat()
            return ("not", self.catom())
        if t[1] in ("true", "false"):
            self.eat()
            return ("const", t[1] == "true")
        if t[1] == "(":
            save = self.i
            try:
                self.eat("(")
                c = self.cond()
                self.eat(")")
                if self.peek()[1] not in ("<", "<=", ">", ">=", "=", "==", "!=", "+", "-", "*"):
                    return c
            except Refuse:
                pass
            self.i = save
        l = self.expr()
        op = self.eat()[1]
        if op not in ("<", "<=", ">", ">=", "=", "==", "!="):
            raise Refuse("expected a comparison, found %r" % op)
        return ("cmp", {"==": "="}.get(op, op), l, self.expr())

    def expr(self):
        a = self.term()
        while self.peek()[1] in ("+", "-"):
            op = self.eat()[1]
            a = (op, a, self.term())
        return a

    def term(self):
        a = self.factor()
        while self.peek()[1] in ("*", "/"):
            op = self.eat()[1]
            b = self.factor()
            if op == "/":
                if b[0] != "num" or b[1] == 0:
                    raise Refuse("division by a non-constant")
                a = ("*", a, ("num", 1 / b[1]))
            else:
                a = ("*", a, b)
        return a

    def factor(self):
        t = self.peek()
        if t[1] == "-":
            self.eat()
            return ("neg", self.factor())
        if t[1] == "(":
            self.eat()
            e = self.expr()
            self.eat(")")
            return e
        if t[1] == "[":
            self.eat()
            parts = []
            while True:
                s = self.peek()
                if s[1] == "-":
                    self.eat()
                    parts.append("-" + self.eat()[1])
                else:
                    parts.append(self.eat()[1])
                if self.peek()[1] == ",":
                    self.eat()
                    continue
                break
            self.eat("]")
            if len(parts) == 3:
                # some distribution of mean m with support in [l, u]: the source's question is AST for every such
                # distribution, and the translation asks it for one of them, the uniform one on the widest interval
                # centred on m inside [l, u] (width 1 on either side when both ends are infinite), so a `sat` here is
                # implied by the source's answer, not conversely
                m = Fraction(parts[0])
                lo = None if "infty" in parts[1] else Fraction(parts[1])
                hi = None if "infty" in parts[2] else Fraction(parts[2])
                sides = ([m - lo] if lo is not None else []) + ([hi - m] if hi is not None else [])
                w = min(sides) if sides else Fraction(1)
                if w < 0:
                    raise Refuse("[m, l, u] with m outside [l, u]")
                self.notes.append("[%s, %s, %s] (a distribution known only by its mean and support) is asked as the "
                                  "uniform distribution on [%s, %s], one of them" % (parts[0], parts[1], parts[2], m - w, m + w))
                if w == 0:
                    return ("num", m)
                return ("unif", m - w, m + w)
            if len(parts) != 2 or any("infty" in q for q in parts):
                raise Refuse("an unbounded or malformed sampling %r" % parts)
            return ("unif", Fraction(parts[0]), Fraction(parts[1]))
        if t[0] == "num":
            self.eat()
            return ("num", Fraction(t[1]))
        if t[0] == "id":
            self.eat()
            return ("var", t[1])
        raise Refuse("unexpected %r in an expression" % (t[1],))


def real(q):
    q = Fraction(q)
    s = "%d.0" % abs(q.numerator) if q.denominator == 1 else "(%d.0 / %d.0)" % (abs(q.numerator), q.denominator)
    return s if q >= 0 else "(0.0 - %s)" % s


class Compiler:
    def __init__(self, names):
        self.names, self.funs, self.nr = names, [], 0

    def show(self, e, env, r=None):
        tag = e[0]
        if tag == "num":
            return real(e[1])
        if tag == "var":
            if e[1] not in env:
                raise Refuse("undeclared variable %s" % e[1])
            return env[e[1]]
        if tag == "neg":
            return "(0.0 - %s)" % self.show(e[1], env, r)
        if tag == "unif":
            return "(%s + %s * %s)" % (real(e[1]), real(e[2] - e[1]), r)
        return "(%s %s %s)" % (self.show(e[1], env, r), tag, self.show(e[2], env, r))

    def samplings(self, e):
        if e[0] == "unif":
            return 1
        return sum(self.samplings(x) for x in e[1:] if isinstance(x, tuple))

    def cond(self, c, env):
        tag = c[0]
        if tag == "const":
            return "true" if c[1] else "false"
        if tag == "not":
            return "not (%s)" % self.cond(c[1], env)
        if tag in ("and", "or"):
            return "(%s) %s (%s)" % (self.cond(c[1], env), tag, self.cond(c[2], env))
        return "%s %s %s" % (self.show(c[2], env), c[1], self.show(c[3], env))

    def call(self, f, env):
        return "%s %s" % (f, " ".join("(%s)" % env[n] for n in self.names))

    def wp(self, stmts, k):
        for st in reversed(stmts):
            k = self.wp1(st, k)
        return k

    def wp1(self, st, k):
        tag = st[0]
        if tag == "skip":
            return k
        if tag == "assign":
            x, e = st[1], st[2]
            if x not in self.names:
                raise Refuse("undeclared variable %s" % x)
            n = self.samplings(e)
            if n > 1:
                raise Refuse("two samplings in one assignment")
            if n == 0:
                return lambda env: k(dict(env, **{x: self.show(e, env)}))

            def samp(env):
                self.nr += 1
                r = "r%d" % self.nr
                return "(unif %s. %s)" % (r, k(dict(env, **{x: self.show(e, env, r)})))
            return samp
        if tag == "if":
            a, b = self.wp(st[2], k), self.wp(st[3], k)
            if st[1] == ("star",):
                return lambda env: "min (%s) (%s)" % (a(env), b(env))
            return lambda env: "(if %s then %s else %s)" % (self.cond(st[1], env), a(env), b(env))
        if tag == "prob":
            a, b = self.wp(st[2], k), self.wp(st[3], k)
            p = st[1]
            return lambda env: "(%s * %s + %s * %s)" % (real(p), a(env), real(1 - p), b(env))
        if tag == "nondet":
            a, b = self.wp(st[2], k), self.wp(st[3], k)
            return lambda env: "min (%s) (%s)" % (a(env), b(env))
        if tag == "while":
            f = "F%d" % len(self.funs)
            self.funs.append(None)
            ident = {n: "v_" + n for n in self.names}
            body = self.wp(st[2], lambda env: self.call(f, env))(ident)
            exit_ = k(ident)
            if st[1] == ("star",):
                text = "min (%s) (%s)" % (body, exit_)
            else:
                text = "if %s then %s else %s" % (self.cond(st[1], ident), body, exit_)
            self.funs[int(f[1:])] = "%s %s : real =mu\n  %s;" % (
                f, " ".join("(v_%s : real)" % n for n in self.names), text)
            return lambda env: self.call(f, env)
        raise Refuse("statement %s" % tag)


PGCL_HEADER = """# Generated by script/gen_lexrsm_qhes.py from %s, %s, as a pGCL program (-p pgcl).
# Question: almost-sure termination from every initial valuation, under every scheduler: ?Ex [1] >= 1, a lower bound
# on the termination probability, where a nondeterministic choice is the minimum.  The .qhes asks the same question
# with termination as the accepting sink `Y =nu Y` (worth 1) in place of the post-expectation 1."""


def pgcl_num(q):
    """a real literal: pGCL divides two integer literals as integers inside a program, so `1 / 2` would be 0"""
    q = Fraction(q)
    s = "%d.0" % abs(q.numerator) if q.denominator == 1 else "(%d.0 / %d.0)" % (abs(q.numerator), q.denominator)
    return s if q >= 0 else "(0.0 - %s)" % s


class PgclEmitter:
    """The program as pGCL text: variables `v_<name>` (real), a sample `[a, b]` inside an expression drawn first into
    a fresh variable with `unif_c(a, b)`, `if prob(p)` the choice `{ A }[p]{ B }`, `if *` the nondeterministic choice
    `{ A }[]{ B }` (the minimum under a lower bound), `while *` a loop whose every iteration chooses
    nondeterministically between its body and leaving, and `!=` written `not (a = b)`."""

    def __init__(self):
        self.temps = []

    def expr(self, e, samples):
        tag = e[0]
        if tag == "num":
            return pgcl_num(e[1])
        if tag == "var":
            return "v_" + e[1]
        if tag == "neg":
            return "(0.0 - %s)" % self.expr(e[1], samples)
        if tag == "unif":
            t = "s%d" % (len(self.temps) + 1)
            self.temps.append(t)
            samples.append("%s := unif_c(%s, %s);" % (t, pgcl_num(e[1]), pgcl_num(e[2])))
            return t
        return "(%s %s %s)" % (self.expr(e[1], samples), e[0], self.expr(e[2], samples))

    def cond(self, c):
        tag = c[0]
        if tag == "const":
            return "true" if c[1] else "false"
        if tag == "not":
            return "not (%s)" % self.cond(c[1])
        if tag in ("and", "or"):
            return "(%s) %s (%s)" % (self.cond(c[1]), "&" if tag == "and" else "||", self.cond(c[2]))
        samples = []
        a, b = self.expr(c[2], samples), self.expr(c[3], samples)
        if samples:
            raise Refuse("a sample inside a condition")
        if c[1] == "!=":
            return "not (%s = %s)" % (a, b)
        return "%s %s %s" % (a, c[1], b)

    def block(self, stmts, ind):
        return "\n".join(l for st in stmts for l in self.stmt(st, ind))

    def stmt(self, st, ind):
        pad = "\t" * ind
        tag = st[0]
        if tag == "skip":
            return [pad + "skip;"]
        if tag == "assign":
            samples = []
            e = self.expr(st[2], samples)
            if len(samples) > 1:
                raise Refuse("two samplings in one assignment")
            return [pad + x for x in samples] + ["%sv_%s := %s;" % (pad, st[1], e)]
        if tag in ("if", "prob", "nondet"):
            a, b = self.block(st[2], ind + 1), self.block(st[3], ind + 1)
            if tag == "prob":
                head, mid = "{", "}[%s]{" % pgcl_num(st[1])
            elif tag == "nondet" or st[1] == ("star",):
                head, mid = "{", "}[]{"
            else:
                head, mid = "if (%s) {" % self.cond(st[1]), "} else {"
            return ["%s%s" % (pad, head), a, "%s%s" % (pad, mid), b, "%s}" % pad]
        if tag == "while":
            body = self.block(st[2], ind + 1)
            if st[1] == ("star",):
                t = "c%d" % (len(self.temps) + 1)
                self.temps.append(t)
                return ["%s%s := 1;" % (pad, t), "%swhile (%s = 1) {" % (pad, t), "%s\t{" % pad, body,
                        "%s\t}[]{" % pad, "%s\t\t%s := 0;" % (pad, t), "%s\t}" % pad, "%s}" % pad]
            return ["%swhile (%s) {" % (pad, self.cond(st[1])), body, "%s}" % pad]
        raise Refuse("statement %s" % tag)


def to_pgcl(p, body, names, consts, notes, rel, source):
    """The .pgcl twin of the .qhes question (see PGCL_HEADER)."""
    em = PgclEmitter()
    text = em.block(body, 1 if p.assume is not None else 0)
    if p.assume is not None:
        text = "if (%s) {\n%s\n} else {\n\tskip;\n}" % (em.cond(p.assume), text)
    out = PGCL_HEADER % (SOURCES[source], rel) + "\n"
    if consts:
        out += "# %s: read but never declared nor assigned, so an input asked at every value.\n" % ", ".join(consts)
    for n in notes:
        out += "# Approximation: %s; AST for that one is implied by the source's question.\n" % n
    out += "".join("real v_%s;\n" % n for n in names) + "".join("real %s;\n" % t for t in em.temps)
    return out + "\n" + text + "\n\n?Ex [1] >= 1\n"


SOURCES = {
    "lazylexrsm": "the LazyLexRSM examples (Takisaka et al., CAV 2024)",
    "acn": "the examples of Agrawal, Chatterjee and Novotny's artifact (POPL 2018, github.com/Sheshansh/prob_termination)",
}


def convert(path, rel, source="lazylexrsm"):
    p = P(tokenize(open(path, encoding="utf-8").read()))
    body = p.program()
    if p.peek()[0] != "eof":
        raise Refuse("text after the program: %r" % (p.peek()[1],))
    names = list(p.vars)
    # A variable the program reads but neither declares nor assigns (realshellsort's array_size) is a constant of the
    # state: AST from every valuation includes every value of it, so it becomes one more argument, never updated.
    read, written = set(), set()

    def scan(x):
        if isinstance(x, tuple):
            if x and x[0] == "var":
                read.add(x[1])
            elif x and x[0] == "assign":
                written.add(x[1])
            for y in x[1:]:
                scan(y)
        elif isinstance(x, list):
            for y in x:
                scan(y)
    scan(body)
    if p.assume is not None:
        scan(p.assume)
    consts = sorted(v for v in read - set(names) if v not in written)
    names += consts
    c = Compiler(names)
    ident = {n: "v_" + n for n in names}
    main = c.wp(body, lambda env: "Y")(ident)
    if p.assume is not None:
        # outside the assumption nothing is asked: those states go to the accepting sink
        main = "(if %s then %s else Y)" % (c.cond(p.assume, ident), main)
    params = " ".join("(v_%s : real)" % n for n in names)
    out = "/* Generated by script/gen_lexrsm_qhes.py from %s, %s.\n" % (SOURCES[source], rel)
    out += "   Question: almost-sure termination from every valuation, under every scheduler (nondeterminism is min):\n"
    out += "   from every state, every run reaches the accepting sink Y with probability 1."
    if consts:
        out += "\n   %s: read but never declared nor assigned, so a constant of the state, asked at every value." % ", ".join(consts)
    for n in p.notes:
        out += "\n   Approximation: %s; AST for that one is implied by the source's question." % n
    out += " */\n"
    args = " ".join("v_%s" % n for n in names)
    out += "forall %s. P %s >= 1.0 where\n" % (params, args)
    out += "P %s : real =mu %s;\n" % (params, main)
    out += "\n".join(c.funs) + "\n"
    out += "Y : real =nu Y;\n"
    return out, to_pgcl(p, body, names, consts, p.notes, rel, source)


def main():
    args = sys.argv[1:]
    source, pgcl_dir = "lazylexrsm", None
    while args[:1] in (["--source"], ["--pgcl"]) and len(args) >= 2:
        if args[0] == "--source":
            if args[1] not in SOURCES:
                sys.exit(__doc__)
            source = args[1]
        else:
            pgcl_dir = args[1]
        args = args[2:]
    if len(args) != 2:
        sys.exit(__doc__)
    src, dst = args
    n, refused = 0, []
    for sub in sorted(os.listdir(src)):
        d = os.path.join(src, sub)
        if not os.path.isdir(d):
            continue
        for f in sorted(os.listdir(d)):
            if not f.endswith(".prob"):
                continue
            rel = "%s/%s" % (sub, f)
            try:
                text, pgcl = convert(os.path.join(d, f), rel, source)
            except (Refuse, ValueError, ZeroDivisionError) as e:
                refused.append((rel, str(e)))
                continue
            os.makedirs(os.path.join(dst, sub), exist_ok=True)
            with open(os.path.join(dst, sub, f[:-5] + ".qhes"), "w", encoding="utf-8") as fh:
                fh.write(text)
            if pgcl_dir is not None:
                os.makedirs(os.path.join(pgcl_dir, sub), exist_ok=True)
                with open(os.path.join(pgcl_dir, sub, f[:-5] + ".pgcl"), "w", encoding="utf-8") as fh:
                    fh.write(pgcl)
            n += 1
    os.makedirs(dst, exist_ok=True)
    with open(os.path.join(dst, "refused.tsv"), "w", encoding="utf-8") as fh:
        for r, why in refused:
            fh.write("%s\t%s\n" % (r, why))
    print("translated %d, refused %d" % (n, len(refused)))


if __name__ == "__main__":
    main()
