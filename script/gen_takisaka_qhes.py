#!/usr/bin/env python3
"""Translate the `.pp` models of Takisaka, Oyabu, Urabe and Hasuo's reachability experiments into QFL bound questions.

    python3 -I script/gen_takisaka_qhes.py [--requires] [--pgcl PGCL_DIR] SRC_DIR OUT_DIR

--pgcl writes each question also as a pGCL program (`-p pgcl`) into PGCL_DIR (see PgclEmitter), for the route that
prints the .qhes from the .pgcl.

SRC_DIR is the fetched `models/PP` tree (script/fetch_benchmarks.sh takisaka-toplas21 places it at
benchmarks/QFL/bounds/takisaka-toplas21-src); OUT_DIR receives one `.qhes` per question (`-p qfl`) and `expected.tsv`.
Nothing is solved.

--requires keeps the user-supplied invariants (see THE LANGUAGE) as domains: each loop's function declares the
annotation at its head (`{ B }` or `assume B` right before the `while`, else the default `$ B`) as its `requires`, and
`P` declares the ranges of the lifted `ndet` values.  The tool assumes these annotations; CoAR's bound checker uses a
`requires` only after proving the domains closed under every call (and the query's call inside its domain) over the
reals, and drops them otherwise, so the questions stay about the programs either way.  Without the option the output
is what it was before the option existed.

SOURCE.  T. Takisaka, Y. Oyabu, N. Urabe and I. Hasuo, "Ranking and Repulsing Supermartingales for Reachability in
Randomized Programs", ACM TOPLAS 43(2), 2021, Article 5 (doi:10.1145/3450967), Section 8 and Appendix E; the
programs are those of the authors' implementation, github.com/takisaka/Impl_newSupermartingale (GPL-2.0).  The
conference version is ATVA 2018 (doi:10.1007/978-3-030-01090-4_28).

THE QUESTION.  The paper bounds the probability of reaching a terminal region C, as a supremum over schedulers
(an upper bound, U-NNRepSupM) or an infimum (a lower bound, L-gamma-SclSubM).  A scheduler resolves both the
nondeterministic branch `if * then` and the nondeterministic assignment `x := ndet(Real[a, b])`.  So an upper-bound
question is `max` at every `*` and a universal quantifier over every `ndet` value, `forall v. a <= v <= b =>
P v <= beta`; a lower-bound question is `min` and `forall v. ... => P v >= beta`.  Only an `ndet` before the first
statement that is not an assignment is taken (every model has them there); one elsewhere is refused, since a
supremum over a value chosen inside a loop is not a term of QFL.

THE LANGUAGE, as the tool's own parser (code/gammaSclSubM/lib/parser.mly and eval.ml) reads it.
- `x := e`, `x := ndet D` (D is `Real[a, b]`, `Real`, or a disjunction of them), `x := Unif(a, b)` (continuous
  uniform: `unif r.` at a + (b - a) * r), `x := Geom(p)` (the tool reads it as the unshifted geometric distribution on
  {0, 1, 2, ...}, P(n) = p (1 - p)^n, and says so in a warning; the paper's Appendix D has the shifted one, which
  gives the one model that uses it the same reachability probability), `skip`, `;`, `if B then S else S fi` with B
  a guard, `*` or `prob(p)`, `while G do S od`, `( S )`.
- `{ B }` and `assume B` state the invariant of the next location, and `$ B` the default invariant.  They are the
  tool's input, not the program's: the tool proves its bound only over the invariant the user supplies and does not
  check it (Section 8, "the user has to provide a correct invariant").  They are dropped, so the question is about
  the program; where an annotation is not an invariant, the paper's bound is about a different set of runs.  Under
  --requires the loop heads' annotations become domains instead (above).
- `[ B ]` and `refute B` give the terminal region: they label the location of the NEXT statement (eval.ml's
  `StAssert` takes the location its successor starts at), and C is that location with B.  So `[B] while G do ... od`
  checks B at the loop head on every iteration, and a final `refute B` checks it at program exit.  A label is
  translated as `if B then 1.0 else <the labelled statement>`; reaching C counts once (C is absorbing for the
  question).  A label at the end of a nested block would label whatever location follows the block, from every
  path into it; no model has one, and it is refused.
- Every variable starts at 0 (eval.ml's initial configuration), as does a variable never assigned before use.
- Program exit outside C is 0: the run never reaches C.

TRANSLATION.  One `mu` function per loop over the whole state (`if G then wp(body) else <continuation>`), one per
geometric sampling, assignments substituting, `prob` a weighted sum; the reachability probability is the least
fixed point.  `P` is the program from its start, a function of the lifted `ndet` values.

THE THRESHOLDS are the paper's: Table 2 (Experiment 1, the Alias et al. SAS 2010 programs made probabilistic: the
failure flag `safe` goes to -1 with probability 0.0001 per iteration of one loop), Table 3 (Experiment 2, programs
from the literature), Table 4 (Experiment 3, with the true probabilities).  The table QUESTIONS below cites each.
"""
import os
import re
import sys
from fractions import Fraction

TOK = re.compile(r"\s*(?:(\d+\.\d*|\.\d+|\d+)|([A-Za-z_][A-Za-z_0-9]*)|(:=|<=|>=|[-+*^<>=;,()\[\]${}]))")
KEYWORDS = {"skip", "if", "then", "else", "fi", "while", "do", "od", "assume", "refute", "ndet", "Int", "Real",
            "or", "and", "not", "prob", "true", "false"}


class Refuse(Exception):
    pass


def tokenize(text, annotations=False):
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    # an unterminated comment runs to the end of the file, as in the tool's lexer
    text = re.sub(r"/\*.*", " ", text, flags=re.S)
    # `{ B }`: an invariant annotation, the tool's input and not the program's (see the header); kept as the tokens
    # `{` B `}` only under --requires
    if not annotations:
        text = re.sub(r"\{[^{}]*\}", " ", text)
    toks, pos = [], 0
    while pos < len(text):
        m = TOK.match(text, pos)
        if not m:
            if text[pos:].strip() == "":
                break
            raise Refuse("cannot read %r" % text[pos:pos + 15])
        pos = m.end()
        if m.group(1):
            toks.append(("num", m.group(1)))
        elif m.group(2):
            toks.append(("kw" if m.group(2) in KEYWORDS else "id", m.group(2)))
        else:
            toks.append(("op", m.group(3)))
    return toks


class Parser:
    """Statements become a list of items: ("label", B) for `[B]`/`refute B`, ("annot", B) for `{B}`/`assume B`,
    ("skip",), ("assign", x, e), ("ndet", x, dom), ("sample", x, dist, args), ("if", kind, g, then, else),
    ("while", g, body).  [default] is the `$ B` invariant, or None."""

    def __init__(self, toks):
        self.t, self.i = toks, 0
        self.default = None

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else ("eof", "")

    def eat(self, v=None):
        t = self.peek()
        if v is not None and t[1] != v:
            raise Refuse("expected %r, found %r" % (v, t[1]))
        self.i += 1
        return t

    def program(self):
        if self.peek()[1] == "$":
            self.eat()
            self.default = self.cond()
        body = self.seq()
        if self.peek()[0] != "eof":
            raise Refuse("text after the program: %r" % (self.peek()[1],))
        return body

    def seq(self):
        out = []
        while True:
            # labels and annotations need no `;` before the statement they label
            while self.peek()[1] in ("[", "refute", "assume", "{"):
                t = self.eat()[1]
                if t == "[":
                    out.append(("label", self.cond()))
                    self.eat("]")
                elif t == "refute":
                    out.append(("label", self.cond()))
                elif t == "{":
                    out.append(("annot", self.cond()))
                    self.eat("}")
                else:
                    out.append(("annot", self.cond()))
            if self.peek()[1] in (";", "else", "fi", "od", ")") or self.peek()[0] == "eof":
                pass
            else:
                out.append(self.stmt())
            if self.peek()[1] == ";":
                self.eat()
                continue
            if self.peek()[1] in ("[", "refute", "assume", "{"):
                continue
            return out

    def stmt(self):
        t = self.peek()
        if t[1] == "skip":
            self.eat()
            return ("skip",)
        if t[1] == "(":
            self.eat()
            s = self.seq()
            self.eat(")")
            return ("block", s)
        if t[1] == "while":
            self.eat()
            g = self.cond()
            self.eat("do")
            b = self.seq()
            self.eat("od")
            return ("while", g, b)
        if t[1] == "if":
            self.eat()
            if self.peek()[1] == "*":
                self.eat()
                kind, g = "nondet", None
            elif self.peek()[1] == "prob":
                self.eat()
                self.eat("(")
                kind, g = "prob", self.const()
                self.eat(")")
            else:
                kind, g = "if", self.cond()
            self.eat("then")
            a = self.seq()
            self.eat("else")
            b = self.seq()
            self.eat("fi")
            return ("if", kind, g, a, b)
        if t[0] == "id":
            x = self.eat()[1]
            self.eat(":=")
            if self.peek()[1] == "ndet":
                self.eat()
                return ("ndet", x, self.dom())
            if self.peek()[0] == "id" and self.peek(1)[1] == "(":
                name = self.eat()[1]
                self.eat("(")
                args = [self.const()]
                while self.peek()[1] == ",":
                    self.eat()
                    args.append(self.const())
                self.eat(")")
                return ("sample", x, name, args)
            return ("assign", x, self.expr())
        raise Refuse("unexpected %r" % (t[1],))

    def dom(self):
        if self.peek()[1] == "(":
            self.eat()
            d = self.dom()
            self.eat(")")
        else:
            kind = self.eat()[1]
            if kind == "Int":
                raise Refuse("an integer domain Int: not a real interval")
            if kind != "Real":
                raise Refuse("unknown domain %r" % kind)
            if self.peek()[1] == "[":
                self.eat()
                a = self.const()
                self.eat(",")
                b = self.const()
                self.eat("]")
                d = ("range", a, b)
            else:
                d = ("any",)
        if self.peek()[1] == "or":
            self.eat()
            return ("or", d, self.dom())
        return d

    def const(self):
        neg = False
        if self.peek()[1] == "-":
            self.eat()
            neg = True
        t = self.eat()
        if t[0] != "num":
            raise Refuse("expected a constant, found %r" % (t[1],))
        q = Fraction(t[1])
        return -q if neg else q

    def cond(self):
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
                if self.peek()[1] not in ("<", "<=", ">", ">=", "=", "+", "-", "*", "^"):
                    return c
            except Refuse:
                pass
            self.i = save
        lhs = self.expr()
        op = self.eat()[1]
        if op not in ("<", "<=", ">", ">=", "="):
            raise Refuse("expected a comparison, found %r" % op)
        return ("cmp", op, lhs, self.expr())

    def expr(self):
        a = self.term()
        while self.peek()[1] in ("+", "-"):
            op = self.eat()[1]
            a = (op, a, self.term())
        return a

    def term(self):
        a = self.power()
        while self.peek()[1] == "*":
            self.eat()
            a = ("*", a, self.power())
        return a

    def power(self):
        a = self.factor()
        if self.peek()[1] == "^":
            self.eat()
            n = self.eat()
            if n[0] != "num" or not n[1].isdigit():
                raise Refuse("an exponent that is not a natural number")
            k = int(n[1])
            if k == 0:
                return ("num", Fraction(1))
            r = a
            for _ in range(k - 1):
                r = ("*", r, a)
            return r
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


def variables(items, acc):
    for it in items:
        tag = it[0]
        if tag in ("assign", "ndet", "sample"):
            acc.add(it[1])
        if tag == "assign":
            expr_vars(it[2], acc)
        if tag in ("label",):
            expr_vars(it[1], acc)
        if tag == "if":
            if it[1] == "if":
                expr_vars(it[2], acc)
            variables(it[3], acc)
            variables(it[4], acc)
        if tag == "while":
            expr_vars(it[1], acc)
            variables(it[2], acc)
        if tag == "block":
            variables(it[1], acc)
    return acc


def expr_vars(e, acc):
    if not isinstance(e, tuple):
        return
    if e[0] == "var":
        acc.add(e[1])
        return
    for x in e[1:]:
        expr_vars(x, acc)


class Compiler:
    def __init__(self, names, mode, requires=False, default=None):
        self.names, self.mode, self.funs, self.nr = names, mode, [], 0
        # under --requires: each loop's head annotation (else [default]) as its function's `requires`
        self.requires, self.default = requires, default
        self.inputs, self.pre = [], []
        self.prefix = True

    def show(self, e, env):
        tag = e[0]
        if tag == "num":
            return real(e[1])
        if tag == "var":
            return env[e[1]]
        if tag == "neg":
            return "(0.0 - %s)" % self.show(e[1], env)
        return "(%s %s %s)" % (self.show(e[1], env), tag, self.show(e[2], env))

    def cond(self, c, env):
        tag = c[0]
        if tag == "const":
            return "true" if c[1] else "false"
        if tag == "not":
            return "not (%s)" % self.cond(c[1], env)
        if tag in ("and", "or"):
            return "(%s) %s (%s)" % (self.cond(c[1], env), tag, self.cond(c[2], env))
        return "%s %s %s" % (self.show(c[2], env), c[1], self.show(c[3], env))

    def dom(self, d, v):
        if d[0] == "any":
            return "true"
        if d[0] == "range":
            return "%s <= %s and %s <= %s" % (real(d[1]), v, v, real(d[2]))
        return "(%s) or (%s)" % (self.dom(d[1], v), self.dom(d[2], v))

    def domain(self, annots, env):
        """` requires B` for a loop whose head has the annotations [annots] (else the default), under --requires"""
        conds = annots or ([self.default] if self.default is not None else [])
        if not self.requires or not conds:
            return ""
        used = set()
        for c in conds:
            expr_vars(c, used)
        if not used <= set(self.names):
            raise Refuse("an annotation mentions %s, not a program variable" % sorted(used - set(self.names)))
        return " requires " + " and ".join("(%s)" % self.cond(c, env) for c in conds)

    def call(self, f, env, extra=()):
        return " ".join([f] + ["(%s)" % env[n] for n in self.names] + ["(%s)" % a for a in extra])

    def choose(self, a, b):
        return "%s (%s) (%s)" % ("max" if self.mode == "ub" else "min", a, b)

    def seq(self, items, k, top=False):
        """wp of a statement list; [k] maps an environment to the continuation's term."""
        # attach each label to the statement after it, and a loop's annotations to the loop (its head's invariant)
        stmts, pending, annots = [], [], []
        for it in items:
            if it[0] == "label":
                pending.append(it[1])
            elif it[0] == "annot":
                annots.append(it[1])
            else:
                if it[0] == "while":
                    it = it + (annots,)
                stmts.append((pending, it))
                pending, annots = [], []
        if pending and not top:
            raise Refuse("a label at the end of a nested block")
        # the prefix of assignments, where an ndet is lifted to the query
        if top:
            for j, (lab, st) in enumerate(stmts):
                if st[0] not in ("assign", "ndet", "skip"):
                    break
                if st[0] == "ndet":
                    stmts[j] = (lab, st + ("lift",))
        for labels, st in reversed(stmts + ([(pending, None)] if pending else [])):
            k = self.stmt(st, k, labels)
        return k

    def labelled(self, labels, inner):
        if not labels:
            return inner
        c = labels[0] if len(labels) == 1 else ("or", labels[0], labels[1])
        for extra in labels[2:]:
            c = ("or", c, extra)
        return lambda env: "(if %s then 1.0 else %s)" % (self.cond(c, env), inner(env))

    def stmt(self, st, k, labels):
        if st is None:  # labels on the program's exit
            return self.labelled(labels, k)
        tag = st[0]
        if tag == "skip":
            return self.labelled(labels, k)
        if tag == "block":
            return self.labelled(labels, self.seq(st[1], k))
        if tag == "assign":
            x, e = st[1], st[2]
            return self.labelled(labels, lambda env: k(dict(env, **{x: self.show(e, env)})))
        if tag == "ndet":
            if len(st) < 4:
                raise Refuse("an ndet assignment after the program's first loop or branch")
            x, d = st[1], st[2]
            v = "i_%s_%d" % (x, len(self.inputs))
            self.inputs.append(v)
            self.pre.append(self.dom(d, v))
            return self.labelled(labels, lambda env: k(dict(env, **{x: v})))
        if tag == "sample":
            x, name, args = st[1], st[2], st[3]
            if name == "Unif" and len(args) == 2:
                a, b = args

                def samp(env):
                    self.nr += 1
                    r = "r%d" % self.nr
                    return "(unif %s. %s)" % (r, k(dict(env, **{x: "(%s + %s * %s)" % (real(a), real(b - a), r)})))
                return self.labelled(labels, samp)
            if name in ("Geom", "Unshifted_geom") and len(args) == 1:
                p = args[0]
                f = "G%d" % len(self.funs)
                self.funs.append(None)
                ident = {n: "v_" + n for n in self.names}
                body = "%s * %s + %s * %s" % (real(p), k(dict(ident, **{x: "v_n"})), real(1 - p),
                                              self.call(f, ident, ["v_n + 1.0"]))
                self.funs[int(f[1:])] = "%s %s (v_n : real) : real =mu\n  %s;" % (
                    f, " ".join("(v_%s : real)" % n for n in self.names), body)
                return self.labelled(labels, lambda env: self.call(f, env, ["0.0"]))
            raise Refuse("the distribution %s%r" % (name, tuple(str(a) for a in args)))
        if tag == "if":
            kind, g = st[1], st[2]
            a, b = self.seq(st[3], k), self.seq(st[4], k)
            if kind == "nondet":
                inner = lambda env: self.choose(a(env), b(env))
            elif kind == "prob":
                inner = lambda env: "(%s * %s + %s * %s)" % (real(g), a(env), real(1 - g), b(env))
            else:
                inner = lambda env: "(if %s then %s else %s)" % (self.cond(g, env), a(env), b(env))
            return self.labelled(labels, inner)
        if tag == "while":
            f = "F%d" % len(self.funs)
            self.funs.append(None)
            ident = {n: "v_" + n for n in self.names}
            body = self.seq(st[2], lambda env: self.call(f, env))(ident)
            text = "if %s then %s else %s" % (self.cond(st[1], ident), body, k(ident))
            # a label on a loop labels its head, visited on entry and after every iteration
            text = self.labelled(labels, lambda env: text)(ident)
            self.funs[int(f[1:])] = "%s %s : real%s =mu\n  %s;" % (
                f, " ".join("(v_%s : real)" % n for n in self.names), self.domain(st[3], ident), text)
            return lambda env: self.call(f, env)
        raise Refuse("statement %s" % tag)


def translate(text, mode, requires=False):
    parser = Parser(tokenize(text, annotations=requires))
    items = parser.program()
    names = sorted(variables(items, set()))
    c = Compiler(names, mode, requires, parser.default)
    zero = {n: "0.0" for n in names}
    main = c.seq(items, lambda env: "0.0", top=True)(zero)
    return c, main


# The questions.  (model, source file under SRC_DIR, variant, mode, threshold, verdict, source of the threshold).
# Experiment 1 (Table 2): the deltaNNRepSupM copy asks the failure probability (`refute (safe <= 0)` at exit), whose
# supremum U-NNRepSupM bounds by 1 - b, where b is the table's termination bound (the README's "we report
# [1 - Bound]"); the gammaSclSubM copy asks success (`refute (0 <= safe)`), whose infimum L-gamma-SclSubM bounds
# from below, gamma = 1 - 10^-6 being the tighter of its two columns.
def pgcl_num(q):
    """a real literal: pGCL divides two integer literals as integers inside a program, so `1 / 2` would be 0"""
    q = Fraction(q)
    s = "%d.0" % abs(q.numerator) if q.denominator == 1 else "(%d.0 / %d.0)" % (abs(q.numerator), q.denominator)
    return s if q >= 0 else "(0.0 - %s)" % s


class PgclEmitter:
    """A model as pGCL whose expected value of the flag `reach_hit` is the reachability probability of the .qhes.
    Every variable `v_<name>` (real) starts at 0; a lifted `ndet` is an input `i_<x>_<k>`, asked at every value of its
    domain (outside it the program makes the query hold: it diverges, value 0, under an upper bound, and reaches the
    region, value 1, under a lower one).  A label B on a statement S is `if (B) { reach_hit := 1 } else { S; rest }`,
    the .qhes's `if B then 1.0 else wp(S; rest)`; on a loop it is checked at the head on every iteration, so the loop
    runs while `reach_hit = 0 & not B & G` and is followed by `if (B) { reach_hit := 1 } else { rest }`.  Reaching the
    region is absorbing: every loop also requires `reach_hit = 0`, and the rest of a block after a statement that
    can set the flag runs only while it is 0.  `if *` is `{A}[]{B}` (pGCL's maximum under an upper bound, minimum under
    a lower one, as the .qhes's max and min), `prob(p)` `{A}[p]{B}`, `Unif(a, b)` `unif_c(a, b)`, `Geom(p)` pGCL's
    geometric on {0, 1, ...} (the tool's reading)."""

    def __init__(self, mode):
        self.mode, self.inputs, self.pre = mode, [], []

    def expr(self, e):
        tag = e[0]
        if tag == "num":
            return pgcl_num(e[1])
        if tag == "var":
            return "v_" + e[1]
        if tag == "neg":
            return "(0.0 - %s)" % self.expr(e[1])
        return "(%s %s %s)" % (self.expr(e[1]), tag, self.expr(e[2]))

    def cond(self, c):
        tag = c[0]
        if tag == "const":
            return "true" if c[1] else "false"
        if tag == "not":
            return "not (%s)" % self.cond(c[1])
        if tag in ("and", "or"):
            return "(%s) %s (%s)" % (self.cond(c[1]), "&" if tag == "and" else "||", self.cond(c[2]))
        return "%s %s %s" % (self.expr(c[2]), c[1], self.expr(c[3]))

    def dom(self, d, v):
        if d[0] == "any":
            return "true"
        if d[0] == "range":
            return "(%s <= %s) & (%s <= %s)" % (pgcl_num(d[1]), v, v, pgcl_num(d[2]))
        return "(%s) || (%s)" % (self.dom(d[1], v), self.dom(d[2], v))

    @staticmethod
    def labels_cond(labels):
        c = labels[0]
        for extra in labels[1:]:
            c = ("or", c, extra)
        return c

    @staticmethod
    def may_hit(st):
        return isinstance(st, tuple) and (st[0] == "label" or any(
            PgclEmitter.may_hit(x) for x in st[1:] if isinstance(x, (tuple, list)))) or (
            isinstance(st, list) and any(PgclEmitter.may_hit(x) for x in st))

    def seq(self, items, ind, top=False):
        """the statements of `items` as lines; labels attach to the next statement, annotations are dropped"""
        stmts, pending = [], []
        for it in items:
            if it[0] == "label":
                pending.append(it[1])
            elif it[0] != "annot":
                stmts.append((pending, it))
                pending = []
        if pending and not top:
            raise Refuse("a label at the end of a nested block")
        if top:
            for j, (lab, st) in enumerate(stmts):
                if st[0] not in ("assign", "ndet", "skip"):
                    break
                if st[0] == "ndet":
                    stmts[j] = (lab, st + ("lift",))
        return self.chain(stmts, pending, ind)

    def chain(self, stmts, exit_labels, ind):
        pad = "\t" * ind
        if not stmts:
            if exit_labels:
                return ["%sif (%s) {" % (pad, self.cond(self.labels_cond(exit_labels))), pad + "\treach_hit := 1;",
                        pad + "} else {", pad + "\tskip;", pad + "}"]
            return [pad + "skip;"]
        (labels, st), rest = stmts[0], stmts[1:]
        if st[0] == "while":
            g = st[1]
            guard = "(reach_hit = 0) & (%s)" % self.cond(g)
            if labels:
                guard = "(reach_hit = 0) & not (%s) & (%s)" % (self.cond(self.labels_cond(labels)), self.cond(g))
            out = ["%swhile (%s) {" % (pad, guard)] + self.seq(st[2], ind + 1) + [pad + "}"]
            tail = self.chain(rest, exit_labels, ind + 1)
            if labels:
                return out + ["%sif (reach_hit = 0) {" % pad,
                              "%s\tif (%s) {" % (pad, self.cond(self.labels_cond(labels))), pad + "\t\treach_hit := 1;",
                              pad + "\t} else {"] + self.chain(rest, exit_labels, ind + 2) + [
                                  pad + "\t}", pad + "} else {", pad + "\tskip;", pad + "}"]
            return out + ["%sif (reach_hit = 0) {" % pad] + tail + [pad + "} else {", pad + "\tskip;", pad + "}"]
        body = self.stmt(st, ind if not labels else ind + 1)
        if self.may_hit(st):
            more = ["%sif (reach_hit = 0) {" % ("\t" * (ind + (1 if labels else 0)))] + self.chain(
                rest, exit_labels, ind + (2 if labels else 1)) + [
                "%s} else {" % ("\t" * (ind + (1 if labels else 0))), "%s\tskip;" % ("\t" * (ind + (1 if labels else 0))),
                "%s}" % ("\t" * (ind + (1 if labels else 0)))]
        else:
            more = self.chain(rest, exit_labels, ind + (1 if labels else 0))
        if labels:
            return ["%sif (%s) {" % (pad, self.cond(self.labels_cond(labels))), pad + "\treach_hit := 1;",
                    pad + "} else {"] + body + more + [pad + "}"]
        return body + more

    def stmt(self, st, ind):
        pad = "\t" * ind
        tag = st[0]
        if tag == "skip":
            return [pad + "skip;"]
        if tag == "block":
            return self.seq(st[1], ind)
        if tag == "assign":
            return ["%sv_%s := %s;" % (pad, st[1], self.expr(st[2]))]
        if tag == "ndet":
            if len(st) < 4:
                raise Refuse("an ndet assignment after the program's first loop or branch")
            v = "i_%s_%d" % (st[1], len(self.inputs))
            self.inputs.append(v)
            self.pre.append(self.dom(st[2], v))
            return ["%sv_%s := %s;" % (pad, st[1], v)]
        if tag == "sample":
            x, name, args = st[1], st[2], st[3]
            if name == "Unif" and len(args) == 2:
                return ["%sv_%s := unif_c(%s, %s);" % (pad, x, pgcl_num(args[0]), pgcl_num(args[1]))]
            if name in ("Geom", "Unshifted_geom") and len(args) == 1:
                return ["%sv_%s := geometric(%s);" % (pad, x, pgcl_num(args[0]))]
            raise Refuse("the distribution %s%r" % (name, tuple(str(a) for a in args)))
        if tag == "if":
            kind, g = st[1], st[2]
            a, b = self.seq(st[3], ind + 1), self.seq(st[4], ind + 1)
            if kind == "nondet":
                head, mid = "{", "}[]{"
            elif kind == "prob":
                head, mid = "{", "}[%s]{" % pgcl_num(g)
            else:
                head, mid = "if (%s) {" % self.cond(g), "} else {"
            return [pad + head] + a + [pad + mid] + b + [pad + "}"]
        raise Refuse("statement %s" % tag)


def pgcl_of(text, mode, thr, header):
    parser = Parser(tokenize(text))
    items = parser.program()
    names = sorted(variables(items, set()))
    em = PgclEmitter(mode)
    body = em.seq(items, 1, top=True)
    out = header + "".join("real v_%s;\n" % n for n in names) + "real reach_hit;\n" + "".join(
        "real %s;\n" % v for v in em.inputs) + "\n"
    out += "reach_hit := 0;\n" + "".join("v_%s := 0;\n" % n for n in names)
    pre = " & ".join("(%s)" % p for p in em.pre)
    outside = "\twhile (true) {\n\t\tskip;\n\t}" if mode == "ub" else "\treach_hit := 1;"
    if pre:
        out += "if (%s) {\n%s\n} else {\n%s\n}\n" % (pre, "\n".join(body), outside)
    else:
        out += "\n".join(l[1:] if l.startswith("\t") else l for l in body) + "\n"
    return out + "\n?Ex [reach_hit] %s %s\n" % ("<=" if mode == "ub" else ">=", thr)


def decimal(q):
    """[q], a fraction with a terminating decimal expansion, as that decimal"""
    s = "%.12f" % q
    if Fraction(s) != q:
        raise SystemExit("%s has no short decimal" % q)
    return s.rstrip("0").rstrip(".") if "." in s else s


TABLE2 = [  # model, U-NNRepSupM bound, L-gamma-SclSubM (gamma = 1 - 10^-6) bound
    ("aaron2", "0.879", "0.876"), ("ax", "0.990", "0.989"), ("complex", "0.996", "0.996"),
    ("counterex1c", "0.989", "0.988"), ("cousot9", "0.480", "0.467"), ("easy1", "0.980", "0.979"),
    ("easy2", "0.990", "0.989"), ("exmini", "0.980", "0.979"), ("loops", "0.989", "0.984"),
    ("nd_loop", "0.999", "0.999"), ("ndecr", "0.980", "0.979"), ("nestedLoop", "0.987", "0.978"),
    ("perfect", "0.980", "0.959"), ("random1d", "0.990", "0.989"), ("random2d", "0.990", "0.989"),
    ("relation1", "0.999", "0.999"), ("rsd", "0.979", "0.979"), ("sipma91", "0.977", "0.976"),
    ("speedFails4", "0.979", "0.979"), ("speedpldi2", "0.960", "0.958"), ("speedpldi3", "0.480", "0.467"),
    ("speedpldi4", "0.979", "0.979"), ("terminate", "0.969", "0.968"), ("wcet1", "0.979", "0.979"),
    ("wcet2", "0.998", "0.997"), ("while2", "0.980", "0.960"), ("wise", "0.980", "0.979"),
]

QUESTIONS = []
for m, u, g in TABLE2:
    QUESTIONS.append((m + "_fail", "Experiment1/deltaNNRepSupM/%s.pp" % m, None, "ub", decimal(1 - Fraction(u)), "valid",
                      "Table 2, U-NNRepSupM: termination >= %s, so failure <= %s" % (u, decimal(1 - Fraction(u)))))
    QUESTIONS.append((m + "_succ", "Experiment1/gammaSclSubM/%s.pp" % m, None, "lb", g, "valid",
                      "Table 2, L-gamma-SclSubM, gamma = 1 - 10^-6"))
# Experiment 2 (Table 3): termination (the `[...]` regions) probability; U-NNRepSupM bounds its supremum, L-gamma-
# SclSubM (the tighter gamma) its infimum.  Every setting is asked in both directions, the trivial bounds (<= 1.000,
# >= 0.000) included: they hold of every program, but they are the table's cells, and without them a_2_1, a_3_1 and
# b_1 would have no question at all.  The nontrivial cells come first, as they were written before the trivial ones.
QUESTIONS += [
    ("a_1_1", "Experiment2/a_1_1.pp", None, "ub", "0.825", "valid", "Table 3, (a-1) p1 = 0.2, p2 = 0.4, U-NNRepSupM"),
    ("a_1_2", "Experiment2/a_1_2.pp", None, "lb", "0.692", "valid",
     "Table 3, (a-1) p1 = 0.8, p2 = 0.1, L-gamma-SclSubM gamma = 1 - 10^-6"),
    ("a_2_2", "Experiment2/a_2_2.pp", None, "lb", "0.859", "valid",
     "Table 3, (a-2) M1 = -2, M2 = 1, L-gamma-SclSubM gamma = 1 - 10^-6"),
    ("a_3_2", "Experiment2/a_3_2.pp", None, "lb", "0.871", "valid",
     "Table 3, (a-3) M1 = -2, M2 = 1, L-gamma-SclSubM gamma = 1 - 10^-6"),
    ("b_2", "Experiment2/b_2.pp", None, "lb", "0.510", "valid",
     "Table 3, (b) c = 0.1, p = 0.1, L-gamma-SclSubM gamma = 1 - 10^-6"),
]
EXP2_SETTINGS = [("a_1_1", "(a-1) p1 = 0.2, p2 = 0.4"), ("a_1_2", "(a-1) p1 = 0.8, p2 = 0.1"),
                 ("a_2_1", "(a-2) M1 = -1, M2 = 2"), ("a_2_2", "(a-2) M1 = -2, M2 = 1"),
                 ("a_3_1", "(a-3) M1 = -1, M2 = 2"), ("a_3_2", "(a-3) M1 = -2, M2 = 1"),
                 ("b_1", "(b) c = 0.5, p = 0.1"), ("b_2", "(b) c = 0.1, p = 0.1")]
_asked = {(q[0], q[3]) for q in QUESTIONS}
for m, setting in EXP2_SETTINGS:
    if (m, "ub") not in _asked:
        QUESTIONS.append((m, "Experiment2/%s.pp" % m, None, "ub", "1.000", "valid",
                          "Table 3, %s, U-NNRepSupM: the trivial bound <= 1.000" % setting))
    if (m, "lb") not in _asked:
        QUESTIONS.append((m, "Experiment2/%s.pp" % m, None, "lb", "0.000", "valid",
                          "Table 3, %s, L-gamma-SclSubM gamma = 1 - 10^-6: the trivial bound >= 0.000" % setting))
# Experiment 3 (Table 4): no nondeterminism, so supremum and infimum coincide and a lower bound is asked too.  The
# paper's tightest nontrivial bound per model, and around the true probability: the displayed value and its
# neighbour in the last digit, a bound on the wrong side of the truth being invalid.  True values (exact, from the
# paper's Appendix D formulas, recomputed): (c-1) x0 = 5: ((2/3)^5 - (2/3)^10) / (1 - (2/3)^10) = 0.11640...;
# (c-3) 1/2; (c-4) sum_k 2^-k 3^-k = 1/5; (c-5) as the repository's c_5.pp has it (x := 5): (1/3)^5 = 1/243 =
# 0.0041152..., and as the paper's Appendix D and ATVA's Section H define it (x = 1): 1/3.
TRUTH = [  # model, file, variant, ub valid, ub invalid, lb valid, lb invalid, truth text
    ("c_1_1", "Experiment3/c_1_1.pp", None, "0.117", "0.116", "0.116", "0.117", "0.11640 (Table 4: ~0.116)"),
    ("c_3", "Experiment3/c_3.pp", None, "0.5", "0.499", "0.5", "0.501", "1/2 (Table 4: 0.5)"),
    ("c_4", "Experiment3/c_4.pp", None, "0.2", "0.199", "0.2", "0.201", "1/5 (Table 4: ~0.200)"),
    ("c_5_x0_1", "Experiment3/c_5.pp", ("x := 5;", "x := 1;"), "0.334", "0.333", "0.333", "0.334",
     "1/3 (Table 4 and ATVA Table 4: ~0.333, for x0 = 1)"),
    ("c_5", "Experiment3/c_5.pp", None, "0.00412", "0.00411", "0.00411", "0.00412",
     "1/243, recomputed for the repository's x := 5 (the paper's ~0.333 is for x0 = 1)"),
]
QUESTIONS += [
    ("c_1_1", "Experiment3/c_1_1.pp", None, "ub", "0.530", "valid", "Table 4, (c-1) x0 = 5, U-NNRepSupM linear"),
    ("c_1_2", "Experiment3/c_1_2.pp", None, "ub", "0.504", "valid", "Table 4, (c-1) x0 = 50, U-NNRepSupM linear"),
    ("c_1_3", "Experiment3/c_1_3.pp", None, "ub", "0.501", "valid", "Table 4, (c-1) x0 = 500, U-NNRepSupM linear"),
    ("c_2_3", "Experiment3/c_2_3.pp", None, "ub", "0.0000229", "valid", "Table 4, (c-2) x0 = 500, epsilon-RepSupM"),
    ("c_4", "Experiment3/c_4.pp", None, "ub", "0.333", "valid", "Table 4, (c-4) U-NNRepSupM deg. 4"),
]
for m, f, var, ubv, ubi, lbv, lbi, tt in TRUTH:
    QUESTIONS += [
        (m, f, var, "ub", ubv, "valid", "true probability " + tt),
        (m, f, var, "ub", ubi, "invalid", "true probability " + tt),
        (m, f, var, "lb", lbv, "valid", "true probability " + tt),
        (m, f, var, "lb", lbi, "invalid", "true probability " + tt),
    ]
# (c-3)'s U-NNRepSupM bound <= 0.500 is its true probability, asked above.


def main():
    args = sys.argv[1:]
    requires = "--requires" in args
    args = [a for a in args if a != "--requires"]
    pgcl_dir = None
    if "--pgcl" in args:
        i = args.index("--pgcl")
        pgcl_dir = args[i + 1]
        args = args[:i] + args[i + 2:]
    if len(args) != 2:
        sys.exit(__doc__)
    src, dst = args
    os.makedirs(dst, exist_ok=True)
    rows, seen = [], set()
    for model, rel, variant, mode, thr, verdict, why in QUESTIONS:
        dec = Fraction(thr)
        name = "%s_%s_%s_%s.qhes" % (model, mode, ("%s" % thr).replace(".", "p"), verdict)
        if name in seen:
            raise SystemExit("duplicate question %s" % name)
        seen.add(name)
        text = open(os.path.join(src, rel), encoding="utf-8").read()
        if variant:
            if text.count(variant[0]) != 1:
                raise SystemExit("variant %r does not apply to %s" % (variant, rel))
            text = text.replace(variant[0], variant[1])
        c, main_term = translate(text, mode, requires)
        op = "<=" if mode == "ub" else ">="
        out = "/* Generated by script/gen_takisaka_qhes.py from %s%s of github.com/takisaka/Impl_newSupermartingale\n" % (
            rel, " with %r for %r" % (variant[1], variant[0]) if variant else "")
        out += "   (Takisaka, Oyabu, Urabe and Hasuo, TOPLAS 2021, doi:10.1145/3450967).\n"
        out += "   Question: the probability of reaching the terminal region, %s over schedulers (nondeterminism is %s),\n" % (
            "supremum" if mode == "ub" else "infimum", "max" if mode == "ub" else "min")
        out += "   is %s %s%s.  Expected: %s (%s).%s */\n" % (
            "at most" if mode == "ub" else "at least", thr,
            " for every nondeterministic initial value" if c.inputs else "", verdict, why,
            "\n   Domains (--requires): a loop's `requires` is the source's invariant annotation at its head, P's the"
            "\n   ndet ranges; the checker uses them only if it proves them closed" if requires else "")
        head = "P" + "".join(" " + v for v in c.inputs)
        if c.inputs:
            out += "forall %s. %s => %s %s %s\n" % (" ".join("(%s : real)" % v for v in c.inputs),
                                                     " and ".join("(%s)" % p for p in c.pre), head, op, real(dec))
        else:
            out += "%s %s %s\n" % (head, op, real(dec))
        out += "s.t.\n"
        out += "P%s : real%s =mu %s;\n" % ("".join(" (%s : real)" % v for v in c.inputs),
                                         " requires " + " and ".join("(%s)" % p for p in c.pre)
                                         if requires and c.inputs else "", main_term)
        out += "\n".join(c.funs) + "\n"
        with open(os.path.join(dst, name), "w", encoding="utf-8") as fh:
            fh.write(out)
        if pgcl_dir is not None:
            os.makedirs(pgcl_dir, exist_ok=True)
            hdr = "".join("# " + l.strip().lstrip("/*").rstrip("*/").strip() + "\n" for l in out.split(" */")[0].split("\n"))
            hdr += "# As pGCL: E[reach_hit] is that probability (script/gen_takisaka_qhes.py's PgclEmitter).\n"
            try:
                pg = pgcl_of(text, mode, thr, hdr)
            except Refuse as e:
                pg = None
                print("no pgcl for %s: %s" % (name, e))
            if pg is not None:
                with open(os.path.join(pgcl_dir, name[:-5] + ".pgcl"), "w", encoding="utf-8") as fh:
                    fh.write(pg)
        rows.append((name, rel + (" [%s -> %s]" % variant if variant else ""), mode, thr, verdict, why))
    with open(os.path.join(dst, "expected.tsv"), "w", encoding="utf-8") as fh:
        fh.write("file\tsource\tdirection\tthreshold\texpected\twhy\n")
        for r in rows:
            fh.write("\t".join(r) + "\n")
    print("wrote %d questions" % len(rows))


if __name__ == "__main__":
    main()
