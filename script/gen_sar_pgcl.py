#!/usr/bin/env python3
"""Translate the threshold tasks of the SAR artifact into CoAR's pGCL (`.pgcl`, `-p pgcl`).

    python3 -I script/gen_sar_pgcl.py SRC_DIR OUT_DIR

SRC_DIR is the artifact's `benchmark/` directory (two subdirectories, `table1_colorado/` and
`table2_cp2_real_amber_ours_psi/`, one task per `.txt`); OUT_DIR receives one `.pgcl` per task under the
same subdirectory and file stem, and `OUT_DIR/refused.tsv` lists the tasks that were not translated, with
the reason.  Nothing is solved.

SOURCE.  Li, Li, Han, Wang, Fu and He, "Structural Abstraction and Refinement for Probabilistic Programs",
PACMPL 9 (OOPSLA2), 2025, doi:10.1145/3763115; artifact Zenodo record 15760713 (CC-BY-4.0).  A task is

    { pre } program { post } beta

over unbounded integer variables, and asks whether the violation probability -- the supremum, over the
initial states satisfying `pre` and the schedulers resolving `nondet`, of the probability that the program
terminates in a state violating `post` -- is at most `beta` (the paper's Section 3, "Problem Statement").
The program language is the artifact's ANTLR grammar `Boogie.g4`: assignments of linear integer
expressions, `if`/`else`, `while`, `prob { p1 : S1 ... pn : Sn }` and `nondet { | S1 ... | Sn }`.

TRANSLATION, and why each step preserves the question.
  * The violation probability of a program from one initial state, with no `nondet`, is the weakest
    preexpectation wp[program]([not post]) at that state: both are the probability mass of the terminating
    runs that end outside `post`.  `?Ex [[not post]] <= beta` asks it at every initial state, so
    `pre` is imposed by `if (pre) { program } else { abort }`, where abort (`while (true) { skip }`)
    has preexpectation 0: outside `pre` the bound then holds trivially, inside it the question is the
    source's.
  * `prob` with weights p1..pn (exact rationals read from the decimals) becomes the chain
    {S1}[p1/r1]{ {S2}[p2/r2]{ ... } } with r_i = 1 - p1 - ... - p_(i-1), the standard encoding of an
    n-ary choice by binary ones; it gives S_i the weight p_i exactly.  When the weights sum to s < 1
    (the artifact's Cav7 has eleven weights 0.0909) the last alternative is abort with weight
    (1 - s)/r_n, so the missing mass contributes nothing, as in the source's sub-distribution semantics
    (a run's weight is the product of its branch weights).  A sum above 1 is refused.
  * Integer expressions are flattened into a linear sum and printed as c1 * x1 + ... + c, which is the
    same integer: the grammar has only `+`, binary and unary `-`, numerals and variables.  Every variable
    is declared `int` (signed, ordinary subtraction).
  * A task with `nondet` is written twice: as pGCL with the nondeterministic choice `{ A }[]{ B }` (the maximum under
    the upper bound), and, as before the pGCL reader had that choice, directly as QFL (`.qhes`, `-p qfl`).  The violation probability is a supremum over schedulers, so a nondeterministic choice is the
    `max` of its branches (the scheduler that maximises the probability of ending outside `post`), and the
    question is an upper bound on the least solution of the equations below at every initial state, which is
    the same bound: each `while` becomes one `mu` function of the whole state, `if g then wp(body, F) else k`,
    with k the continuation after the loop; an assignment substitutes, `prob` is the weighted sum of its
    branches (missing mass worth 0, as above), and the post is `if post then 0.0 else 1.0`.  The program is the
    non-recursive function `P` of the initial state; the query is `forall (state). true => P state <= beta`
    (or `pre => ...`).  Program variables are renamed `v_<name>`, so that they cannot meet a function name.

TWO POSTCONDITIONS COME FROM THE PAPER, NOT THE ARTIFACT.  The artifact's tasks `_14_invPend_0.5` and `_16_Vol_0.5`
have an empty postcondition `{}`, so they state no question.  The paper's Table 1 names the postcondition of each
example in its "Parameter" column (for every other Table 1 task that column is the task file's postcondition, as
written or rescaled): the rows read

    InvPend        pAng>100   P3        -     N/A           -        N/A         -     TO     -
    Vol          count>3  P2, P3     -     N/A           -        N/A         -     TO     -

(Bound "-": the paper chose no threshold, since neither SAR nor CegisPro2 could run them -- "our tool only handles
integers as data types -- there are two examples, namely "InvPend" and "Vol", that are beyond the capability of our
current implementation. For exactly these two cases, as they contain non-easily resolvable negative numbers, they
also exceed the capacity of CegisPro2" -- and PSI timed out.)  PAPER_POSTS below supplies those postconditions; beta
is the artifact's (0.5, the number after the empty `{}`), so the question is the same as every other task's.  The
artifact's two files are byte-identical: both hold the inverted-pendulum program, so the `Vol` task asks `count > 3`
of that program, which is not the paper's Vol example (that program is not in the artifact).
"""
import os
import re
import sys
from fractions import Fraction

TOKEN = re.compile(r"\s*(?:(//[^\n]*|/\*.*?\*/)|(\d+\.\d*(?:[eE][-+]?\d+)?|\d+[eE][-+]?\d+)|(\d+)|"
                   r"([A-Za-z_][A-Za-z_0-9]*)|(==|!=|>=|<=|&&|\|\||[-+<>(){};:=!|]))", re.S)


class Refuse(Exception):
    pass


# Postconditions taken from the paper's Table 1 "Parameter" column for the tasks whose artifact file has an empty
# postcondition (see the header).  Keyed by the task's path below SRC_DIR.
PAPER_POSTS = {
    "table1_colorado/_14_invPend_0.5.txt": "pAng > 100",
    "table1_colorado/_16_Vol_0.5.txt": "count > 3",
}


def tokenize(text):
    toks, pos = [], 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            if text[pos:].strip() == "":
                break
            raise Refuse("cannot read %r" % text[pos:pos + 20])
        pos = m.end()
        if m.group(1):
            continue
        if m.group(2):
            toks.append(("real", m.group(2)))
        elif m.group(3):
            toks.append(("int", m.group(3)))
        elif m.group(4):
            toks.append(("id", m.group(4)))
        else:
            toks.append(("op", m.group(5)))
    return toks


class Parser:
    def __init__(self, toks):
        self.toks, self.i, self.vars = toks, 0, set()
        self.has_nondet = False

    def peek(self, k=0):
        return self.toks[self.i + k] if self.i + k < len(self.toks) else ("eof", "")

    def eat(self, val=None, kind=None):
        t = self.peek()
        if (val is not None and t[1] != val) or (kind is not None and t[0] != kind):
            raise Refuse("expected %s at token %d, found %r" % (val or kind, self.i, t[1]))
        self.i += 1
        return t

    # program
    def task(self):
        self.eat("{")
        pre = self.bexp()
        self.eat("}")
        body = self.block(("{",))
        self.eat("{")
        if self.peek()[1] == "}":
            post = None  # empty: the caller supplies the paper's postcondition or refuses
        else:
            post = self.bexp()
        self.eat("}")
        t = self.peek()
        if t[0] not in ("real", "int"):
            raise Refuse("no threshold")
        self.i += 1
        if self.peek()[0] != "eof":
            raise Refuse("text after the threshold")
        return pre, body, post, Fraction(t[1])

    def block(self, stops):
        stmts = []
        while self.peek()[1] not in stops and self.peek()[0] != "eof":
            stmts.append(self.stmt())
        return stmts

    def stmt(self):
        t = self.peek()
        if t == ("id", "while"):
            self.eat()
            self.eat("(")
            g = self.bexp()
            self.eat(")")
            self.eat("{")
            b = self.block(("}",))
            self.eat("}")
            return ("while", g, b)
        if t == ("id", "if"):
            self.eat()
            self.eat("(")
            g = self.bexp()
            self.eat(")")
            self.eat("{")
            b1 = self.block(("}",))
            self.eat("}")
            b2 = []
            if self.peek() == ("id", "else"):
                self.eat()
                self.eat("{")
                b2 = self.block(("}",))
                self.eat("}")
            return ("if", g, b1, b2)
        if t == ("id", "prob"):
            self.eat()
            self.eat("{")
            branches = []
            while self.peek()[1] != "}":
                w = self.peek()
                if w[0] not in ("real", "int"):
                    raise Refuse("a prob branch without a weight")
                self.i += 1
                self.eat(":")
                branches.append((Fraction(w[1]), self.branch_body()))
            self.eat("}")
            return ("prob", branches)
        if t == ("id", "nondet"):
            self.eat()
            self.eat("{")
            branches = []
            while self.peek()[1] == "|":
                self.eat("|")
                body = []
                while self.peek()[1] not in ("|", "}"):
                    body.append(self.stmt())
                branches.append(body)
            self.eat("}")
            if not branches:
                raise Refuse("an empty nondet")
            self.has_nondet = True
            return ("nondet", branches)
        if t[0] == "id":
            self.eat()
            self.eat("=")
            e = self.iexp()
            # The artifact's parser (ANTLR) recovers from a missing ';' before the next statement or a
            # closing brace (amber_1_SeqLoop has two), so the same is accepted here and nothing else.
            if self.peek()[1] == ";":
                self.eat(";")
            elif not (self.peek()[1] in ("}", "{") or self.peek()[1] in ("while", "if", "prob", "nondet")
                      or (self.peek()[0] == "id" and self.peek(1)[1] == "=")):
                raise Refuse("an assignment not ended by ';'")
            self.vars.add(t[1])
            return ("assign", t[1], e)
        raise Refuse("unexpected %r" % (t[1],))

    def branch_body(self):
        # A branch runs up to the next weight followed by ':' or the closing brace.
        stmts = []
        while not (self.peek()[1] == "}" or (self.peek()[0] in ("real", "int") and self.peek(1)[1] == ":")):
            stmts.append(self.stmt())
        return stmts

    # integer expressions, as a linear form {var: coeff, None: const}
    def iexp(self):
        acc = self.iunary()
        while self.peek()[1] in ("+", "-"):
            op = self.eat()[1]
            rhs = self.iunary()
            acc = lin_add(acc, rhs if op == "+" else lin_neg(rhs))
        return acc

    def iunary(self):
        t = self.peek()
        if t[1] == "-":
            self.eat()
            return lin_neg(self.iunary())
        if t[1] == "(":
            self.eat()
            e = self.iexp()
            self.eat(")")
            return e
        if t[0] == "int":
            self.eat()
            return {None: int(t[1])}
        if t[0] == "id" and t[1] not in ("true", "false"):
            self.eat()
            self.vars.add(t[1])
            return {t[1]: 1}
        raise Refuse("unexpected %r in an integer expression" % (t[1],))

    # boolean expressions: ! binds tightest, then comparisons, then &&, then || (the grammar's order)
    def bexp(self):
        acc = self.band()
        while self.peek()[1] == "||":
            self.eat()
            acc = ("or", acc, self.band())
        return acc

    def band(self):
        acc = self.bnot()
        while self.peek()[1] == "&&":
            self.eat()
            acc = ("and", acc, self.bnot())
        return acc

    def bnot(self):
        t = self.peek()
        if t[1] == "!":
            self.eat()
            return ("not", self.bnot())
        if t in (("id", "true"), ("id", "false")):
            self.eat()
            return ("const", t[1] == "true")
        if t[1] == "(":
            # a parenthesised boolean, or a parenthesised integer expression starting a comparison
            save = self.i
            try:
                self.eat("(")
                b = self.bexp()
                self.eat(")")
                if self.peek()[1] not in ("<", "<=", ">", ">=", "==", "!=", "+", "-"):
                    return b
            except Refuse:
                pass
            self.i = save
        lhs = self.iexp()
        op = self.eat(kind="op")[1]
        if op not in ("<", "<=", ">", ">=", "==", "!="):
            raise Refuse("expected a comparison, found %r" % op)
        return ("cmp", op, lhs, self.iexp())


def lin_add(a, b):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v != 0 or k is None}


def lin_neg(a):
    return {k: -v for k, v in a.items()}


def show_lin(a):
    terms = [(k, v) for k, v in sorted(a.items(), key=lambda kv: (kv[0] is None, kv[0] or "")) if v != 0]
    if not terms:
        return "0"
    pos = [(k, v) for k, v in terms if v > 0]
    neg = [(k, -v) for k, v in terms if v < 0]

    def one(k, v):
        if k is None:
            return str(v)
        return k if v == 1 else "%d * %s" % (v, k)

    s = " + ".join(one(k, v) for k, v in pos) if pos else "0"
    for k, v in neg:
        s += " - " + one(k, v)
    return s


def show_b(b):
    tag = b[0]
    if tag == "const":
        return "true" if b[1] else "false"
    if tag == "not":
        return "not (%s)" % show_b(b[1])
    if tag in ("and", "or"):
        return "(%s) %s (%s)" % (show_b(b[1]), "&" if tag == "and" else "||", show_b(b[2]))
    _, op, l, r = b
    # move everything to the left so that each side is printed without parentheses
    # The pGCL grammar has no negative numeral, so a negative constant stays on the left as a subtraction:
    # x >= -100 is printed x + 100 >= 0.
    d = lin_add(l, lin_neg(r))
    c = -d.pop(None, 0)
    if c < 0:
        d[None], c = -c, 0
    lhs = show_lin({k: v for k, v in d.items()} or {None: 0})
    if op == "==":
        return "%s = %d" % (lhs, c)
    if op == "!=":
        return "not (%s = %d)" % (lhs, c)
    return "%s %s %d" % (lhs, op, c)


def frac(q):
    return str(q.numerator) if q.denominator == 1 else "%d/%d" % (q.numerator, q.denominator)


ABORT = "while (true) { skip }"


def show_stmts(stmts, ind):
    pad = "\t" * ind
    if not stmts:
        return pad + "skip\n"
    out = ""
    for s in stmts:
        if s[0] == "assign":
            out += "%s%s := %s;\n" % (pad, s[1], show_lin(s[2]))
        elif s[0] == "while":
            out += "%swhile (%s) {\n%s%s}\n" % (pad, show_b(s[1]), show_stmts(s[2], ind + 1), pad)
        elif s[0] == "if":
            out += "%sif (%s) {\n%s%s} else {\n%s%s}\n" % (
                pad, show_b(s[1]), show_stmts(s[2], ind + 1), pad, show_stmts(s[3], ind + 1), pad)
        elif s[0] == "prob":
            out += show_choice(s[1], ind)
        elif s[0] == "nondet":
            out += show_nondet(s[1], ind)
    return out


def show_nondet(branches, ind):
    """`nondet { | S1 ... | Sn }` as nested nondeterministic choices {S1}[]{ {S2}[]{ ... } }: the maximum of the
    branches under the upper-bound query, as the scheduler that maximises the violation probability chooses."""
    p = "\t" * ind
    if len(branches) == 1:
        return show_stmts(branches[0], ind)
    return "%s{\n%s%s}[]{\n%s%s}\n" % (p, show_stmts(branches[0], ind + 1), p, show_nondet(branches[1:], ind + 1), p)


def show_choice(branches, ind):
    pad = "\t" * ind
    total = sum(w for w, _ in branches)
    if total > 1 or any(w < 0 for w, _ in branches):
        raise Refuse("prob weights %s sum to %s > 1" % ([frac(w) for w, _ in branches], frac(total)))
    alts = list(branches)
    if total < 1:
        alts.append((1 - total, None))  # the missing mass: abort
    rest = Fraction(1)

    def alt_text(body, i):
        return ("\t" * i) + ABORT + "\n" if body is None else show_stmts(body, i)

    def chain(k, rest, i):
        p = "\t" * i
        w, body = alts[k]
        if k == len(alts) - 1:
            return alt_text(body, i)
        q = w / rest
        return "%s{\n%s%s}[%s]{\n%s%s}\n" % (p, alt_text(body, i + 1), p, frac(q),
                                            chain(k + 1, rest - w, i + 1), p)

    return chain(0, rest, ind)


def lin_subst(a, env):
    r = {None: a.get(None, 0)}
    for k, v in a.items():
        if k is not None:
            r = lin_add(r, {kk: vv * v for kk, vv in env[k].items()})
    return r


def show_lin_q(a):
    return show_lin({("v_" + k if k is not None else None): v for k, v in a.items()})


def show_bq(b, env):
    tag = b[0]
    if tag == "const":
        return "true" if b[1] else "false"
    if tag == "not":
        return "not (%s)" % show_bq(b[1], env)
    if tag in ("and", "or"):
        return "(%s) %s (%s)" % (show_bq(b[1], env), tag, show_bq(b[2], env))
    _, op, l, r = b
    d = lin_add(lin_subst(l, env), lin_neg(lin_subst(r, env)))
    c = -d.pop(None, 0)
    if c < 0:
        d[None], c = -c, 0
    lhs = show_lin_q(d or {None: 0})
    return "%s %s %d" % (lhs, {"==": "=", "!=": "!="}.get(op, op), c)


def real_lit(q):
    return "%d.0" % q.numerator if q.denominator == 1 else "(%d.0 / %d.0)" % (q.numerator, q.denominator)


class QflCompiler:
    """wp of a SAR program as QFL equations over the whole state (see the header)."""

    def __init__(self, names):
        self.names, self.funs = names, []

    def call(self, f, env):
        return "%s %s" % (f, " ".join("(%s)" % show_lin_q(env[n]) for n in self.names))

    def wp(self, stmts, k):
        for st in reversed(stmts):
            k = self.wp1(st, k)
        return k

    def wp1(self, st, k):
        tag = st[0]
        if tag == "assign":
            x, e = st[1], st[2]
            return lambda env: k(dict(env, **{x: lin_subst(e, env)}))
        if tag == "if":
            a, b = self.wp(st[2], k), self.wp(st[3], k)
            return lambda env: "(if %s then %s else %s)" % (show_bq(st[1], env), a(env), b(env))
        if tag == "prob":
            if sum(w for w, _ in st[1]) > 1:
                raise Refuse("prob weights sum above 1")
            arms = [(w, self.wp(body, k)) for w, body in st[1]]
            return lambda env: "(%s)" % " + ".join("%s * %s" % (real_lit(w), a(env)) for w, a in arms)
        if tag == "nondet":
            arms = [self.wp(body, k) for body in st[1]]

            def nd(env):
                terms = [a(env) for a in arms]
                acc = terms[-1]
                for t in reversed(terms[:-1]):
                    acc = "max (%s) (%s)" % (t, acc)
                return acc
            return nd
        if tag == "while":
            f = "F%d" % len(self.funs)
            self.funs.append(None)
            ident = {n: {n: 1} for n in self.names}
            body = self.wp(st[2], lambda env: self.call(f, env))
            self.funs[int(f[1:])] = "%s %s : real =mu\n  if %s then %s else %s;" % (
                f, " ".join("(v_%s : int)" % n for n in self.names), show_bq(st[1], ident), body(ident), k(ident))
            return lambda env: self.call(f, env)
        raise Refuse("statement %s" % tag)


def convert_qhes(p, pre, body, post, beta, rel, post_note=""):
    names = sorted(p.vars | vars_of_b(pre) | vars_of_b(post))
    c = QflCompiler(names)
    ident = {n: {n: 1} for n in names}
    final = lambda env: "(if %s then 0.0 else 1.0)" % show_bq(post, env)
    main = c.wp(body, final)(ident)
    params = " ".join("(v_%s : int)" % n for n in names)
    out = "/* Generated by script/gen_sar_pgcl.py from the SAR artifact (Zenodo 15760713), %s.\n" % rel
    out += "   Question: the violation probability, over every scheduler (nondet is max), at most beta at every\n"
    out += "   initial state satisfying the precondition (Li et al., OOPSLA 2025, Section 3).%s */\n" % (
        ("\n   " + post_note) if post_note else "")
    out += "forall %s. %s => P %s <= %s\n" % (params, show_bq(pre, ident), " ".join("v_" + n for n in names),
                                             real_lit(beta))
    out += "s.t.\n"
    out += "P %s : real =mu %s;\n" % (params, main)
    out += "\n".join(f for f in c.funs) + "\n"
    return out


def vars_of_b(b):
    tag = b[0]
    if tag == "const":
        return set()
    if tag == "not":
        return vars_of_b(b[1])
    if tag in ("and", "or"):
        return vars_of_b(b[1]) | vars_of_b(b[2])
    return {k for k in list(b[2]) + list(b[3]) if k is not None}


def subdistributions(x):
    """The weight sums below 1 of the `prob` blocks of a parsed program (the missing mass aborts)."""
    out = []
    if isinstance(x, tuple) and x and x[0] == "prob":
        total = sum(w for w, _ in x[1])
        if total < 1:
            out.append(total)
    if isinstance(x, (tuple, list)):
        for y in x:
            out += subdistributions(y)
    return out


def convert(path, rel):
    with open(path, encoding="utf-8") as f:
        text = f.read()
    p = Parser(tokenize(text))
    pre, body, post, beta = p.task()
    post_note = ""
    sums = subdistributions(body)
    sub_note = ("Prob weights sum below 1 as written (sums %s): the missing mass aborts (a run's weight is the product "
                "of its branch weights)." % ", ".join(sorted({frac(s) for s in sums}))) if sums else ""
    if post is None:
        if rel not in PAPER_POSTS:
            raise Refuse("empty postcondition (no question is stated)")
        q = Parser(tokenize(PAPER_POSTS[rel]))
        post = q.bexp()
        if q.peek()[0] != "eof":
            raise Refuse("cannot read the paper's postcondition %r" % PAPER_POSTS[rel])
        post_note = ("The artifact's postcondition is empty; the postcondition %s is the paper's (Table 1, "
                     "Parameter column) and beta the artifact's." % PAPER_POSTS[rel])
    outs = []
    if p.has_nondet:
        outs.append(("qhes", convert_qhes(p, pre, body, post, beta, rel,
                                          "\n   ".join(n for n in (post_note, sub_note) if n))))
    # collect variables of pre and post too
    names = sorted(p.vars)
    out = "# Generated by script/gen_sar_pgcl.py from the SAR artifact (Zenodo 15760713), %s.\n" % rel
    out += "# Question: violation probability, wp[program]([not post]), at most beta at every initial state\n"
    out += "# satisfying the precondition (Li et al., OOPSLA 2025, Section 3)%s.\n" % (
        "; a nondeterministic choice {A}[]{B} is the maximum, the scheduler the violation probability is a supremum over"
        if p.has_nondet else "")
    if post_note:
        out += "# %s\n" % post_note
    if sub_note:
        out += "# %s\n" % sub_note
    out += "".join("int %s;\n" % v for v in names) + "\n"
    if pre == ("const", True):
        out += show_stmts(body, 0)
    else:
        out += "if (%s) {\n%s} else {\n\t%s\n}\n" % (show_b(pre), show_stmts(body, 1), ABORT)
    out += "\n?Ex [[not (%s)]] <= %s\n" % (show_b(post), frac(beta))
    return outs + [("pgcl", out)]


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    src, dst = sys.argv[1], sys.argv[2]
    done, refused = 0, []
    for sub in sorted(os.listdir(src)):
        d = os.path.join(src, sub)
        if not os.path.isdir(d):
            continue
        for name in sorted(os.listdir(d)):
            if not name.endswith(".txt") or name.startswith("."):
                continue
            rel = "%s/%s" % (sub, name)
            try:
                outs = convert(os.path.join(d, name), rel)
            except Refuse as e:
                refused.append((rel, str(e)))
                continue
            os.makedirs(os.path.join(dst, sub), exist_ok=True)
            for ext, text in outs:
                with open(os.path.join(dst, sub, name[:-4] + "." + ext), "w", encoding="utf-8") as f:
                    f.write(text)
            done += 1
    os.makedirs(dst, exist_ok=True)
    with open(os.path.join(dst, "refused.tsv"), "w", encoding="utf-8") as f:
        for rel, why in refused:
            f.write("%s\t%s\n" % (rel, why))
    print("translated %d, refused %d" % (done, len(refused)))


if __name__ == "__main__":
    main()
