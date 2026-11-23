#!/usr/bin/env python3
"""Translate the example terms of ASTNAR and LowerBound (Beutner and Ong, PLDI 2021) into QHFL questions (RCaml's
OCaml syntax in expectation mode, as benchmarks/QHFL/icfp24 writes them).

    python3 -I script/gen_astnar_qhfl.py SRC OUT_DIR

SRC is the directory script/fetch_benchmarks.sh astnar-pldi21 fills (benchmarks/QHFL/astnar-src): astnar/examples.md
and lowerbound/examples.md, each term in double quotes (LowerBound's after `-i`) with the tool's expected output.
OUT_DIR receives one .ml per term, `translated.tsv` and `refused.tsv`.  Nothing is solved.

The terms are untyped call-by-value SPCF (the paper's Section 2): real numerals, variables, `+`, `-`, `sample` (a
uniform draw from [0, 1]), `if M then N else P` (N when the value of M is at most 0, P otherwise: so
`if sample - 0.7 then A else B` takes A with probability 0.7, as LowerBound's printed bound for 1dRW(7/10, 1) needs),
`^x. M` (a lambda, here only applied at once), application, and `fix f x. M`.  An ASTNAR term is the body of
`fix f x. M` with f and x free (the tool's input form); a LowerBound term is a closed application `(fix f x. M) N`.

The translation is a continuation-passing one into the expectation reading of QHFL (`hfl_prop_as_expectation`): the
recursive function becomes `f x k`, whose value is the expectation of `k` applied to the result, a draw becomes
`unif (fun s -> ...)` (the expectation over s uniform in [0, 1]), and a conditional a test of the value against 0.
With `k` returning 1.0 for every result, `f x k` is the probability that the call terminates (the least fixpoint).
- ASTNAR's question is almost-sure termination from every argument, the tool's printed verdict "This term is AST!":
  `typeof(f) <: float -> (float -> {r = 1.0}) -> {ret | 1.0 <= ret}` (expected: valid).
- LowerBound's question is a lower bound on the probability of termination; the tool's printed bound (an exact
  fraction) is asked, rounded down to ten decimal digits: `{x | x = N} -> (float -> {r = 1.0}) -> {ret | b <= ret}`
  (expected: valid, by LowerBound's soundness).  A closed term whose argument is not a numeral (pedestrian's `sample`)
  is asked through `main k`, the draw followed by the call.
Refused: `sig(.)` (the sigmoid, which is not polynomial) and `score(.)` (soft conditioning), named per term.
"""
import os
import re
import sys
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction


class Refused(Exception):
    pass


# ---------------------------------------------------------------- reader

TOK = re.compile(r"\s*(?:(\d+(?:\.\d+)?)|(fix|if|then|else|sample)\b|([A-Za-z_][A-Za-z_0-9]*)|(\^|[-+().]))")


def tokens(text):
    out, pos = [], 0
    text = text.strip()
    while pos < len(text):
        m = TOK.match(text, pos)
        if not m or m.end() == pos:
            raise Refused("unreadable text at %r" % text[pos:pos + 15])
        pos = m.end()
        if m.group(1):
            out.append(("num", m.group(1)))
        elif m.group(2):
            out.append(("kw", m.group(2)))
        elif m.group(3):
            out.append(("id", m.group(3)))
        else:
            out.append(("sym", m.group(4)))
    return out


class Parser:
    """term := 'if' term 'then' term 'else' term | 'fix' id id '.' term | '^' id '.' term | sum
    sum := app (('+' | '-') app)* ; app := atom atom* ; atom := num | id | 'sample' | '(' term ')'"""

    def __init__(self, text):
        self.t, self.i = tokens(text), 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else (None, None)

    def eat(self, kind=None, val=None):
        k, v = self.peek()
        if (kind and k != kind) or (val and v != val):
            raise Refused("expected %s at token %d (%r)" % (val or kind, self.i, v))
        self.i += 1
        return v

    def term(self):
        k, v = self.peek()
        if (k, v) == ("kw", "if"):
            self.eat()
            c = self.term()
            self.eat("kw", "then")
            a = self.term()
            self.eat("kw", "else")
            return ("if", c, a, self.term())
        if (k, v) == ("kw", "fix"):
            self.eat()
            f, x = self.eat("id"), self.eat("id")
            self.eat("sym", ".")
            return ("fix", f, x, self.term())
        if (k, v) == ("sym", "^"):
            self.eat()
            x = self.eat("id")
            self.eat("sym", ".")
            return ("lam", x, self.term())
        e = self.app()
        while self.peek() in (("sym", "+"), ("sym", "-")):
            op = self.eat()
            e = (op, e, self.app())
        return e

    def app(self):
        e = self.atom()
        while True:
            k, v = self.peek()
            if k in ("num", "id") or (k, v) in (("kw", "sample"), ("sym", "(")):
                e = ("app", e, self.atom())
            else:
                return e

    def atom(self):
        k, v = self.peek()
        if k == "num":
            self.eat()
            return ("num", Fraction(v))
        if k == "id":
            self.eat()
            if v in ("sig", "score"):
                raise Refused("`%s(.)` (%s)" % (v, "the sigmoid, not polynomial" if v == "sig" else "soft conditioning"))
            return ("var", v)
        if (k, v) == ("kw", "sample"):
            self.eat()
            return ("sample",)
        if (k, v) == ("sym", "("):
            self.eat()
            e = self.term()
            self.eat("sym", ")")
            return e
        raise Refused("unexpected token %r" % (v,))

    def whole(self):
        e = self.term()
        if self.i != len(self.t):
            raise Refused("text after the term at token %d" % self.i)
        return e


# ---------------------------------------------------------------- CPS into QHFL's OCaml syntax

def fnum(q):
    q = Fraction(q)
    if q.denominator == 1:
        return "%d.0" % q.numerator if q >= 0 else "(-. %d.0)" % -q.numerator
    s = "(%d.0 /. %d.0)" % (abs(q.numerator), q.denominator)
    return s if q > 0 else "(-. %s)" % s


class CPS:
    def __init__(self, f):
        self.f, self.n = f, 0

    def fresh(self, base):
        self.n += 1
        return "%s%d" % (base, self.n)

    def go(self, e, k):
        """The expectation of continuation k (a function from an OCaml float expression to an OCaml prop expression)
        over the results of e."""
        tag = e[0]
        if tag == "num":
            return k(fnum(e[1]))
        if tag == "var":
            return k(e[1])
        if tag == "sample":
            s = self.fresh("s")
            return "unif (fun %s -> %s)" % (s, k(s))
        if tag in ("+", "-"):
            return self.go(e[1], lambda a: self.go(e[2], lambda b: k("(%s %s. %s)" % (a, tag, b))))
        if tag == "if":
            return self.go(e[1], lambda c: "(if %s <= 0.0 then %s else %s)" % (c, self.go(e[2], k), self.go(e[3], k)))
        if tag == "app":
            fn, arg = e[1], e[2]
            if fn == ("var", self.f):
                r = self.fresh("r")
                return self.go(arg, lambda a: "%s %s (fun %s -> %s)" % (self.f, a, r, k(r)))
            if fn[0] == "lam":
                return self.go(arg, lambda a: "(let %s = %s in %s)" % (fn[1], a, self.go(fn[2], k)))
            raise Refused("an application of something other than the recursive function or a lambda")
        if tag == "lam":
            raise Refused("a lambda that is not applied at once")
        if tag == "fix":
            raise Refused("a nested fix")
        raise Refused("a term %r" % (tag,))


def program(f, x, body):
    c = CPS(f)
    text = c.go(body, lambda v: "k %s" % v)
    return ("[@@@mode \"hfl_prop_as_expectation\"]\n\nexternal unif : (float -> float) -> float = \"unknown\"\n"
            "let rec %s %s k = %s\n" % (f, x, text))


def floor10(q):
    with localcontext() as ctx:
        ctx.prec = 60
        d = Decimal(q.numerator) / Decimal(q.denominator)
        return d.quantize(Decimal("1e-10"), rounding=ROUND_FLOOR)


# ---------------------------------------------------------------- the two files

def sections(text):
    """[(heading, body)] of a Markdown file's `## ` sections."""
    out, cur, buf = [], None, []
    for line in text.split("\n"):
        if line.startswith("## "):
            if cur is not None:
                out.append((cur, "\n".join(buf)))
            cur, buf = line[3:].strip().rstrip(":"), []
        elif cur is not None:
            buf.append(line)
    if cur is not None:
        out.append((cur, "\n".join(buf)))
    return [(h, b) for h, b in out if h != "References"]


def stem(name):
    s = re.sub(r"[^A-Za-z0-9]+", "_", name).strip("_").lower()
    return s


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    src, out = sys.argv[1:]
    os.makedirs(out, exist_ok=True)
    rows, refused = [], []
    for h, body in sections(open(os.path.join(src, "astnar", "examples.md"), encoding="utf-8").read()):
        terms = re.findall(r'^"(.*)"\s*$', body, re.M)
        where = "astnar/examples.md, section %s" % h
        try:
            if len(terms) != 1:
                raise Refused("%d quoted terms in the section" % len(terms))
            if "This term is AST!" not in body:
                raise Refused("no AST verdict printed")
            e = Parser(terms[0]).whole()
            prog = program("f", "x", e)
        except Refused as ex:
            refused.append((where, str(ex)))
            continue
        name = "astnar_%s_ast_sat.ml" % stem(h)
        hdr = ("(* ASTNAR (Beutner and Ong, PLDI 2021, doi:10.1145/3453483.3454111), github.com/ravenbeutner/astnar at\n"
               "   85855636e1 (GPL-3.0), %s: the body of fix f x, %s.\n"
               "   The tool prints \"This term is AST!\".  Translated by script/gen_astnar_qhfl.py: f x k is the expectation of k\n"
               "   over the results of f x, so with k returning 1.0 it is the probability of termination; the question is\n"
               "   that it is 1 from every argument (expected: valid). *)\n" % (where, terms[0].strip()))
        txt = hdr + prog + ("\n[@@@assert \"typeof(f) <: { x : float | true } -> (float -> { r : prop | r = 1.0 }) -> "
                            "{ ret : prop | 1.0 <= ret }\"]\n")
        open(os.path.join(out, name), "w").write(txt)
        rows.append((name, where, terms[0].strip(), "1 (AST)", "valid"))
    for h, body in sections(open(os.path.join(src, "lowerbound", "examples.md"), encoding="utf-8").read()):
        where = "lowerbound/examples.md, section %s" % h
        try:
            m = re.search(r'-i\s+"(.*?)"', body)
            b = re.search(r"A lower bound on the termination probability is (\d+) / (\d+)", body)
            if not m or not b:
                raise Refused("no term or no printed bound")
            bound = Fraction(int(b.group(1)), int(b.group(2)))
            e = Parser(m.group(1)).whole()
            if e[0] != "app" or e[1][0] != "fix":
                raise Refused("not an application of a fix")
            _, f, x, fbody = e[1]
            prog = program(f, x, fbody)
            lb = floor10(bound)
            arg = e[2]
            if arg[0] == "num":
                spec = "typeof(%s) <: { %s : float | %s = %s } -> (float -> { r : prop | r = 1.0 }) -> { ret : prop | %s <= ret }" % (
                    f, x, x, fnum(arg[1]).replace(".0", ".0"), lb)
                extra = ""
            else:
                c = CPS(f)
                extra = "let main k = %s\n" % c.go(("app", ("var", f), arg), lambda v: "k %s" % v)
                spec = "typeof(main) <: (float -> { r : prop | r = 1.0 }) -> { ret : prop | %s <= ret }" % lb
        except Refused as ex:
            refused.append((where, str(ex)))
            continue
        name = "lowerbound_%s_lb_sat.ml" % stem(h)
        hdr = ("(* LowerBound (Beutner and Ong, PLDI 2021, doi:10.1145/3453483.3454111), github.com/ravenbeutner/astnar at\n"
               "   85855636e1 (GPL-3.0), %s: %s.\n"
               "   The tool prints the lower bound %s / %s on the probability of termination.  Translated by\n"
               "   script/gen_astnar_qhfl.py: f x k is the expectation of k over the results of f x, so with k returning 1.0 it\n"
               "   is the probability of termination; the question is that bound rounded down to ten decimal digits,\n"
               "   %s (expected: valid). *)\n" % (where, m.group(1).strip(), b.group(1), b.group(2), lb))
        txt = hdr + prog + extra + "\n[@@@assert \"%s\"]\n" % spec
        open(os.path.join(out, name), "w").write(txt)
        rows.append((name, where, m.group(1).strip(), str(lb), "valid"))
    with open(os.path.join(out, "translated.tsv"), "w") as fh:
        fh.write("output\tsource\tterm\tbound\texpected\n")
        for r in rows:
            fh.write("\t".join(r) + "\n")
    with open(os.path.join(out, "refused.tsv"), "w") as fh:
        fh.write("source\treason\n")
        for r in refused:
            fh.write("\t".join(r) + "\n")
    print("astnar: %d outputs, %d refused" % (len(rows), len(refused)))


if __name__ == "__main__":
    main()
