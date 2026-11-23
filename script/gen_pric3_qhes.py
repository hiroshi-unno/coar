#!/usr/bin/env python3
"""Translate PrIC3's CAV 2020 PRISM models into stochastic Horn clause problems (.qhes).

The models are fetched, never shipped (script/fetch_benchmarks.sh pric3-cav20 puts them under
benchmarks/QFL/bounds/pric3-cav20/Benchmarks_CAV/).  This script writes one .qhes per (model, threshold) of
PrIC3's Table 1 (the instance list of its benchmarks/cav/table1.py, copied below as data) into
benchmarks/QFL/bounds/pric3-cav20-qhes/, which is ignored by git like the models.

The PRISM subset read: a `dtmc` or `mdp` header; `const [int|double] NAME = expr;`; one module whose
variables are bounded integers `x : [lo..hi] init e;` or Booleans `b : bool init e;`; commands
`[] guard -> p1 : u1 + ... + pk : uk;` (or a single update with no probability) whose probabilities are
constants; `label "goal" = expr;`.  Anything else is refused by name.

The encoding (the stochastic Horn clause paper's, section 3): one function P over the model's variables
(Booleans as 0/1 integers) whose least fixpoint is the probability of eventually reaching "goal":

    P(v) =mu if goal(v) then 1 else <commands>

where the commands of a DTMC are a chain `if g1 then C1 else if g2 then C2 ... else 0.0` (a state with
no enabled command deadlocks and never reaches the goal; PRISM resolves overlapping DTMC guards by a
uniform choice, so overlapping guards are refused -- checked by enumeration where the state space is
small enough, assumed and reported otherwise) and those of an MDP are the `max` over the enabled ones;
a probabilistic choice is a uniform draw `rnd u in [0.0, 1.0]` with threshold `if`s on the cumulative
probabilities.  The variables' ranges become the function's argument domain (`requires`), and the
query is `P(init) <= lambda`.

The expected verdict (the file-name suffix) compares lambda with the exact reachability probability,
computed here for each model family by a closed form or an exact recursion stated beside it (the
paper's printed probabilities are rounded, and one is wrong; see `exact_value`).
"""
import os
import re
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 80

SRC = "benchmarks/QFL/bounds/pric3-cav20/Benchmarks_CAV"
DST = "benchmarks/QFL/bounds/pric3-cav20-qhes"
COMMIT = "2313b6cd2cd70871fb1b3ca78d6dbeb0f5976c7d"

# PrIC3's benchmarks/cav/table1.py at the commit above: (file, |S| as printed, Pr as printed, thresholds).
INSTANCES = [
    ("brp_small.pm", "10^3", "0.035", ["0.1", "0.01", "0.005"]),
    ("zero_conf_medium.pm", "10^4", "0.5", ["0.9", "0.75", "0.52", "0.45"]),
    ("zero_conf_gigantic_2.pm", "10^9", "~0.55", ["0.9", "0.75", "0.52", "0.45"]),
    ("chain_small.pm", "1001", "0.394", ["0.9", "0.4", "0.35", "0.3"]),
    ("chain_medium.pm", "10001", "0.394", ["0.9", "0.48", "0.4", "0.3"]),
    ("chain_gigantic.pm", "10^12", "0.394", ["0.9", "0.4"]),
    ("double_chain_small.pm", "1002", "0.215", ["0.9", "0.3", "0.216", "0.15"]),
    ("double_chain_medium.pm", "10002", "0.22", ["0.9", "0.3", "0.24"]),
    ("double_chain_gigantic.pm", "10^7", "2.6E-4", ["0.004", "0.00027"]),
]


class Refused(Exception):
    pass


# ---------------------------------------------------------------- lexer and expressions

TOKEN = re.compile(r"\s*(?:(//[^\n]*)|(\d+\.\d+(?:[eE][-+]?\d+)?|\d+(?:[eE][-+]?\d+)?)|([A-Za-z_][A-Za-z_0-9]*'?)|"
                   r"(\.\.|<=|>=|!=|->|[-+*/()\[\]:;=<>&|!,\"]))")


def tokens(text):
    out, pos = [], 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m or m.end() == pos:
            if text[pos:].strip() == "":
                break
            raise Refused("unreadable text at %r" % text[pos:pos + 20])
        pos = m.end()
        if m.group(1):
            continue
        out.append(m.group(2) or m.group(3) or m.group(4))
    return out


class Parser:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def eat(self, want=None):
        tok = self.peek()
        if tok is None or (want is not None and tok != want):
            raise Refused("expected %r, found %r" % (want, tok))
        self.i += 1
        return tok

    # expressions: ('num', Fraction) | ('var', name) | ('bool', b) | (op, a, b) | ('not', a) | ('neg', a)
    def expr(self):
        return self.disj()

    def disj(self):
        a = self.conj()
        while self.peek() == "|":
            self.eat()
            a = ("|", a, self.conj())
        return a

    def conj(self):
        a = self.neg()
        while self.peek() == "&":
            self.eat()
            a = ("&", a, self.neg())
        return a

    def neg(self):
        if self.peek() == "!":
            self.eat()
            return ("not", self.neg())
        return self.cmp()

    def cmp(self):
        a = self.add()
        if self.peek() in ("=", "!=", "<", "<=", ">", ">="):
            op = self.eat()
            return (op, a, self.add())
        return a

    def add(self):
        a = self.mul()
        while self.peek() in ("+", "-"):
            op = self.eat()
            a = (op, a, self.mul())
        return a

    def mul(self):
        a = self.unary()
        while self.peek() in ("*", "/"):
            op = self.eat()
            a = (op, a, self.unary())
        return a

    def unary(self):
        if self.peek() == "-":
            self.eat()
            return ("neg", self.unary())
        return self.atom()

    def atom(self):
        tok = self.eat()
        if tok == "(":
            e = self.expr()
            self.eat(")")
            return e
        if tok in ("true", "false"):
            return ("bool", tok == "true")
        if re.match(r"\d", tok):
            return ("num", Fraction(tok))
        if re.match(r"[A-Za-z_]", tok):
            return ("var", tok)
        raise Refused("unexpected token %r in an expression" % tok)


def const_value(e, consts):
    """The value of a constant expression (a Fraction or a bool), or None if it mentions a variable."""
    k = e[0]
    if k == "num":
        return e[1]
    if k == "bool":
        return e[1]
    if k == "var":
        return consts.get(e[1])
    if k == "neg":
        v = const_value(e[1], consts)
        return None if v is None else -v
    if k == "not":
        v = const_value(e[1], consts)
        return None if v is None else (not v)
    a, b = const_value(e[1], consts), const_value(e[2], consts)
    if a is None or b is None:
        return None
    return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "/": lambda: Fraction(a) / b,
            "=": lambda: a == b, "!=": lambda: a != b, "<": lambda: a < b, "<=": lambda: a <= b,
            ">": lambda: a > b, ">=": lambda: a >= b, "&": lambda: a and b, "|": lambda: a or b}[k]()


# ---------------------------------------------------------------- models

def parse_model(text):
    p = Parser(tokens(text))
    kind = p.eat()
    if kind not in ("dtmc", "mdp"):
        raise Refused("model type %r (only dtmc and mdp)" % kind)
    consts, variables, commands, goal = {}, [], [], None
    while p.peek() is not None:
        tok = p.peek()
        if tok == "const":
            p.eat()
            if p.peek() in ("int", "double", "bool"):
                p.eat()
            name = p.eat()
            p.eat("=")
            v = const_value(p.expr(), consts)
            if v is None:
                raise Refused("constant %s is not a constant expression" % name)
            consts[name] = v
            p.eat(";")
        elif tok == "module":
            p.eat()
            p.eat()  # module name
            while p.peek() != "endmodule":
                if p.peek() == "[":
                    p.eat("[")
                    if p.peek() != "]":
                        raise Refused("a labelled command [%s] (synchronisation is not read)" % p.peek())
                    p.eat("]")
                    guard = p.expr()
                    p.eat("->")
                    branches = []
                    while True:
                        if p.peek(1) == ":" or (p.peek() == "(" and _prob_ahead(p)):
                            prob = p.expr()
                            p.eat(":")
                        else:
                            prob = ("num", Fraction(1))
                        upd = {}
                        while True:
                            if p.peek() == "true":
                                p.eat()
                                break
                            p.eat("(")
                            lhs = p.eat()
                            if not lhs.endswith("'"):
                                raise Refused("update of %r is not a primed variable" % lhs)
                            p.eat("=")
                            upd[lhs[:-1]] = p.expr()
                            p.eat(")")
                            if p.peek() == "&":
                                p.eat()
                                continue
                            break
                        branches.append((prob, upd))
                        if p.peek() == "+":
                            p.eat()
                            continue
                        break
                    p.eat(";")
                    commands.append((guard, branches))
                else:
                    name = p.eat()
                    p.eat(":")
                    if p.peek() == "bool":
                        p.eat()
                        lo, hi, isbool = 0, 1, True
                    else:
                        p.eat("[")
                        lo = const_value(p.expr(), consts)
                        p.eat("..")
                        hi = const_value(p.expr(), consts)
                        p.eat("]")
                        isbool = False
                    init = Fraction(lo) if not isbool else Fraction(0)
                    if p.peek() == "init":
                        p.eat()
                        v = const_value(p.expr(), consts)
                        init = Fraction(int(v)) if isinstance(v, bool) else Fraction(v)
                    p.eat(";")
                    variables.append((name, int(lo), int(hi), isbool, int(init)))
            p.eat("endmodule")
        elif tok == "label":
            p.eat()
            p.eat('"')
            name = p.eat()
            p.eat('"')
            p.eat("=")
            e = p.expr()
            p.eat(";")
            if name == "goal":
                goal = e
        else:
            raise Refused("unsupported declaration %r" % tok)
    if goal is None:
        raise Refused('no label "goal"')
    return kind, consts, variables, commands, goal


def _prob_ahead(p):
    """Whether a parenthesised expression at the cursor is followed by ':' (a probability)."""
    depth, j = 0, p.i
    while j < len(p.t):
        if p.t[j] == "(":
            depth += 1
        elif p.t[j] == ")":
            depth -= 1
            if depth == 0:
                return j + 1 < len(p.t) and p.t[j + 1] == ":"
        j += 1
    return False


# ---------------------------------------------------------------- printing

def real(q):
    q = Fraction(q)
    d = q.denominator
    while d % 2 == 0:
        d //= 2
    while d % 5 == 0:
        d //= 5
    if d == 1:
        s = Decimal(q.numerator) / Decimal(q.denominator)
        txt = format(s.normalize(), "f")
        return txt if "." in txt else txt + ".0"
    return "(%d.0 / %d.0)" % (q.numerator, q.denominator)


def term(e, consts, bools):
    """An integer-valued state expression in .qhes syntax."""
    k = e[0]
    v = const_value(e, consts)
    if v is not None and not isinstance(v, bool):
        if Fraction(v).denominator != 1:
            raise Refused("a non-integer constant %s in a state expression" % v)
        n = int(v)
        return str(n) if n >= 0 else "(- %d)" % (-n)
    if k == "var":
        return e[1]
    if k in ("+", "-", "*"):
        return "(%s %s %s)" % (term(e[1], consts, bools), k, term(e[2], consts, bools))
    if k == "neg":
        return "(- %s)" % term(e[1], consts, bools)
    if k == "bool":
        return "1" if e[1] else "0"
    raise Refused("a state expression %r outside the subset" % (e,))


def formula(e, consts, bools):
    k = e[0]
    v = const_value(e, consts)
    if isinstance(v, bool):
        return "true" if v else "false"
    if k == "var" and e[1] in bools:
        return "(%s = 1)" % e[1]
    if k == "not":
        return "(not %s)" % formula(e[1], consts, bools)
    if k in ("&", "|"):
        return "(%s %s %s)" % (formula(e[1], consts, bools), "and" if k == "&" else "or",
                               formula(e[2], consts, bools))
    if k in ("=", "!=", "<", "<=", ">", ">="):
        return "(%s %s %s)" % (term(e[1], consts, bools), k, term(e[2], consts, bools))
    raise Refused("a guard %r outside the subset" % (e,))


def eval_state(e, consts, env):
    v = const_value(e, dict(consts, **env))
    return v


def qhes(kind, consts, variables, commands, goal, lam, header):
    names = [v[0] for v in variables]
    bools = {v[0] for v in variables if v[3]}
    params = " ".join("(%s : int)" % n for n in names)
    dom = ", ".join("%d <= %s, %s <= %d" % (lo, n, n, hi) for (n, lo, hi, _, _) in variables)

    def call(upd):
        return "P " + " ".join(term(upd.get(n, ("var", n)), consts, bools) for n in names)

    def command(guard, branches):
        probs = []
        for prob, _ in branches:
            q = const_value(prob, consts)
            if q is None or isinstance(q, bool):
                raise Refused("a state-dependent probability (only constants are read)")
            probs.append(Fraction(q))
        if sum(probs) != 1:
            raise Refused("probabilities summing to %s, not 1" % sum(probs))
        if len(branches) == 1:
            body = call(branches[0][1])
        else:
            acc, parts = Fraction(0), []
            for (q, (_, upd)) in zip(probs[:-1], branches[:-1]):
                acc += q
                parts.append("if u <= %s then %s else " % (real(acc), call(upd)))
            body = "(rnd u in [0.0, 1.0]. " + "".join(parts) + call(branches[-1][1]) + ")"
        return formula(guard, consts, bools), body

    cmds = [command(g, b) for (g, b) in commands]
    if kind == "dtmc":
        rest = "0.0"
        for g, b in reversed(cmds):
            rest = "(if %s then %s else %s)" % (g, b, rest)
    else:
        alts = ["(if %s then %s else 0.0)" % (g, b) for (g, b) in cmds]
        rest = alts[0] if len(alts) == 1 else "(max %s)" % " ".join(alts)
    body = "if %s then 1.0 else %s" % (formula(goal, consts, bools), rest)
    init = " ".join(str(v[4]) for v in variables)
    return "%s\nP %s <= %s\ns.t.\nP %s : real requires %s =mu\n  %s;\n" % (header, init, real(Fraction(lam)),
                                                                     params, dom, body)


def guards_disjoint(consts, variables, commands, limit=200000):
    """None when the state space is too large to enumerate, else whether no two guards overlap."""
    size = 1
    for (_, lo, hi, _, _) in variables:
        size *= hi - lo + 1
    if size > limit:
        return None
    import itertools
    names = [v[0] for v in variables]
    for point in itertools.product(*[range(lo, hi + 1) for (_, lo, hi, _, _) in variables]):
        env = {n: (Fraction(x) if n not in {v[0] for v in variables if v[3]} else bool(x))
               for n, x in zip(names, point)}
        enabled = sum(1 for (g, _) in commands if eval_state(g, consts, env))
        if enabled > 1:
            return False
    return True


# ---------------------------------------------------------------- exact values

def value_of(model_name, consts, commands):
    """The probability of reaching "goal" from the initial state, exactly or to 80 digits, per family.

    chain (c : [0..N], one command c < N: p to the goal, 1 - p to c + 1): 1 - (1 - p)^N.
    double_chain (c, f, g; with f false: a to f := true at the same c, b to the goal, the rest to c + 1;
      with f true: p2 to the goal, the rest to c + 1): V1(c) = 1 - (1 - p2)^(N - c) and
      V0(c) = a V1(c) + b + (1 - a - b) V0(c + 1), V0(N) = 0, computed backwards.
    zero_conf (start, established_ip, cur_probe : [0..n]; from start: 1/2 to the goal, 1/2 to probing;
      each probe restarts with probability r and otherwise advances, the n-th probe stops): with
      q = 1 - (1 - r)^n the probability of restarting before the last probe, P = 1/2 + 1/2 q P, so
      P = 1 / (2 - q).  For n = 10^9, r = 10^-9 this is about 0.7311, not PrIC3's printed "~0.55";
      the verdicts at its thresholds 0.9, 0.75, 0.52, 0.45 are the same either way.
    brp (sent, failed, cur_package; acyclic): an exact recursion over the states with Fractions.
    """
    D = lambda q: Decimal(Fraction(q).numerator) / Decimal(Fraction(q).denominator)
    probs = [[const_value(pr, consts) for (pr, _) in b] for (_, b) in commands]
    if model_name.startswith("chain"):
        N = int(consts["N"])
        p = D(probs[0][0])
        return 1 - (1 - p) ** N
    if model_name.startswith("double_chain"):
        N = int(consts["N"])
        a, b = D(probs[0][0]), D(probs[0][1])
        p2 = D(probs[1][0])
        v0 = Decimal(0)
        one_minus = 1 - p2
        pw = Decimal(1)  # (1 - p2)^(N - c), built up from c = N
        for c in range(N - 1, -1, -1):
            pw *= one_minus
            v1 = 1 - pw
            v0 = a * v1 + b + (1 - a - b) * v0
        return v0
    if model_name.startswith("zero_conf"):
        n = int(consts["num_probes"])
        r = D(1 - Fraction(probs[1][0]))
        q = 1 - (1 - r) ** n
        return 1 / (2 - q)
    if model_name.startswith("brp"):
        maxx, to_send, size = int(consts["maxx"]), int(consts["to_send"]), int(consts["package_size"])
        memo = {}
        sys.setrecursionlimit(100000)

        def v(sent, failed, cur):
            if failed == maxx:
                return Fraction(1)
            key = (sent, failed, cur)
            if key in memo:
                return memo[key]
            if cur == size and sent < to_send:
                r = v(sent + 1, 0, 0)
            elif cur < size and sent < to_send:
                r = Fraction(1, 5) * v(sent, failed + 1, cur) + Fraction(4, 5) * v(sent, failed, cur + 1)
            else:
                r = Fraction(0)
            memo[key] = r
            return r
        return D(v(0, 0, 0))
    raise Refused("no exact value for %s" % model_name)


# ---------------------------------------------------------------- main

def main():
    if not os.path.isdir(SRC):
        sys.exit("run script/fetch_benchmarks.sh pric3-cav20 first (no %s)" % SRC)
    os.makedirs(DST, exist_ok=True)
    rows = []
    for fname, size, pr_printed, lams in INSTANCES:
        text = open(os.path.join(SRC, fname)).read()
        kind, consts, variables, commands, goal = parse_model(text)
        model = fname[:-3]
        value = value_of(model, consts, commands)
        disjoint = guards_disjoint(consts, variables, commands) if kind == "dtmc" else True
        if disjoint is False:
            raise Refused("%s: overlapping DTMC guards (PRISM would choose uniformly)" % fname)
        for lam in lams:
            verdict = "valid" if value <= Decimal(lam) else "invalid"
            out = "%s_lambda_%s_%s.qhes" % (model, lam.replace(".", "_"), verdict)
            header = ("/* PrIC3 (Batz, Junges, Kaminski, Katoen, Matheja and Schroer, CAV 2020), Table 1:\n"
                      "   %s of moves-rwth/PrIC3 at %s (Benchmarks_CAV/), |S| = %s as printed,\n"
                      "   threshold lambda = %s.  Probability of reaching \"goal\": %s (computed exactly; printed %s),\n"
                      "   so P(init) <= %s is %s.  Generated by script/gen_pric3_qhes.py; guards %s. */"
                      % (fname, COMMIT[:10], size, lam, format(value, ".12g"), pr_printed, lam, verdict,
                         "checked disjoint" if disjoint else "not enumerated (state space too large)"))
            with open(os.path.join(DST, out), "w") as f:
                f.write(qhes(kind, consts, variables, commands, goal, lam, header))
            rows.append((out, fname, lam, format(value, ".12g"), pr_printed, verdict))
    with open(os.path.join(DST, "MANIFEST.tsv"), "w") as f:
        f.write("file\tmodel\tlambda\tvalue\tprinted\texpected\n")
        for r in rows:
            f.write("\t".join(r) + "\n")
    print("%d instances written to %s" % (len(rows), DST))


if __name__ == "__main__":
    try:
        main()
    except Refused as e:
        sys.exit("refused: %s" % e)
