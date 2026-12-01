#!/usr/bin/env python3
"""Compare the QFL printed for a .pgcl (main.exe -c printer.json -p pgcl) with the QFL printed for its .qhes sources
(-p qfl, same printer), component by component: a print of several queries is split into one problem per query
(`components`; several queries of one system are each paired with the equations they reach, an exact restriction, and
the vector form is split per index).

Normalisation, stated: (1) equations that are not recursive and apply no function are inlined and dropped (the
pGCL frontend gives the post-expectation an equation of its own), and a least fixpoint F(xs) =mu F(xs) is replaced by
its value 0 on both sides (a divergence: the .pgcl writes `while (true) { skip }`, a .qhes writes 0 or such an
equation); (2) function names are matched by a bijection
between functions of equal arity and fixpoint kind, tried exhaustively; argument names by position; (3) two bodies are
equal when Z3 proves them equal for all real arguments, the matched functions uninterpreted -- so arithmetic normal
form, constant folding and summand order do not count; (4) queries are equal when they apply matched functions to
numerically equal arguments with the same comparison and bound; (5) when the pGCL
functions have more arguments than the source's, the extra positions (a loop flag) are fixed at the constants the query
gives them and the guards that become constant resolved (specialize); (6)-(10) are `normalise`'s (a literal
guard resolved, a `Y =nu Y` sink read as 1 and reported, unread arguments dropped, aliases and the query's one-application
function inlined, equations off every cycle inlined).  With --int-states (a source written over `real` arguments
for a program whose variables are `int`): both sides' arguments are compared at integer values only, after the
source's applications are shown to map integer arguments to integer arguments (syntactically: + - * of integral
literals and parameters), and (11) when no matching succeeds, the pGCL side's applications of another function whose
body resolves to a closed value under the surrounding guards (a loop that exits into the next loop at a state where
that loop exits at once) are unfolded, which preserves the least solution.  Functions keep their sorts (`int` or `real`), `unif r. e` is
compared as an uninterpreted functional of the lambda, and a quantified query is compared under a sort-respecting
matching of its variables.  When all that finds no match, the comparison is retried after three exact rewrites on both
sides (`compare_rewritten`; each function's docstring states its theorem): (12) an equation that does not apply itself
substituted into the equations of its own block that apply it, and dropped (Bekic's lemma; refused across blocks of
different fixpoint kinds), (13) the largest set of least-fixpoint equations of one block whose bodies are 0 when they
are read as 0, replaced by 0, and (14) the query unfolded once through the functions only it applies, its guards
decided under the precondition and a guard lifted into the precondition where the dropped branch meets the bound;
after (14) queries are compared by value, never as truth values.  The verdict names each rewrite that acted, and on
which side.  script/prob_bounds_render_fixtures/ holds pairs each rewrite could wrongly equate.  Anything else is
reported as a residual.

Usage: prob_bounds_render.py [--int-states] PRINTED_DIR PAIRS_FILE (run by script/check_prob_bounds_render.sh)  -> one line per pair: identical modulo normalisation [and flag specialisation]
/ differs: <residual> / unparsed: <reason>, then COMPARED <n> and MISMATCHED <m>; the exit status is 1 when m > 0.
"""
import itertools, re, sys
from fractions import Fraction
import z3

TOK = re.compile(r"\s*(=>|/\\|\\/|>=|<=|!=|->|[()+\-*/<>=:.!]|#?[A-Za-z_][A-Za-z_0-9']*|@\d+|\d+(?:\.\d+)?(?:e-?\d+)?)")


def tokens(s):
    out, i = [], 0
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            if s[i:].strip() == "":
                break
            raise ValueError("cannot tokenise: " + s[i:i + 40])
        out.append(m.group(1)); i = m.end()
    return out


class P:
    def __init__(self, toks, funcs):
        # funcs: name -> arity
        self.t, self.i, self.funcs = toks, 0, funcs

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def eat(self, x=None):
        tok = self.t[self.i]
        if x is not None and tok != x:
            raise ValueError(f"expected {x} got {tok} at {self.t[self.i-3:self.i+3]}")
        self.i += 1
        return tok

    # precedence: \/ < /\ < => ; comparisons ; + - ; * /
    def expr(self):
        return self.disj()

    def disj(self):
        e = self.conj()
        while self.peek() == "\\/":
            self.eat(); e = ("or", e, self.conj())
        return e

    def conj(self):
        e = self.imp()
        while self.peek() == "/\\":
            self.eat(); e = ("and", e, self.imp())
        return e

    def imp(self):
        e = self.cmp()
        if self.peek() == "=>":
            self.eat(); e = ("or", ("not", e), self.imp())
        return e

    def cmp(self):
        e = self.add()
        if self.peek() in (">=", "<=", ">", "<", "=", "!="):
            op = self.eat(); e = (op, e, self.add())
        return e

    def add(self):
        e = self.mul()
        while self.peek() in ("+", "-"):
            op = self.eat(); e = (op, e, self.mul())
        return e

    def mul(self):
        e = self.atom()
        while self.peek() in ("*", "/"):
            op = self.eat(); e = (op, e, self.atom())
        return e

    def unif(self):
        """`unif r. e`, the integral of e over r uniform on [0, 1]: ("unif", r, e), r bound in e"""
        self.eat("unif"); r = self.eat(); self.eat(".")
        return ("unif", r, self.expr())

    def atom(self):
        tok = self.peek()
        if tok == "(":
            self.eat()
            nxt = self.peek()
            if nxt == "if":
                self.eat(); c = self.expr(); self.eat("then"); a = self.expr(); self.eat("else"); b = self.expr()
                self.eat(")"); return ("ite", c, a, b)
            if nxt == "-" :
                # unary minus: "(- e)"
                save = self.i; self.eat()
                e = self.expr()
                if self.peek() == ")":
                    self.eat(); return ("neg", e)
                self.i = save
            if nxt in ("min", "max") or (nxt in self.funcs):
                f = self.eat()
                if f in ("min", "max"):
                    # n-ary: `(max a b c)`, as the printer writes a choice among three
                    args = [self.atom()]
                    while self.peek() != ")":
                        args.append(self.atom())
                else:
                    args = [self.atom() for _ in range(self.funcs[f])]
                self.eat(")")
                return (f, args) if f in ("min", "max") else ("app", f, args)
            if nxt in ("not", "!"):
                self.eat(); e = self.expr(); self.eat(")"); return ("not", e)
            if nxt == "unif":
                e = self.unif(); self.eat(")"); return e
            e = self.expr(); self.eat(")"); return e
        if tok == "unif":
            return self.unif()
        if tok in ("not", "!"):
            self.eat(); return ("not", self.atom())
        if tok in ("true", "false"):
            self.eat(); return ("bool", tok == "true")
        if tok in ("min", "max"):
            f = self.eat(); return (f, [self.atom(), self.atom()])
        if tok in self.funcs:
            self.eat()
            return ("app", tok, [self.atom() for _ in range(self.funcs[tok])])
        if re.fullmatch(r"\d+(?:\.\d+)?(?:e-?\d+)?", tok):
            self.eat(); return ("num", tok)
        self.eat(); return ("var", tok)


HEAD = re.compile(r"^(\S+)((?:\s*\([^)]*\))*)\s*:\s*real\s*=(mu|nu)\s*$")


def parse_component(text):
    lines = [l for l in text.split("\n") if not l.startswith("//")]
    text = "\n".join(lines)
    qpart, _, rest = text.partition("\nwhere\n")
    if not rest:
        qpart, _, rest = text.partition("\ns.t.\n")
    eqs_raw = [e.strip() for e in rest.split(";") if e.strip()]
    eqs = []
    for e in eqs_raw:
        head, _, body = e.partition("\n")
        m = HEAD.match(head.strip())
        if not m:
            raise ValueError("bad equation head: " + head)
        name = m.group(1)
        params = re.findall(r"\((\S+)\s*:\s*(\w+)\)", m.group(2))
        eqs.append({"name": name, "params": [p for p, _ in params], "sorts": [s for _, s in params],
                    "kind": m.group(3), "body": body.strip()})
    funcs = {e["name"]: len(e["params"]) for e in eqs}
    for e in eqs:
        e["ast"] = P(tokens(e["body"]), funcs).expr()
    # the block of each equation: a maximal run of consecutive equations of one fixpoint kind, in the printed order
    # (the order of a hierarchical system, the first block outermost); fixed here, so that removing an equation
    # later never merges two blocks for (12) and (13)
    for i, e in enumerate(eqs):
        e["block"] = 0 if i == 0 else eqs[i - 1]["block"] + (e["kind"] != eqs[i - 1]["kind"])
    q = qpart.strip()
    # a distribution query `dist (F args) ensures (p1 : real) ... -> (phi)`: compared as the formula
    # `F args = dist_head /\ phi[pi := cell_i]`, so two queries are equal when they apply the matched function to
    # equal arguments and state the same constraint on the cells in the same order (the i-th parameter is the
    # probability of the cell the equations label `@i`)
    m = re.match(r"dist\s*\((.*?)\)\s*ensures\s*((?:\(\S+\s*:\s*real\)\s*)+)->\s*(.*)$", q, re.S)
    if m:
        head = P(tokens("(" + m.group(1) + ")"), funcs).expr()
        ps = re.findall(r"\((\S+)\s*:\s*real\)", m.group(2))
        phi = P(tokens(m.group(3)), funcs).expr()
        phi = subst(phi, {p: ("var", "cell_%d" % (i + 1)) for i, p in enumerate(ps)})
        qa = ("and", ("=", head, ("var", "dist_head")), phi)
        return {"eqs": eqs, "query": qa, "qvars": [], "qsorts": {}, "pre": None}
    qvars, qsorts = [], {}
    m = re.match(r"forall\s+((?:\(\S+\s*:\s*\w+\)\s*)+)\.\s*(.*)$", q, re.S)
    if m:
        qs = re.findall(r"\((\S+)\s*:\s*(\w+)\)", m.group(1))
        qvars, qsorts = [v for v, _ in qs], dict(qs)
        q = m.group(2)
    # a precondition `pre => q` is part of the query (P's imp reads it as `not pre or q`); `true =>` is dropped
    qa = P(tokens(q), funcs).expr()
    if qa[0] == "or" and qa[1] == ("not", ("bool", True)):
        qa = qa[2]
    return {"eqs": eqs, "query": qa, "qvars": qvars, "qsorts": qsorts, "pre": None}


def apps(ast, acc):
    if isinstance(ast, tuple):
        if ast[0] == "app":
            acc.add(ast[1])
            for a in ast[2]:
                apps(a, acc)
        else:
            for x in ast[1:]:
                if isinstance(x, list):
                    for y in x:
                        apps(y, acc)
                else:
                    apps(x, acc)
    return acc


def subst(ast, env):
    if not isinstance(ast, tuple):
        return ast
    if ast[0] == "var":
        return env.get(ast[1], ast)
    if ast[0] == "num" or ast[0] == "bool":
        return ast
    if ast[0] == "app":
        return ("app", ast[1], [subst(a, env) for a in ast[2]])
    if ast[0] in ("min", "max"):
        return (ast[0], [subst(a, env) for a in ast[1]])
    if ast[0] == "unif":
        # the binder shadows; the printer names every binder apart (unif_r<i>_<j>), so no capture arises
        return ("unif", ast[1], subst(ast[2], {k: v for k, v in env.items() if k != ast[1]}))
    return (ast[0],) + tuple(subst(x, env) for x in ast[1:])


def inline(sysd):
    """a least fixpoint F(xs) = F(xs) becomes the constant 0; then inline non-recursive equations that apply no
    function"""
    for e in sysd["eqs"]:
        a = e["ast"]
        if (e["kind"] == "mu" and isinstance(a, tuple) and a[0] == "app" and a[1] == e["name"]
                and list(a[2]) == [("var", p) for p in e["params"]]):
            e["ast"] = ("num", "0")
    eqs = {e["name"]: e for e in sysd["eqs"]}
    # the function the query applies is never inlined: inlining it would turn the comparison of its equation into
    # a comparison of two closed truth values (a negative control, min swapped for max, passed that way)
    heads = apps(sysd["query"], set())
    changed = True
    while changed:
        changed = False
        for n, e in list(eqs.items()):
            if n not in heads and not apps(e["ast"], set()):
                del eqs[n]; changed = True

                def rep(ast):
                    if not isinstance(ast, tuple):
                        return ast
                    if ast[0] == "app" and ast[1] == n:
                        return subst(e["ast"], {p: rep(a) for p, a in zip(e["params"], ast[2])})
                    if ast[0] == "app":
                        return ("app", ast[1], [rep(a) for a in ast[2]])
                    if ast[0] in ("min", "max"):
                        return (ast[0], [rep(a) for a in ast[1]])
                    if ast[0] in ("var", "num", "bool"):
                        return ast
                    return (ast[0],) + tuple(rep(x) for x in ast[1:])
                for o in eqs.values():
                    o["ast"] = rep(o["ast"])
                sysd["query"] = rep(sysd["query"])
                break
    sysd["eqs"] = list(eqs.values())
    return sysd


INTEGRAL = z3.Function("integral", z3.ArraySort(z3.RealSort(), z3.RealSort()), z3.RealSort())


def walk(ast, f):
    """rebuild ast bottom-up, applying f at every node"""
    if not isinstance(ast, tuple):
        return ast
    if ast[0] == "app":
        return f(("app", ast[1], [walk(a, f) for a in ast[2]]))
    if ast[0] in ("min", "max"):
        return f((ast[0], [walk(a, f) for a in ast[1]]))
    if ast[0] in ("var", "num", "bool"):
        return f(ast)
    if ast[0] == "unif":
        return f(("unif", ast[1], walk(ast[2], f)))
    return f((ast[0],) + tuple(walk(x, f) for x in ast[1:]))


def map_all(sysd, f):
    for e in sysd["eqs"]:
        e["ast"] = walk(e["ast"], f)
    sysd["query"] = walk(sysd["query"], f)


def literal_ite(ast):
    if ast[0] == "ite" and ast[1][0] == "bool":
        return ast[2] if ast[1][1] else ast[3]
    return ast


def occurs_live(ast, p, dead):
    """does variable p occur in ast other than as an argument at a dead (function, position)?"""
    if not isinstance(ast, tuple):
        return False
    if ast[0] == "var":
        return ast[1] == p
    if ast[0] in ("num", "bool"):
        return False
    if ast[0] == "app":
        return any(occurs_live(a, p, dead) for j, a in enumerate(ast[2]) if (ast[1], j) not in dead)
    if ast[0] in ("min", "max"):
        return any(occurs_live(a, p, dead) for a in ast[1])
    if ast[0] == "unif":
        return ast[1] != p and occurs_live(ast[2], p, dead)
    return any(occurs_live(x, p, dead) for x in ast[1:])


def normalise(sysd):
    """Normalisations (6)-(10), each preserving the value of every function the query reads:
    (6) `if true then a else b` is a, `if false ...` b;
    (7) a greatest fixpoint `Y =nu Y` with no arguments (the accepting sink of a termination question) is read as
        the constant 1 and inlined; the result records it (`nu_sink`), since that reading is the termination
        question's (almost-sure reachability of Y is the probability of reaching it being 1), not a theorem about
        every QFL system;
    (8) an argument position that no function reads, except to pass it on in a position that is itself unread, is
        dropped from every function and application (a pGCL program's variables include ones that are assigned
        before they are read, e.g. a sample `s := unif_c(a, b)`); a quantified variable the query then no longer
        mentions is dropped from the quantifier;
    (9) an alias F(xs) = G(xs) is replaced by G everywhere, the query included, and (9') so is, in the query only,
        a function that nothing else applies and whose body is one application G(es);
    (10) an equation on no cycle of the call graph, other than the one the query applies, is inlined.
    Returns sysd."""
    map_all(sysd, literal_ite)
    sinks = {e["name"] for e in sysd["eqs"] if e["kind"] == "nu" and not e["params"] and e["ast"] == ("app", e["name"], [])}
    if sinks:
        sysd["nu_sink"] = True
        sysd["eqs"] = [e for e in sysd["eqs"] if e["name"] not in sinks]
        map_all(sysd, lambda a: ("num", "1.0") if a[0] == "app" and a[1] in sinks else a)
    # (8)
    eqs = {e["name"]: e for e in sysd["eqs"]}
    dead = {(f, i) for f, e in eqs.items() for i in range(len(e["params"]))}
    changed = True
    while changed:
        changed = False
        for f, e in eqs.items():
            for i, p in enumerate(e["params"]):
                if (f, i) in dead and occurs_live(e["ast"], p, dead):
                    dead.discard((f, i)); changed = True
    if dead:
        for f, e in eqs.items():
            keep = [i for i in range(len(e["params"])) if (f, i) not in dead]
            e["params"] = [e["params"][i] for i in keep]
            e["sorts"] = [e["sorts"][i] for i in keep]
        map_all(sysd, lambda a: ("app", a[1], [x for j, x in enumerate(a[2]) if (a[1], j) not in dead])
                if a[0] == "app" else a)
    used = set()
    walk(sysd["query"], lambda a: (used.add(a[1]) if a[0] == "var" else None) or a)
    sysd["qvars"] = [v for v in sysd["qvars"] if v in used]
    inline(sysd)  # dropping arguments can turn an equation into a self-loop F = F, a least fixpoint 0
    # (9)
    changed = True
    while changed:
        changed = False
        for e in sysd["eqs"]:
            a = e["ast"]
            # only when every equation that applies the alias is in the alias's block: the substitution is (12)'s,
            # and across blocks of different kinds it changes the solution (an outer `Y =nu X` read through an inner
            # `X =mu if c then 0 else Y` is the top value below the guard; substituted, `X =mu if c then 0 else X`
            # is 0 there)
            if (a[0] == "app" and a[1] != e["name"] and a[2] == [("var", p) for p in e["params"]]
                    and any(x["name"] == a[1] for x in sysd["eqs"])
                    and all(x.get("block") == e.get("block") for x in sysd["eqs"]
                            if x is not e and e["name"] in apps(x["ast"], set()))):
                n, g = e["name"], a[1]
                sysd["eqs"] = [x for x in sysd["eqs"] if x["name"] != n]
                map_all(sysd, lambda b: ("app", g, b[2]) if b[0] == "app" and b[1] == n else b)
                changed = True
                break
    # (9') the query's function, when its body is one application of another function (the program's initial
    # assignments in front of its first loop), is replaced in the query by that application: a function is still
    # compared, so the query never becomes a closed truth value
    for h in apps(sysd["query"], set()):
        e = next((x for x in sysd["eqs"] if x["name"] == h), None)
        if (e is not None and e["ast"][0] == "app" and e["ast"][1] != h
                and h not in apps(e["ast"], set()) and any(x["name"] == e["ast"][1] for x in sysd["eqs"])
                and sum(1 for x in sysd["eqs"] if h in apps(x["ast"], set())) == 0):
            sysd["query"] = walk(sysd["query"], lambda b, e=e: subst(e["ast"], dict(zip(e["params"], b[2])))
                                 if b[0] == "app" and b[1] == e["name"] else b)
            sysd["eqs"] = [x for x in sysd["eqs"] if x["name"] != h]
    # (10)
    changed = True
    while changed:
        changed = False
        eqs = {e["name"]: e for e in sysd["eqs"]}
        calls = {f: apps(e["ast"], set()) & set(eqs) for f, e in eqs.items()}

        def reach(f):
            seen, todo = set(), list(calls[f])
            while todo:
                g = todo.pop()
                if g not in seen:
                    seen.add(g); todo += list(calls[g])
            return seen
        heads = apps(sysd["query"], set())
        for n, e in eqs.items():
            if n in heads or n in reach(n):
                continue

            def rep(b, n=n, e=e):
                if b[0] == "app" and b[1] == n:
                    return subst(e["ast"], dict(zip(e["params"], b[2])))
                return b
            sysd["eqs"] = [x for x in sysd["eqs"] if x["name"] != n]
            map_all(sysd, rep)
            changed = True
            break
    map_all(sysd, literal_ite)
    return sysd


def to_z3(ast, env, fdecl):
    k = ast[0]
    if k == "num":
        # the printer writes an int-sorted literal without a point (`0`, `(- 1)`) and a real one with it (`1.0`)
        return z3.IntVal(ast[1]) if re.fullmatch(r"\d+", ast[1]) else z3.RealVal(ast[1])
    if k == "unif":
        # `unif r. e` is the integral of e over r in [0, 1]: an uninterpreted functional of the lambda, so two
        # integrals are equal when Z3 shows their bodies equal (by congruence; unequal bodies give no proof)
        r = z3.Real("bound_%d" % len(env))
        return INTEGRAL(z3.Lambda([r], to_z3(ast[2], {**env, ast[1]: r}, fdecl)))
    if k == "bool":
        return z3.BoolVal(ast[1])
    if k == "var":
        if ast[1] not in env:
            env[ast[1]] = z3.Real("free_" + ast[1])
        return env[ast[1]]
    if k == "app":
        return fdecl[ast[1]](*[to_z3(a, env, fdecl) for a in ast[2]]) if ast[2] else fdecl[ast[1]]
    if k in ("min", "max"):
        xs = [to_z3(x, env, fdecl) for x in ast[1]]
        acc = xs[0]
        for b in xs[1:]:
            acc = z3.If(acc <= b, acc, b) if k == "min" else z3.If(acc >= b, acc, b)
        return acc
    if k == "neg":
        return -to_z3(ast[1], env, fdecl)
    if k == "not":
        return z3.Not(to_z3(ast[1], env, fdecl))
    if k == "ite":
        return z3.If(to_z3(ast[1], env, fdecl), to_z3(ast[2], env, fdecl), to_z3(ast[3], env, fdecl))
    a, b = to_z3(ast[1], env, fdecl), to_z3(ast[2], env, fdecl)
    return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "/": lambda: a / b, ">=": lambda: a >= b,
            "<=": lambda: a <= b, ">": lambda: a > b, "<": lambda: a < b, "=": lambda: a == b, "!=": lambda: a != b,
            "and": lambda: z3.And(a, b), "or": lambda: z3.Or(a, b)}[k]()


def equal(a, b, assume=()):
    s = z3.Solver(); s.set("timeout", 10000)
    s.add(*assume)
    s.add(a != b) if not z3.is_bool(a) else s.add(z3.Xor(a, b))
    return s.check() == z3.unsat


# --int-states: compare on integer states.  A pGCL program's `int` variables become `int` arguments, while a .qhes
# written by hand over `real` arguments asks the same question at its integer query point exactly when every body
# agrees with the program's at every integer argument and every application maps integer arguments to integer
# arguments (then the least fixpoints agree on the integer lattice, the only states the query reaches).  Under the
# option both sides' arguments are read as reals constrained integral, and that closure is proved of the source.
INT_STATES = False
UNFOLDING = False


def integral(ast, params):
    """ast is integer-valued whenever the parameters are: built from them and integral literals by + - * and
    negation (a syntactic sufficient condition; Z3 answers unknown to IsInt(2 x) over the reals)"""
    k = ast[0]
    if k == "var":
        return ast[1] in params
    if k == "num":
        return Fraction(ast[1]).denominator == 1
    if k == "neg":
        return integral(ast[1], params)
    if k in ("+", "-", "*"):
        return integral(ast[1], params) and integral(ast[2], params)
    if k == "/":
        c = as_const(ast)
        return c is not None and Fraction(c).denominator == 1
    return False


def app_args(ast, acc):
    """every argument of every application in ast"""
    if isinstance(ast, tuple):
        if ast[0] == "app":
            acc.extend(ast[2])
        for x in (ast[2] if ast[0] == "app" else ast[1] if ast[0] in ("min", "max") else ast[1:]):
            app_args(x, acc)
    return acc


def decided(cond_ast):
    """True/False when the condition holds at every / no real valuation of its variables, else None"""
    c = to_z3(cond_ast, {}, {})
    for want, test in ((True, z3.Not(c)), (False, c)):
        s = z3.Solver(); s.set("timeout", 5000); s.add(test)
        if s.check() == z3.unsat:
            return want
    return None


def unfold_exits(sysd):
    """(11), --int-states only: an application G(args) of another function, under a path condition C (the guards of
    the ites around it), is replaced by G's body at args when that body, its guards decided under C, applies no
    function.  Unfolding an equation preserves the least solution, so the system means what it meant.  It is the
    shape of a loop whose exit branch continues into the next loop at a state where that loop exits at once: the
    pGCL frontend writes `else G x`, a hand-written source the exit value itself."""
    eqs = {e["name"]: e for e in sysd["eqs"]}

    def implied(cs, g):
        sv = z3.Solver(); sv.set("timeout", 5000); sv.add(*cs); sv.add(z3.Not(g))
        return sv.check() == z3.unsat

    def resolve(ast, cs, env):
        """ast with every ite whose guard cs decides replaced by its branch; None when an application remains"""
        if not isinstance(ast, tuple):
            return ast
        if ast[0] == "app":
            return None
        if ast[0] == "ite":
            g = to_z3(ast[1], env, {})
            if implied(cs, g):
                return resolve(ast[2], cs, env)
            if implied(cs, z3.Not(g)):
                return resolve(ast[3], cs, env)
        if ast[0] in ("num", "bool", "var"):
            return ast
        if ast[0] in ("min", "max", "unif"):
            return None if apps(ast, set()) else ast
        parts = [resolve(x, cs, env) for x in ast[1:]]
        return None if any(x is None for x in parts) else (ast[0],) + tuple(parts)

    def walk_(e, env, base, ast, cs):
        if not isinstance(ast, tuple):
            return ast
        if ast[0] == "ite":
            g = to_z3(ast[1], dict(env), {})
            return ("ite", ast[1], walk_(e, env, base, ast[2], cs + [g]), walk_(e, env, base, ast[3], cs + [z3.Not(g)]))
        if ast[0] == "app" and ast[1] != e["name"] and ast[1] in eqs:
            h = eqs[ast[1]]
            r = resolve(subst(h["ast"], dict(zip(h["params"], ast[2]))), base + cs, dict(env))
            return ast if r is None else r
        if ast[0] in ("num", "bool", "var", "min", "max", "unif", "app"):
            return ast
        return (ast[0],) + tuple(walk_(e, env, base, x, cs) for x in ast[1:])

    # a chain of loops unfolds one exit per pass
    for _ in range(len(sysd["eqs"])):
        for e in sysd["eqs"]:
            env = {p: z3.Real("u_" + p) for p in e["params"]}
            e["ast"] = walk_(e, env, [z3.IsInt(v) for v in env.values()], e["ast"], [])
    return sysd


def as_const(ast):
    try:
        v = z3.simplify(to_z3(ast, {}, {}))
    except Exception:
        return None
    if z3.is_int_value(v):
        return str(v)
    if z3.is_rational_value(v):
        # keep a real constant real: to_z3 reads a literal without a point as an int
        return str(v) if "/" in str(v) or "." in str(v) else str(v) + ".0"
    return None


def specialize(sysd, positions, by_name=None):
    """Normalisation (5): the argument positions `positions` (of every function of the pGCL system) are fixed at
    the constants the query gives them -- the loop flags a pGCL loop needs and a .qhes equation has not.  Each
    application whose flag arguments are constants becomes a function of the remaining arguments, its body the
    original one with the flags substituted and every guard that became constant resolved.  Fails (None) when a flag
    argument is not a constant somewhere it is needed.  With `by_name` (a set of parameter names), each function's
    positions are instead those of its parameters with one of these names (a hand-written source keeps one name for
    one program variable, at different positions in different functions)."""
    eqs = {e["name"]: e for e in sysd["eqs"]}
    pos = (lambda f: [i for i, x in enumerate(eqs[f]["params"]) if x in by_name]) if by_name is not None \
        else (lambda f: positions)
    out, todo = {}, []

    def key(f, consts):
        return f + "@" + ",".join(consts)

    def rw(ast):
        if not isinstance(ast, tuple):
            return ast
        if ast[0] == "app":
            f, args = ast[1], [rw(a) for a in ast[2]]
            ps = [p for p in pos(f) if p < len(args)]
            consts = [as_const(args[p]) for p in ps]
            if any(c is None for c in consts):
                raise ValueError(f"flag argument of {f} is not a constant")
            k = key(f, consts)
            if k not in out and (f, tuple(consts)) not in todo:
                todo.append((f, tuple(consts)))
            return ("app", k, [a for i, a in enumerate(args) if i not in ps])
        if ast[0] == "ite":
            c = rw(ast[1]); d = decided(c)
            if d is True:
                return rw(ast[2])
            if d is False:
                return rw(ast[3])
            return ("ite", c, rw(ast[2]), rw(ast[3]))
        if ast[0] in ("min", "max"):
            return (ast[0], [rw(a) for a in ast[1]])
        if ast[0] in ("var", "num", "bool"):
            return ast
        return (ast[0],) + tuple(rw(x) for x in ast[1:])
    try:
        q = rw(sysd["query"])
        while todo:
            # a position that is not a flag (a counter) yields a new constant at every step: give up after 20
            if len(out) > 20:
                return None
            f, consts = todo.pop()
            e = eqs[f]
            ps = [p for p in pos(f) if p < len(e["params"])]
            env = {e["params"][p]: ("num", c) for p, c in zip(ps, consts)}
            k = key(f, list(consts))
            out[k] = {"name": k, "params": [x for i, x in enumerate(e["params"]) if i not in ps],
                      "sorts": [x for i, x in enumerate(e["sorts"]) if i not in ps], "kind": e["kind"], "ast": None,
                      "block": e.get("block")}
            out[k]["ast"] = rw(subst(e["ast"], env))
    except ValueError:
        return None
    return {"eqs": list(out.values()), "query": q, "qvars": sysd["qvars"], "qsorts": sysd["qsorts"], "pre": None,
            "unfolded": sysd.get("unfolded")}


# (12)-(14): exact rewrites tried only when the comparison above has found no match (`compare_rewritten`), on both
# sides alike, so every pair that matched before still matches by the same route.  Each preserves the value of every
# function the query reads (and the query's truth value with it); each is stated with its theorem.  The value lattice
# is the QFL one: functions from arguments to the nonnegative reals extended by infinity, ordered pointwise, with
# least element 0, and every body monotone in the functions it applies (the bound checker's own premise).


def binders(ast, acc):
    """the variables bound by `unif` in ast"""
    if isinstance(ast, tuple):
        if ast[0] == "unif":
            acc.add(ast[1])
        for x in (ast[2] if ast[0] == "app" else ast[1] if ast[0] in ("min", "max") else ast[1:]):
            binders(x, acc)
    return acc


def free_vars(ast, acc, bound=frozenset()):
    if isinstance(ast, tuple):
        if ast[0] == "var":
            if ast[1] not in bound:
                acc.add(ast[1])
            return acc
        if ast[0] in ("num", "bool"):
            return acc
        if ast[0] == "unif":
            return free_vars(ast[2], acc, bound | {ast[1]})
        for x in (ast[2] if ast[0] == "app" else ast[1] if ast[0] in ("min", "max") else ast[1:]):
            free_vars(x, acc, bound)
    return acc


def bekic_substitute(sysd):
    """(12) An equation Y = g that is not applied by the query and whose body g does not apply Y is substituted into
    every equation that applies it, and dropped -- only when every such equation is in Y's block (the same fixpoint
    kind, no equation of the other kind between them in the system's order); across blocks it is refused.
    Theorem (Bekic's lemma, in the form used here): let a block's equations be X = f(X, Y), Y = g(X) with Y not among
    g's arguments, every other variable (outer blocks, and inner blocks through their solutions as functions of X and
    Y) a parameter, and no equation outside the block applying Y.  Then (X, Y) is a fixed point of (f, g) iff Y = g(X)
    and X = f(X, g(X)), so the fixed points of the two systems correspond by the projection (X, Y) -> X, which is
    monotone with the monotone inverse X -> (X, g(X)); the least (greatest) fixed points correspond, and the solution
    of every remaining equation is unchanged.  Across blocks the lemma does not apply: Y's value there is a nested
    fixed point of the other kind, and a mu/nu pair substituted would change the least solution into another one.
    Binders are named apart (the printer names every `unif` binder uniquely); a substitution whose arguments mention a
    variable g binds is refused rather than renamed.  Returns the names dropped."""
    used = []
    changed = True
    while changed:
        changed = False
        heads = apps(sysd["query"], set())
        for y in sysd["eqs"]:
            n = y["name"]
            if n in heads or n in apps(y["ast"], set()) or y.get("block") is None:
                continue
            callers = [x for x in sysd["eqs"] if x is not y and n in apps(x["ast"], set())]
            if not callers or any(x.get("block") != y["block"] for x in callers):
                continue
            bs, clash = binders(y["ast"], set()), []

            def rep(b, y=y, bs=bs, clash=clash):
                if b[0] == "app" and b[1] == y["name"]:
                    if any(free_vars(a, set()) & bs for a in b[2]):
                        clash.append(b)
                        return b
                    return subst(y["ast"], dict(zip(y["params"], b[2])))
                return b
            new = [walk(x["ast"], rep) for x in callers]
            if clash:
                continue
            for x, a in zip(callers, new):
                x["ast"] = a
            sysd["eqs"] = [x for x in sysd["eqs"] if x is not y]
            used.append(n); changed = True
            break
    return used


def strip_unif(ast):
    """ast with every `unif r. e` replaced by e, r left free: if e is 0 for every r, so is its integral"""
    return walk(ast, lambda a: a[2] if a[0] == "unif" else a)


def zero_least(sysd):
    """(13) A set S of least-fixpoint equations of one block, each of whose bodies is 0 whenever every application of
    a function of S in it is read as 0 (whatever the arguments, the other functions and the integrals), has the least
    solution 0 on every function of S: those applications are replaced by 0 everywhere and S is dropped.  S is the
    largest such set of the block (start from the whole block, drop an equation whose body is not then shown to be 0,
    repeat).  Theorem: the vectors whose S-components are 0 contain the least element and are closed under the block's
    map (by the hypothesis) and under suprema of chains, so every Kleene iterate, and the least fixed point, lies among
    them (Knaster-Tarski with transfinite iteration).  It generalises (2): F(xs) =mu F(xs) is S = {F}.  A greatest
    fixpoint is never read so (its solution from the top is not 0: `Y =nu Y` is 1, not 0).  Z3 shows a body 0 with
    every other function uninterpreted and each integral's body shown 0 for every value of its binder.  Returns the
    names dropped."""
    fdecl = {e["name"]: (z3.Function("Z_" + e["name"], *([SORT[t] for t in e["sorts"]] + [z3.RealSort()]))
                         if e["params"] else z3.Real("Z_" + e["name"])) for e in sysd["eqs"]}
    zero = set()
    for b in sorted({e["block"] for e in sysd["eqs"] if e["kind"] == "mu" and e.get("block") is not None}):
        S = {e["name"] for e in sysd["eqs"] if e["kind"] == "mu" and e.get("block") == b}
        changed = True
        while changed and S:
            changed = False
            for e in sysd["eqs"]:
                if e["name"] not in S:
                    continue
                body = strip_unif(walk(e["ast"], lambda a, S=S: ("num", "0.0") if a[0] == "app" and a[1] in S else a))
                env = {p: z3.Const("z_" + p, SORT[t]) for p, t in zip(e["params"], e["sorts"])}
                try:
                    ok = equal(z3.ToReal(to_z3(body, env, fdecl)) if z3.is_int(to_z3(body, dict(env), fdecl))
                               else to_z3(body, env, fdecl), z3.RealVal(0))
                except Exception:
                    ok = False
                if not ok:
                    S.discard(e["name"]); changed = True
        zero |= S
    if zero:
        sysd["eqs"] = [e for e in sysd["eqs"] if e["name"] not in zero]
        map_all(sysd, lambda a: ("num", "0.0") if a[0] == "app" and a[1] in zero else a)
    return sorted(zero)


def query_parts(q):
    """a query `pre => lhs op rhs` (or `lhs op rhs`) as (pre, op, lhs, rhs), else None"""
    pre, body = ("bool", True), q
    if q[0] == "or" and q[1][0] == "not":
        pre, body = q[1][1], q[2]
    if body[0] in (">=", "<=", ">", "<", "="):
        return pre, body[0], body[1], body[2]
    return None


def qenv(sysd):
    return {v: z3.Const("free_" + v, SORT[sysd["qsorts"].get(v, "real")]) for v in sysd["qvars"]}


def valid(f):
    s = z3.Solver(); s.set("timeout", 5000); s.add(z3.Not(f))
    return s.check() == z3.unsat


def unfold_query(sysd):
    """(14) Every function H the query applies that no equation applies (H is on no cycle and only the query reads
    it) is unfolded once: H(es) in the query becomes H's body at es, and H is dropped.  Theorem: the solution
    satisfies H = body, so the query's left-hand side has the same value; no other equation reads H.  Then, with the
    query `pre => lhs op rhs`: (a) an `if g` in lhs whose guard pre implies, or whose negation pre implies, is replaced
    by its branch (equal values wherever pre holds, the only arguments the query asks about); (b) the guard lifted
    into the precondition, as the pGCL frontend lifts a program's outer `if`: when lhs is `if g then A else B`, B
    applies no function and pre /\\ not g implies `B op rhs`, the query becomes `pre /\\ g => A op rhs` (and
    symmetrically) -- an equivalence of the query, its dropped branch being one that meets the bound everywhere it
    is asked.  After (14) the queries are compared by value (`query_values_equal`: the same comparison, equal bounds,
    equivalent preconditions, left-hand sides equal wherever the precondition holds), never as two truth values:
    two closed left-hand sides 0.9 and 0.8 both meet 0.5, and a truth-value comparison would call them equal.
    Returns the names unfolded, or None when the query is not of that shape."""
    called = set()
    for e in sysd["eqs"]:
        called |= apps(e["ast"], set())
    eqs = {e["name"]: e for e in sysd["eqs"]}
    unf = sorted(h for h in apps(sysd["query"], set()) if h in eqs and h not in called)
    if not unf or query_parts(sysd["query"]) is None:
        return None
    for h in unf:
        e = eqs[h]
        sysd["query"] = walk(sysd["query"], lambda b, e=e: subst(e["ast"], dict(zip(e["params"], b[2])))
                             if b[0] == "app" and b[1] == e["name"] else b)
    sysd["eqs"] = [e for e in sysd["eqs"] if e["name"] not in unf]
    sysd["unfolded"] = True
    return unf


def settle_query(sysd):
    """(14 a, b) on a query already unfolded; returns the guards lifted into the precondition"""
    parts = query_parts(sysd["query"])
    lifted = []
    if parts is None:
        return lifted
    pre, op, lhs, rhs = parts
    fdecl = {e["name"]: (z3.Function("Q_" + e["name"], *([SORT[t] for t in e["sorts"]] + [z3.RealSort()]))
                         if e["params"] else z3.Real("Q_" + e["name"])) for e in sysd["eqs"]}
    env = qenv(sysd)
    zp = lambda a: to_z3(a, dict(env), fdecl)

    def decide(ast, pz):
        if not isinstance(ast, tuple) or ast[0] != "ite":
            if isinstance(ast, tuple) and ast[0] not in ("var", "num", "bool", "unif"):
                if ast[0] == "app":
                    return ("app", ast[1], [decide(a, pz) for a in ast[2]])
                if ast[0] in ("min", "max"):
                    return (ast[0], [decide(a, pz) for a in ast[1]])
                return (ast[0],) + tuple(decide(x, pz) for x in ast[1:])
            return ast
        g = zp(ast[1])
        if valid(z3.Implies(pz, g)):
            return decide(ast[2], pz)
        if valid(z3.Implies(pz, z3.Not(g))):
            return decide(ast[3], pz)
        return ("ite", ast[1], decide(ast[2], pz), decide(ast[3], pz))
    cmpz = lambda a, b: {">=": a >= b, "<=": a <= b, ">": a > b, "<": a < b, "=": a == b}[op]
    for _ in range(8):
        try:
            lhs = decide(lhs, zp(pre))
        except Exception:
            break
        if lhs[0] != "ite":
            break
        g, A, B = lhs[1], lhs[2], lhs[3]
        if not apps(B, set()) and valid(z3.Implies(z3.And(zp(pre), z3.Not(zp(g))), cmpz(zp(B), zp(rhs)))):
            pre, lhs = ("and", pre, g), A
            lifted.append(g)
        elif not apps(A, set()) and valid(z3.Implies(z3.And(zp(pre), zp(g)), cmpz(zp(A), zp(rhs)))):
            pre, lhs = ("and", pre, ("not", g)), B
            lifted.append(("not", g))
        else:
            break
    sysd["query"] = ("or", ("not", pre), (op, lhs, rhs))
    return lifted


def query_values_equal(qa, qb, enva, envb, fdecl):
    pa, pb = query_parts(qa), query_parts(qb)
    if pa is None or pb is None or pa[1] != pb[1]:
        return False
    prea, preb = to_z3(pa[0], dict(enva), fdecl), to_z3(pb[0], dict(envb), fdecl)
    if not equal(prea, preb):
        return False
    lr = lambda p, env: [to_z3(p[i], dict(env), fdecl) for i in (2, 3)]
    (la, ra), (lb, rb) = lr(pa, enva), lr(pb, envb)
    return equal(ra, rb, [preb]) and equal(la, lb, [preb])


def compare_rewritten(ca, cb):
    """the comparison retried after (12) and (13) on both sides, then after (14) as well; ca, cb the components'
    texts.  Returns (verdict, residual), the verdict naming each rewrite that acted and where."""
    def prep(text, query=False):
        s = normalise(inline(parse_component(text)))
        log = {"12": [], "13": [], "14": [], "14b": []}
        while True:
            z, b = zero_least(s), bekic_substitute(s)
            log["13"] += z; log["12"] += b
            if not z and not b:
                break
            s = normalise(inline(s))
        if query:
            u = unfold_query(s)
            if u is None:
                return None, log
            log["14"] += u
            s = normalise(inline(s))
            log["14b"] += settle_query(s)
        return s, log

    def label(la, lb):
        parts = []
        for k, what in (("12", "substituted within its block"), ("13", "least solution 0"), ("14", "unfolded into the query")):
            for side, lg in (("pGCL", la), ("source", lb)):
                if lg[k]:
                    parts.append(f"({k}) {side}: {', '.join(lg[k])} {what}")
        for side, lg in (("pGCL", la), ("source", lb)):
            if lg["14b"]:
                parts.append(f"(14b) {side}: {len(lg['14b'])} guard(s) lifted into the precondition")
        return "; ".join(parts)
    v, r = "differs", ""
    for query in (False, True):
        sa, la = prep(ca, query)
        sb, lb = prep(cb, query)
        if sa is None or sb is None:
            continue
        if not any(la[k] or lb[k] for k in la):
            continue
        v, r = compare(sa, sb)
        if v.startswith("identical"):
            return (v + " after the exact rewrites (12)-(14)", label(la, lb) + (f"; {r}" if r else ""))
    return v, r


def compare(sa, sb, allow_flags=True):
    """sa: from the .pgcl, sb: from the .qhes; returns (verdict, residual)"""
    fa = {e["name"]: len(e["params"]) for e in sa["eqs"]}
    fb = {e["name"]: len(e["params"]) for e in sb["eqs"]}
    if allow_flags and fa and fb and max(fa.values()) > max(fb.values()):
        extra = max(fa.values()) - max(fb.values())
        for ps in itertools.combinations(range(max(fa.values())), extra):
            sp = specialize(sa, list(ps))
            if sp is None:
                continue
            v, r = compare(normalise(inline(sp)), sb, allow_flags=False)
            if v.startswith("identical"):
                return ("identical modulo normalisation and flag specialisation",
                        f"argument position(s) {list(ps)} fixed at the query's constants")
        return ("differs", f"arities {sorted(fa.values())} against {sorted(fb.values())}, no flag specialisation matches")
    if allow_flags and fa and fb and max(fb.values()) > max(fa.values()):
        # the pGCL frontend specialises every argument position that only ever holds constants (lib/pGCL/reduce.ml),
        # a .qhes source written by hand need not: the same specialisation, applied to the source, is (5) mirrored
        extra = max(fb.values()) - max(fa.values())
        names = sorted({x for e in sb["eqs"] for x in e["params"]})
        for k in range(1, min(extra, 2) + 1):
            for ns in itertools.combinations(names, k):
                sp = specialize(sb, [], by_name=set(ns))
                if sp is None:
                    continue
                v, r = compare(sa, normalise(inline(sp)), allow_flags=False)
                if v.startswith("identical"):
                    return ("identical modulo normalisation and constant specialisation of the source",
                            f"source parameter(s) {list(ns)} fixed at the query's constants")
        return ("differs", f"arities {sorted(fa.values())} against {sorted(fb.values())}, no specialisation of the source matches")
    if len(sa["qvars"]) != len(sb["qvars"]):
        return ("differs", f"the query quantifies {sa['qvars']} / {sb['qvars']} (an argument the source does not have)")
    qmaps = qvar_maps(sa, sb)
    if qmaps is None:
        return ("differs", f"no sort-respecting matching of the quantified {sa['qvars']} / {sb['qvars']}")
    ea, eb = sa["eqs"], sb["eqs"]
    if len(ea) != len(eb):
        return ("differs", f"{len(ea)} equations against {len(eb)} after inlining")
    srt = (lambda t: "real") if INT_STATES else (lambda t: t)
    sig = lambda e: (tuple(srt(t) for t in e["sorts"]), e["kind"])
    if INT_STATES:
        for y in eb:
            for arg in app_args(y["ast"], []):
                if not integral(arg, set(y["params"])):
                    return ("differs", f"an application in {y['name']} may leave the integer states")
    if sorted(map(sig, ea)) != sorted(map(sig, eb)):
        return ("differs", f"arities/kinds {sorted(map(sig, ea))} against {sorted(map(sig, eb))}")
    names_b = [e["name"] for e in eb]
    for perm in candidate_matchings(sa, sb, sig):
        m = {x["name"]: y["name"] for x, y in zip(perm, eb)}
        fdecl = {}
        for y in eb:
            n = len(y["params"])
            fdecl[y["name"]] = z3.Function("F_" + y["name"], *([SORT[srt(t)] for t in y["sorts"]] + [z3.RealSort()])) if n else z3.Real("F_" + y["name"])
        ok = True
        for x, y in zip(perm, eb):
            xs = [z3.Const(f"a{i}", SORT[srt(t)]) for i, t in enumerate(y["sorts"])]
            assume = [z3.IsInt(v) for v in xs] if INT_STATES else []
            envx = dict(zip(x["params"], xs)); envy = dict(zip(y["params"], xs))
            ren = lambda ast: rename(ast, m)
            if not equal(to_z3(ren(x["ast"]), envx, fdecl), to_z3(y["ast"], envy, fdecl), assume):
                ok = False; break
        if not ok:
            continue
        for qm in qmaps:
            enva = {a: z3.Const("q_" + b, SORT[sb["qsorts"][b]]) for a, b in qm.items()}
            envb = {b: z3.Const("q_" + b, SORT[sb["qsorts"][b]]) for b in qm.values()}
            if sa.get("unfolded") or sb.get("unfolded"):
                # (14) made the query read a body: compare values, never only truth values
                if query_values_equal(rename(sa["query"], m), sb["query"], enva, envb, fdecl):
                    return ("identical modulo normalisation", "")
                continue
            qa, qb = to_z3(rename(sa["query"], m), enva, fdecl), to_z3(sb["query"], envb, fdecl)
            if equal(qa, qb):
                return ("identical modulo normalisation", "")
        return ("differs", "equations match but the queries differ")
    global UNFOLDING
    if INT_STATES and not UNFOLDING:
        UNFOLDING = True
        try:
            su = unfold_exits(dict(sa, eqs=[dict(e) for e in sa["eqs"]]))
            v, r = compare(normalise(inline(su)), sb, allow_flags=allow_flags)
        finally:
            UNFOLDING = False
        if v.startswith("identical"):
            return (v + " after unfolding exit branches (11)", r)
    return ("differs", "no matching of functions makes every body equal" + (" (the call-structure matching only: over 8 equations)" if len(ea) > 8 else ""))


SORT = {"real": z3.RealSort(), "int": z3.IntSort()}


def app_seq(ast, acc):
    """the functions ast applies, in pre-order"""
    if isinstance(ast, tuple):
        if ast[0] == "app":
            acc.append(ast[1])
        for x in (ast[2] if ast[0] == "app" else ast[1] if ast[0] in ("min", "max") else ast[1:]):
            app_seq(x, acc)
    return acc


def candidate_matchings(sa, sb, sig):
    """orderings of sa's equations to zip with sb's.  First the one the call structure suggests: the query's
    functions matched in order, then, breadth-first, the functions each matched pair's bodies apply, in pre-order
    (the printer keeps a body's shape, so the k-th application on one side is usually the k-th on the other); then,
    for at most 8 equations, every sort-respecting permutation.  Each candidate is still checked in full by Z3,
    so a wrong hint costs a candidate, never a wrong verdict."""
    ea, eb = sa["eqs"], sb["eqs"]
    ia, ib = {e["name"]: e for e in ea}, {e["name"]: e for e in eb}
    m, todo, ok = {}, list(zip(app_seq(sa["query"], []), app_seq(sb["query"], []))), True
    while todo and ok:
        a, b = todo.pop(0)
        if a not in ia or b not in ib:
            continue
        if a in m:
            ok = m[a] == b; continue
        if b in m.values() or sig(ia[a]) != sig(ib[b]):
            ok = False; continue
        m[a] = b
        sqa, sqb = app_seq(ia[a]["ast"], []), app_seq(ib[b]["ast"], [])
        if len(sqa) != len(sqb):
            # a guard simplified on one side only repeats applications: match the distinct functions instead
            sqa, sqb = list(dict.fromkeys(sqa)), list(dict.fromkeys(sqb))
        if len(sqa) == len(sqb):
            todo += list(zip(sqa, sqb))
    if ok and len(m) == len(ea):
        inv = {b: a for a, b in m.items()}
        yield [ia[inv[y["name"]]] for y in eb]
    if len(ea) <= 8:
        for perm in itertools.permutations(ea):
            if all(sig(x) == sig(y) for x, y in zip(perm, eb)):
                yield perm


def qvar_maps(sa, sb):
    """candidate bijections from the .pgcl query's quantified variables to the .qhes query's, sorts respected:
    by name (a `v_` prefix ignored) when that is one, else every permutation (at most 6 variables)"""
    va, vb = sa["qvars"], sb["qvars"]
    strip = lambda v: v[2:] if v.startswith("v_") else v
    byname = {a: b for a in va for b in vb if strip(a) == strip(b)}
    ok = lambda m: all(sa["qsorts"][a] == sb["qsorts"][b] for a, b in m.items())
    if len(byname) == len(va) and len(set(byname.values())) == len(vb):
        return [byname] if ok(byname) else None
    if len(va) > 6:
        return None
    ms = [dict(zip(va, p)) for p in itertools.permutations(vb)]
    ms = [m for m in ms if ok(m)]
    return ms or None


def rename(ast, m):
    if not isinstance(ast, tuple):
        return ast
    if ast[0] == "app":
        return ("app", m.get(ast[1], ast[1]), [rename(a, m) for a in ast[2]])
    if ast[0] in ("min", "max"):
        return (ast[0], [rename(a, m) for a in ast[1]])
    if ast[0] in ("var", "num", "bool"):
        return ast
    return (ast[0],) + tuple(rename(x, m) for x in ast[1:])


EQ_NAME = re.compile(r"^(\S+)(?:\s*\([^)]*\))*\s*:\s*real\s*=(?:mu|nu)\s*$")


def reachable_system(query, eqs):
    """`query where E` restricted to the equations the query reaches: `eqs` is E as (name, text) pairs in printed
    order, `query` a query's text.  Returns the text `query where E'`, E' the equations whose names are reachable
    from the query's identifiers through the bodies, in E's order.  Theorem (exact): E' is closed under application
    (every function a body of E' applies is in E'), so in the hierarchical system E the solution of E''s functions
    does not depend on the other equations (none of them is applied by E'), and it is the solution of E' alone in
    E's relative order -- two blocks of one fixpoint kind that become adjacent once an unapplied block between them
    is dropped solve as one block, since no equation of either applies the dropped one; the query, applying only
    E''s functions, has the same value.  A parameter or binder spelled like a function only adds that function's
    equation, which can make a comparison differ and never makes one equal."""
    body = dict(eqs)
    seen, todo = set(), [t for t in tokens(query) if t in body]
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        todo += [t for t in tokens(body[f].partition("\n")[2]) if t in body and t not in seen]
    return query + "\nwhere\n" + "\n".join(t + ";" for n, t in eqs if n in seen) + "\n"


def split_vectors(text):
    """the vector form `// n problems: the i-th takes the i-th element of every vector` (the printer's text for
    problems that differ only in equation bodies and the query's bound): the n problems' texts, the i-th with every
    vector `[e1; ...; en]` replaced by its i-th element, as the .qhes reader splits it.  A vector of another length
    than n is a parse failure, never a guess."""
    m = re.match(r"// (\d+) problems: the i-th takes the i-th element of every vector\n", text)
    if not m:
        raise ValueError("a `// n problems` line not of the vector form")
    n = int(m.group(1))
    body = text[m.end():]
    vecs = [v.split(";") for v in re.findall(r"\[([^\[\]]*)\]", body)]
    if not vecs:
        raise ValueError("vector form with no vector")
    if any(len(v) != n for v in vecs):
        raise ValueError(f"vector form of {n} problems with vectors of lengths {sorted({len(v) for v in vecs})}")
    out = []
    for i in range(n):
        it = iter([v[i].strip() for v in vecs])
        out.append(re.sub(r"\[([^\[\]]*)\]", lambda _m: next(it), body))
    return out


def components(text):
    """the problems of a printed .pgcl, one text `query where equations` each, in the order of its queries.  The
    printed shapes (QFL.Qhes.str_of_list): one problem; several problems each with its own `where` after a
    `// component i of n` line (an older print); several queries of one system, each query after a
    `// component i of n` line and every one but the last ended by `;`, then one `where` and the system (the .qhes
    reader gives each query the whole system; each is paired here with the equations it reaches, reachable_system's
    theorem); and the vector form (split_vectors).  A text that fits none of them raises, so that the pair is
    reported unparsed rather than compared on a guess."""
    if re.match(r"// \d+ problems: ", text):
        return split_vectors(text)
    parts = [p for p in re.split(r"^// component \d+ of \d+\n", text, flags=re.M) if p.strip()]
    if len(parts) < 2 or "\nwhere\n" in parts[0] or "\ns.t.\n" in parts[0]:
        return parts
    # several queries of one system: every part but the last is a query ended by `;`, the last a query, `where`
    # and the system
    last_q, sep, system = parts[-1].partition("\nwhere\n")
    if not sep:
        raise ValueError("several queries and no `where`")
    queries = [p.strip() for p in parts[:-1]]
    if not all(q.endswith(";") for q in queries):
        raise ValueError("a query of several not ended by `;`")
    queries = [q[:-1].strip() for q in queries] + [last_q.strip()]
    eqs = []
    for e in (e.strip() for e in system.split(";")):
        if not e:
            continue
        m = EQ_NAME.match(e.partition("\n")[0].strip())
        if not m:
            raise ValueError("bad equation head: " + e.partition("\n")[0])
        eqs.append((m.group(1), e))
    if len(dict(eqs)) != len(eqs):
        raise ValueError("a function with two equations in the shared system")
    return [reachable_system(q, eqs) for q in queries]


def main():
    global INT_STATES
    args = sys.argv[1:]
    if args and args[0] == "--int-states":
        INT_STATES = True; args = args[1:]
    d, pairs = args[0], args[1]
    n = 0
    bad = 0
    for line in open(pairs):
        f = line.split()
        if not f or f[0].startswith("#"):
            continue
        p, qs = f[0], f[1:]
        if not qs:
            print(f"{p}\t-\tno .qhes source (not a rendering)"); continue
        try:
            comps = components(open(f"{d}/{p}.pgcl.qhes").read())
        except ValueError as ex:  # a print of no known shape is reported, never hidden
            print(f"{p}\t*\tunparsed: {str(ex)[:160]}"); bad += 1; continue
        if len(comps) != len(qs):
            print(f"{p}\t*\tdiffers: {len(comps)} queries against {len(qs)} sources"); bad += 1; continue
        for c, q in zip(comps, qs):
            try:
                sa = normalise(inline(parse_component(c)))
                sb = normalise(inline(parse_component(open(f"{d}/{q}.qhes").read())))
                v, r = compare(sa, sb)
                if not v.startswith("identical"):
                    v2, r2 = compare_rewritten(c, open(f"{d}/{q}.qhes").read())
                    if v2.startswith("identical"):
                        v, r = v2, r2
                if v.startswith("identical") and (sa.get("nu_sink") or sb.get("nu_sink")):
                    v += ", the nu sink read as 1"
            except Exception as ex:  # a parse failure is reported, never hidden
                v, r = "unparsed", str(ex)[:160]
            print(f"{p}\t{q}\t{v}" + (f": {r}" if r else "")); n += 1
            bad += 0 if v.startswith("identical") else 1
    print(f"COMPARED {n}")
    print(f"MISMATCHED {bad}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
