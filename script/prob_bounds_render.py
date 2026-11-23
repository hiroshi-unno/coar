#!/usr/bin/env python3
"""Compare the QFL printed for a .pgcl (main.exe -c printer.json -p pgcl) with the QFL printed for its .qhes sources
(-p qfl, same printer), component by component.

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
function inlined, equations off every cycle inlined).  Functions keep their sorts (`int` or `real`), `unif r. e` is
compared as an uninterpreted functional of the lambda, and a quantified query is compared under a sort-respecting
matching of its variables.  Anything else is reported as a residual.

Usage: prob_bounds_render.py PRINTED_DIR PAIRS_FILE (run by script/check_prob_bounds_render.sh)  -> one line per pair: identical modulo normalisation [and flag specialisation]
/ differs: <residual> / unparsed: <reason>, then COMPARED <n> and MISMATCHED <m>; the exit status is 1 when m > 0.
"""
import itertools, re, sys
import z3

TOK = re.compile(r"\s*(=>|/\\|\\/|>=|<=|!=|[()+\-*/<>=:.]|#?[A-Za-z_][A-Za-z_0-9']*|\d+(?:\.\d+)?(?:e-?\d+)?)")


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
                n = 2 if f in ("min", "max") else self.funcs[f]
                args = [self.atom() for _ in range(n)]
                self.eat(")")
                return (f, args) if f in ("min", "max") else ("app", f, args)
            if nxt == "not":
                self.eat(); e = self.expr(); self.eat(")"); return ("not", e)
            if nxt == "unif":
                e = self.unif(); self.eat(")"); return e
            e = self.expr(); self.eat(")"); return e
        if tok == "unif":
            return self.unif()
        if tok == "not":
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
    q = qpart.strip()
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
            if (a[0] == "app" and a[1] != e["name"] and a[2] == [("var", p) for p in e["params"]]
                    and any(x["name"] == a[1] for x in sysd["eqs"])):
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
        a, b = [to_z3(x, env, fdecl) for x in ast[1]]
        return z3.If(a <= b, a, b) if k == "min" else z3.If(a >= b, a, b)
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


def equal(a, b):
    s = z3.Solver(); s.set("timeout", 10000)
    s.add(a != b) if not z3.is_bool(a) else s.add(z3.Xor(a, b))
    return s.check() == z3.unsat


def decided(cond_ast):
    """True/False when the condition holds at every / no real valuation of its variables, else None"""
    c = to_z3(cond_ast, {}, {})
    for want, test in ((True, z3.Not(c)), (False, c)):
        s = z3.Solver(); s.set("timeout", 5000); s.add(test)
        if s.check() == z3.unsat:
            return want
    return None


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
                      "sorts": [x for i, x in enumerate(e["sorts"]) if i not in ps], "kind": e["kind"], "ast": None}
            out[k]["ast"] = rw(subst(e["ast"], env))
    except ValueError:
        return None
    return {"eqs": list(out.values()), "query": q, "qvars": sysd["qvars"], "qsorts": sysd["qsorts"], "pre": None}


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
    sig = lambda e: (tuple(e["sorts"]), e["kind"])
    if sorted(map(sig, ea)) != sorted(map(sig, eb)):
        return ("differs", f"arities/kinds {sorted(map(sig, ea))} against {sorted(map(sig, eb))}")
    names_b = [e["name"] for e in eb]
    for perm in candidate_matchings(sa, sb, sig):
        m = {x["name"]: y["name"] for x, y in zip(perm, eb)}
        fdecl = {}
        for y in eb:
            n = len(y["params"])
            fdecl[y["name"]] = z3.Function("F_" + y["name"], *([SORT[t] for t in y["sorts"]] + [z3.RealSort()])) if n else z3.Real("F_" + y["name"])
        ok = True
        for x, y in zip(perm, eb):
            xs = [z3.Const(f"a{i}", SORT[t]) for i, t in enumerate(y["sorts"])]
            envx = dict(zip(x["params"], xs)); envy = dict(zip(y["params"], xs))
            ren = lambda ast: rename(ast, m)
            if not equal(to_z3(ren(x["ast"]), envx, fdecl), to_z3(y["ast"], envy, fdecl)):
                ok = False; break
        if not ok:
            continue
        for qm in qmaps:
            enva = {a: z3.Const("q_" + b, SORT[sb["qsorts"][b]]) for a, b in qm.items()}
            envb = {b: z3.Const("q_" + b, SORT[sb["qsorts"][b]]) for b in qm.values()}
            qa, qb = to_z3(rename(sa["query"], m), enva, fdecl), to_z3(sb["query"], envb, fdecl)
            if equal(qa, qb):
                return ("identical modulo normalisation", "")
        return ("differs", "equations match but the queries differ")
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


def components(text):
    parts = re.split(r"^// component \d+ of \d+\n", text, flags=re.M)
    return [p for p in parts if p.strip()]


def main():
    d, pairs = sys.argv[1], sys.argv[2]
    n = 0
    bad = 0
    for line in open(pairs):
        f = line.split()
        if not f or f[0].startswith("#"):
            continue
        p, qs = f[0], f[1:]
        comps = components(open(f"{d}/{p}.pgcl.qhes").read())
        if not qs:
            print(f"{p}\t-\tno .qhes source (not a rendering)"); continue
        if len(comps) != len(qs):
            print(f"{p}\t*\tdiffers: {len(comps)} queries against {len(qs)} sources"); bad += 1; continue
        for c, q in zip(comps, qs):
            try:
                sa = normalise(inline(parse_component(c)))
                sb = normalise(inline(parse_component(open(f"{d}/{q}.qhes").read())))
                v, r = compare(sa, sb)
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
