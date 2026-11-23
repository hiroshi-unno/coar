#!/usr/bin/env python3
"""Translate the DTMC models of the Quantitative Verification Benchmark Set into stochastic Horn clause problems (.qhes).

    python3 -I script/gen_qvbs_dtmc_qhes.py SRC OUT_DIR

SRC is the directory script/fetch_benchmarks.sh qvbs-dtmc fills (benchmarks/QFL/bounds/qvbs-dtmc-src); OUT_DIR
receives one .qhes per query, `translated.tsv` (each output, its instance, the reference value, the expected verdict)
and `refused.tsv` (each instance or property not translated, and why).  Nothing is solved.

The models are read from their JANI files (Budde et al., JANI: Quantitative Model and Tool Interaction, TACAS 2017;
QVBS's JANI is Storm's translation of the PRISM originals, `storm-conv --globalvars`).  Each property of each instance
whose reference value index.json records is asked twice, at that value rounded outwards to six significant digits:
`<= up` and `>= down`, both expected `valid` (the values are Storm's, every one marked `Storm/exact` or a variant of
it in index.json; a Boolean result `true` of `P >= 1` is asked as `>= 1.0`; an infinite value is refused, since no
finite bound is the value rounded outwards).

The model read:
- constants with values, the file's and the instance's open parameter values (index.json), and functions (inlined);
- variables: bounded integers and Booleans (0/1), global or local to an automaton, plus one variable per automaton with
  more than one location; every one is `real` in the .qhes (its values stay integers along every run from the initial
  state, and the value at the initial state depends on the reachable states only; reals keep state-dependent
  probabilities and divisions such as `z / N` exact);
- the parallel composition of the system: an edge whose action no synchronisation vector names for its automaton runs
  alone, and a synchronisation vector runs one edge of each automaton it names, guards conjoined, destinations multiplied
  out (probabilities multiplied, assignments joined; two automata assigning one variable is refused);
- PRISM's DTMC semantics for a state with several enabled commands, as Storm reads these models: a uniform choice among
  them.  Where an exploration of the reachable states (up to EXPLORE_LIMIT) finds at most one enabled command in every
  state, the commands are a chain `if g1 then C1 else if g2 then C2 ... else 0.0`; otherwise the value is the average
  of the enabled commands' values, `(sum_i (if g_i then C_i else 0.0)) / (sum_i (if g_i then 1.0 else 0.0))`.  A state
  with no enabled command is a deadlock (Storm adds a self-loop): it never reaches the target, and accumulates no
  reward in the encoding (a reachable deadlock with positive probability makes the reward infinite; no instance asked
  has an infinite reference value);
- transient variables: their value in a state is the location's `transient-values` (else the initial value); a label
  such as `elected` is one, and a reward is one assigned on a location (a state reward, collected when the state is left
  towards the target) or on a destination (a transition reward, evaluated in the source state).

The encoding (the stochastic Horn clause form of script/gen_pric3_qhes.py): one function over the variables whose least
fixpoint is the quantity asked, a probabilistic choice a uniform draw `rnd u in [0.0, 1.0]` with threshold `if`s on
the cumulative probabilities (which may depend on the state), the bounded variables' ranges as `requires`:
- `P=? [left U right]`: `P(v) =mu if right then 1.0 else if not left then 0.0 else <commands>`;
- `P=? [true U right]` with a reward bound `accumulated r <= B` (an integer reward per transition): one more argument,
  the reward accumulated so far, and the run fails when it exceeds B;
- `E=? [reach right]` of a reward r: `R(v) =mu if right then 0.0 else <commands>`, each branch adding r's state and
  transition reward before the successor's value.
The query point is the initial state; where the model leaves variables without an initial value and the property
filters `max` over the initial states, the query is the `sup` over those variables in their ranges.

Each instance is also explored here (up to EXPLORE_LIMIT states) and its value computed in floating point by value
iteration; it is written to translated.tsv beside the reference value, as a check that this reading of the model is
Storm's.

Speed (the output is byte for byte that of the plain interpreter this replaces): expressions are compiled once into
closures (Model.cev), structurally equal subexpressions share a closure and an operator's value is kept for the state
being explored, a function whose body reads only its parameters and constants is memoised by its arguments, a state's
enabled commands are computed once per instance (not once per property), the .qhes text of an expression once per
expression, and value iteration skips the goal and failure states after its first sweep.  Each of these computes the
same values in the same order as the plain interpretation (the comments at each say why).  The value iteration is
bounded by a count of transition updates (VI_WORK), not by a clock, so every output, translated.tsv included, is a
function of the input and the Python version alone.  The whole QVBS DTMC set runs in about 8 minutes on one core
(Python 3.10) where the interpreter took hours (oscillators' explorations).
"""
import json
import os
import re
import sys
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction

EXPLORE_LIMIT = 20000
VI_LIMIT = 300000
# transition updates the value iteration may make before it gives up; every instance of the pinned QVBS commit that
# converges needs at most about 1.1e8 (the largest oscillators instance), so the bound never cuts one of them
VI_WORK = 400000000
MAX_DESTINATIONS = 50000
MAX_BYTES = 8000000
COMMIT = "a96cf379885c0a160a552a8fe0de417e2b55b161"


class Refused(Exception):
    pass


def intify(v):
    """v, or the int of v when v is an integral Fraction."""
    return v.numerator if isinstance(v, Fraction) and v.denominator == 1 else v


# the arithmetic and comparison operators read, on Fractions (and Booleans)
OPS = {"=": lambda x, y: x == y, "≠": lambda x, y: x != y, "<": lambda x, y: x < y, "≤": lambda x, y: x <= y,
       ">": lambda x, y: x > y, "≥": lambda x, y: x >= y, "+": lambda x, y: x + y, "-": lambda x, y: x - y,
       "*": lambda x, y: x * y, "/": lambda x, y: Fraction(x) / Fraction(y), "min": min, "max": max,
       "pow": lambda x, y: Fraction(x) ** int(y) if Fraction(y).denominator == 1 else
       Fraction(float(x) ** float(y))}


# ---------------------------------------------------------------- expressions

def num(q):
    q = Fraction(q)
    if q.denominator == 1:
        return "%d.0" % q.numerator if q >= 0 else "(0.0 - %d.0)" % -q.numerator
    s = "(%d.0 / %d.0)" % (abs(q.numerator), q.denominator)
    return s if q > 0 else "(0.0 - %s)" % s


class Model:
    def __init__(self, jani, params):
        self.j = jani
        self.consts = {}
        for c in jani.get("constants", []):
            if "value" in c:
                self.consts[c["name"]] = self.const_eval(c["value"])
            elif c["name"] in params:
                self.consts[c["name"]] = Fraction(str(params[c["name"]])) if not isinstance(params[c["name"]], bool) \
                    else params[c["name"]]
            else:
                raise Refused("the constant %s has no value" % c["name"])
        self.funcs = {f["name"]: f for f in jani.get("functions", [])}
        for a in jani["automata"]:
            for f in a.get("functions", []):
                self.funcs[f["name"]] = f
        # state variables: (name, lo, hi or None, initial or None)
        self.vars, self.transient = [], {}
        for v in jani.get("variables", []):
            self.add_var(v)
        self.loc_var = {}
        for a in jani["automata"]:
            for v in a.get("variables", []):
                self.add_var(v)
            if len(a["locations"]) > 1:
                name = "loc_%s" % re.sub(r"\W", "_", a["name"])
                idx = {l["name"]: i for i, l in enumerate(a["locations"])}
                if len(a.get("initial-locations", [])) != 1:
                    raise Refused("automaton %s without exactly one initial location" % a["name"])
                self.vars.append((name, 0, len(idx) - 1, idx[a["initial-locations"][0]]))
                self.loc_var[a["name"]] = (name, idx)
        ri = jani.get("restrict-initial", {"exp": True})["exp"]
        if ri is not True:
            raise Refused("an initial-state restriction other than true")
        self.names = [v[0] for v in self.vars]

    def add_var(self, v):
        t = v["type"]
        if v.get("transient"):
            self.transient[v["name"]] = v.get("initial-value", 0)
            return
        if t == "bool":
            lo, hi = 0, 1
        elif isinstance(t, dict) and t.get("kind") == "bounded" and t.get("base") == "int":
            lo, hi = self.const_eval(t["lower-bound"]), self.const_eval(t["upper-bound"])
            lo, hi = int(lo), int(hi)
        elif t == "int":
            lo, hi = None, None
        else:
            raise Refused("a variable %s of type %s" % (v["name"], json.dumps(t)))
        init = v.get("initial-value")
        if init is not None:
            init = self.const_eval(init)
            init = int(init) if not isinstance(init, bool) else int(init)
        self.vars.append((v["name"], lo, hi, init))

    def const_eval(self, e):
        v = self.ev(e, {})
        if v is None:
            raise Refused("a constant expression over the state: %s" % json.dumps(e)[:80])
        return v

    def ev(self, e, env):
        """The value of e in env (a dict of variable values), or None when it mentions something unknown."""
        if isinstance(e, bool):
            return e
        if isinstance(e, (int, float)):
            return Fraction(str(e))
        if isinstance(e, str):
            if e in env:
                return env[e]
            return getattr(self, "consts", {}).get(e)
        op = e["op"]
        if op == "ite":
            c = self.ev(e["if"], env)
            return None if c is None else self.ev(e["then"] if c else e["else"], env)
        if op == "call":
            f = self.funcs[e["function"]]
            args = [self.ev(a, env) for a in e["args"]]
            if any(a is None for a in args):
                return None
            return self.ev(f["body"], dict(env, **{p["name"]: a for p, a in zip(f["parameters"], args)}))
        if op in ("¬",):
            x = self.ev(e["exp"], env)
            return None if x is None else (not x)
        a, b = self.ev(e["left"], env), self.ev(e["right"], env)
        if a is None or b is None:
            return None
        if op == "∧":
            return bool(a) and bool(b)
        if op == "∨":
            return bool(a) or bool(b)
        if op == "⇒":
            return (not a) or bool(b)
        if op not in OPS:
            raise Refused("an operator %s outside the subset read" % op)
        return OPS[op](a, b)

    def cev(self, e):
        """A closure computing ev(e, env) for an env holding every name e reads: the same value, the same exceptions,
        the same evaluation order (both operands of a binary operator, then the None test, then the operator); compiled
        once per expression object (the cache holds the object, so its id is not reused).  A shape not compiled here
        falls back to ev itself.  Only for after __init__, when the constants are final.

        An integral number is an int here, not a Fraction (a literal, a constant, and in explore a variable's value):
        every operator read gives the same value on either (division and powers convert to Fraction first, a sum or a
        product of ints is the int of the Fractions' sum or product, comparisons compare values), and every use of a
        result in explore takes its value (truth, int(), float(), Fraction arithmetic); ints only make it faster."""
        cache = self.__dict__.setdefault("_cev", {})
        hit = cache.get(id(e))
        if hit is not None:
            return hit[1]
        # structurally equal expressions evaluate alike (ev reads nothing but the structure, the constants and the
        # functions): they share one closure, and an operator node's closure keeps its value for the current state
        # (explore sets _st to the state's env and a new generation); a value is kept only when it was returned, so an
        # exception is raised again exactly where the plain evaluation raises it
        k = self._skey(e)
        sc = self.__dict__.setdefault("_scache", {})
        f = sc.get(k)
        if f is None:
            f = self._compile(e)
            if isinstance(e, dict):
                f = self._memo(f, k)
            sc[k] = f
        cache[id(e)] = (e, f)
        return f

    def _skey(self, e):
        """An int naming e's structure: equal for structurally equal JSON values (a number by its type and repr)."""
        ids = self.__dict__.setdefault("_skey_id", {})
        hit = ids.get(id(e))
        if hit is not None:
            return hit[1]
        if isinstance(e, dict):
            t = ("D",) + tuple(sorted((k, self._skey(v)) for k, v in e.items()))
        elif isinstance(e, list):
            t = ("L",) + tuple(self._skey(v) for v in e)
        else:
            t = (type(e).__name__, repr(e))
        tab = self.__dict__.setdefault("_skey_tab", {})
        k = tab.get(t)
        if k is None:
            k = tab[t] = len(tab)
        ids[id(e)] = (e, k)
        return k

    def _memo(self, f, k):
        st = self.__dict__.setdefault("_st", [None, 0, {}, {}])
        stamp, vals = st[2], st[3]

        def mf(env):
            if env is st[0]:
                if stamp.get(k) == st[1]:
                    return vals[k]
                v = f(env)
                stamp[k] = st[1]
                vals[k] = v
                return v
            return f(env)
        return mf

    def pure_function(self, name, seen=()):
        """Whether the function's value depends on its arguments only: its body reads only its parameters and constants
        no variable shadows, and calls only such functions."""
        pf = self.__dict__.setdefault("_pure", {})
        if name in pf:
            return pf[name]
        f = self.funcs.get(name)
        if f is None or name in seen:
            return False
        params = {p["name"] for p in f["parameters"]}
        ok = [True]

        def walk(e):
            if not ok[0]:
                return
            if isinstance(e, str):
                if not (e in params or (e in self.consts and e not in self.names)):
                    ok[0] = False
            elif isinstance(e, dict):
                if e.get("op") == "call" and not self.pure_function(e.get("function"), seen + (name,)):
                    ok[0] = False
                for key, v in e.items():
                    if key not in ("op", "function"):
                        walk(v)
            elif isinstance(e, list):
                for v in e:
                    walk(v)
        walk(f["body"])
        pf[name] = ok[0]
        return ok[0]

    def _compile(self, e):
        ev = self.ev
        if isinstance(e, bool):
            return lambda env: e
        if isinstance(e, (int, float)):
            try:
                v = Fraction(str(e))
            except (ValueError, ZeroDivisionError, OverflowError):
                return lambda env: ev(e, env)
            v = intify(v)
            return lambda env: v
        if isinstance(e, str):
            c = intify(self.consts.get(e))
            return lambda env: env[e] if e in env else c
        if not isinstance(e, dict) or "op" not in e:
            return lambda env: ev(e, env)
        op = e["op"]
        if op == "ite" and "if" in e and "then" in e and "else" in e:
            fi, ft, fe = self.cev(e["if"]), self.cev(e["then"]), self.cev(e["else"])

            def f_ite(env):
                c = fi(env)
                return None if c is None else (ft(env) if c else fe(env))
            return f_ite
        if op == "call" and isinstance(e.get("args"), list):
            funcs, fargs = self.funcs, [self.cev(a) for a in e["args"]]

            fmemo = self.__dict__.setdefault("_fmemo", {})
            fname = e.get("function")
            pure = fname in funcs and self.pure_function(fname)

            def f_call(env):
                f = funcs[e["function"]]
                args = [fa(env) for fa in fargs]
                if any(a is None for a in args):
                    return None
                if pure:
                    # a pure function's value by its arguments' values and types, over the whole instance
                    key = (fname, tuple((type(a), a) for a in args))
                    hit = fmemo.get(key)
                    if hit is not None:
                        return hit[0]
                    v = self.cev(f["body"])(dict(env, **{p["name"]: a for p, a in zip(f["parameters"], args)}))
                    fmemo[key] = (v,)
                    return v
                return self.cev(f["body"])(dict(env, **{p["name"]: a for p, a in zip(f["parameters"], args)}))
            return f_call
        if op == "call":
            return lambda env: ev(e, env)
        if op == "¬" and "exp" in e:
            fx = self.cev(e["exp"])

            def f_not(env):
                x = fx(env)
                return None if x is None else (not x)
            return f_not
        if op == "¬" or "left" not in e or "right" not in e:
            return lambda env: ev(e, env)
        fa, fb = self.cev(e["left"]), self.cev(e["right"])
        if op == "∧":
            def f_bin(env):
                a, b = fa(env), fb(env)
                if a is None or b is None:
                    return None
                return bool(a) and bool(b)
            return f_bin
        if op == "∨":
            def f_bin(env):
                a, b = fa(env), fb(env)
                if a is None or b is None:
                    return None
                return bool(a) or bool(b)
            return f_bin
        if op == "⇒":
            def f_bin(env):
                a, b = fa(env), fb(env)
                if a is None or b is None:
                    return None
                return (not a) or bool(b)
            return f_bin
        fop = OPS.get(op)

        def f_bin(env):
            a, b = fa(env), fb(env)
            if a is None or b is None:
                return None
            if fop is None:
                raise Refused("an operator %s outside the subset read" % op)
            return fop(a, b)
        return f_bin

    def ev0(self, e):
        """ev(e, {}), memoised per expression object when it returns (an exception is raised again on every call, as
        ev would).  Only for after __init__, when the constants are final."""
        cache = self.__dict__.setdefault("_ev0", {})
        hit = cache.get(id(e))
        if hit is not None:
            return hit[1]
        v = self.ev(e, {})
        cache[id(e)] = (e, v)
        return v

    # -- printing in .qhes syntax; `sub` maps a variable to the term replacing it

    def term(self, e, sub=None):
        """The .qhes term of e; without a substitution memoised per expression object (the text depends on e and the
        final constants only; an exception is raised again on every call)."""
        if sub:
            return self.term1(e, sub)
        cache = self.__dict__.setdefault("_term", {})
        hit = cache.get(id(e))
        if hit is not None:
            return hit[1]
        t = self.term1(e, {})
        cache[id(e)] = (e, t)
        return t

    def term1(self, e, sub):
        if isinstance(e, bool):
            return "1.0" if e else "0.0"
        if isinstance(e, (int, float)):
            return num(Fraction(str(e)))
        if isinstance(e, str):
            if e in sub:
                return sub[e]
            if e in self.consts:
                c = self.consts[e]
                return ("1.0" if c else "0.0") if isinstance(c, bool) else num(c)
            if e in self.names:
                return e
            raise Refused("an unknown name %s" % e)
        op = e["op"]
        if not sub:
            v = self.ev0(e)
            if v is not None and not isinstance(v, bool):
                return num(v)
        if op == "pow":
            k = self.ev(e["right"], {})
            if k is None or Fraction(k).denominator != 1 or k < 0:
                raise Refused("a power whose exponent is not a natural number over a non-constant base")
            if k == 0:
                return "1.0"
            return "(" + " * ".join([self.term(e["left"], sub)] * int(k)) + ")"
        if op == "ite":
            return "(if %s then %s else %s)" % (self.form(e["if"], sub), self.term(e["then"], sub), self.term(e["else"], sub))
        if op == "call":
            f = self.funcs[e["function"]]
            args = [self.ev0(a) if not sub else None for a in e["args"]]
            if all(a is not None for a in args):
                v = self.ev(f["body"], {p["name"]: a for p, a in zip(f["parameters"], args)})
                if v is not None and not isinstance(v, bool):
                    return num(v)
            inner = {p["name"]: self.term(a, sub) for p, a in zip(f["parameters"], e["args"])}
            return self.term(f["body"], dict(sub, **inner))
        if op in ("∧", "∨", "¬", "=", "≠", "<", "≤", ">", "≥", "⇒"):
            return "(if %s then 1.0 else 0.0)" % self.form(e, sub)
        if op in ("min", "max"):
            a, b = self.term(e["left"], sub), self.term(e["right"], sub)
            return "(if %s %s %s then %s else %s)" % (a, "<=" if op == "min" else ">=", b, a, b)
        if op in ("+", "-", "*", "/"):
            return "(%s %s %s)" % (self.term(e["left"], sub), op, self.term(e["right"], sub))
        raise Refused("an operator %s outside the subset read" % op)

    def form(self, e, sub=None):
        """The .qhes formula of e, memoised as term."""
        if sub:
            return self.form1(e, sub)
        cache = self.__dict__.setdefault("_form", {})
        hit = cache.get(id(e))
        if hit is not None:
            return hit[1]
        t = self.form1(e, {})
        cache[id(e)] = (e, t)
        return t

    def form1(self, e, sub):
        if isinstance(e, bool):
            return "true" if e else "false"
        if isinstance(e, str):
            if e in self.consts and isinstance(self.consts[e], bool):
                return "true" if self.consts[e] else "false"
            return "(%s = 1.0)" % self.term(e, sub)
        op = e["op"]
        if op == "¬":
            return "(not %s)" % self.form(e["exp"], sub)
        if op in ("∧", "∨"):
            return "(%s %s %s)" % (self.form(e["left"], sub), "and" if op == "∧" else "or", self.form(e["right"], sub))
        if op == "⇒":
            return "((not %s) or %s)" % (self.form(e["left"], sub), self.form(e["right"], sub))
        if op in ("=", "≠", "<", "≤", ">", "≥"):
            sym = {"=": "=", "≠": "!=", "<": "<", "≤": "<=", ">": ">", "≥": ">="}[op]
            return "(%s %s %s)" % (self.term(e["left"], sub), sym, self.term(e["right"], sub))
        if op == "ite":
            # the .qhes grammar has no conditional between formulas: (c and t) or (not c and e)
            c = self.form(e["if"], sub)
            return "((%s and %s) or ((not %s) and %s))" % (c, self.form(e["then"], sub), c, self.form(e["else"], sub))
        if op == "call":
            f = self.funcs[e["function"]]
            inner = {p["name"]: self.term(a, sub) for p, a in zip(f["parameters"], e["args"])}
            return self.form(f["body"], dict(sub, **inner))
        raise Refused("a Boolean operator %s outside the subset read" % op)

    # -- the flat commands of the composition

    def commands(self):
        """[(guard parts [(automaton, expr)], [(probability exprs, {var: expr}, {transient: expr})])]"""
        sysj = self.j["system"]
        elems = [x["automaton"] for x in sysj["elements"]]
        auts = {a["name"]: a for a in self.j["automata"]}
        syncs = sysj.get("syncs", [])
        synced = {(i, s["synchronise"][i]) for s in syncs for i in range(len(elems)) if s["synchronise"][i] is not None}

        def edges(i, action):
            a = auts[elems[i]]
            return [e for e in a["edges"] if e.get("action") == action]

        def single(i, e):
            a = auts[elems[i]]
            g = [e.get("guard", {"exp": True})["exp"]]
            if a["name"] in self.loc_var:
                lv, idx = self.loc_var[a["name"]]
                g.append({"op": "=", "left": lv, "right": idx[e["location"]]})
            dests = []
            for d in e["destinations"]:
                asg, tr = {}, {}
                for x in d.get("assignments", []):
                    if x["ref"] in self.transient:
                        tr[x["ref"]] = x["value"]
                    else:
                        asg[x["ref"]] = x["value"]
                if a["name"] in self.loc_var:
                    lv, idx = self.loc_var[a["name"]]
                    asg[lv] = idx[d["location"]]
                dests.append(([d.get("probability", {"exp": 1})["exp"]], asg, tr))
            return g, dests

        cmds = []
        for i in range(len(elems)):
            for e in auts[elems[i]]["edges"]:
                if (i, e.get("action")) not in synced:
                    cmds.append(single(i, e))
        for s in syncs:
            parts = [[single(i, e) for e in edges(i, act)] for i, act in enumerate(s["synchronise"]) if act is not None]
            combos = [([], [([], {}, {})])]
            for options in parts:
                new = []
                for g0, d0 in combos:
                    for g1, d1 in options:
                        ds = []
                        for p0, a0, t0 in d0:
                            for p1, a1, t1 in d1:
                                if set(a0) & set(a1):
                                    raise Refused("two synchronised automata assign one variable")
                                tt = dict(t0)
                                for k, v in t1.items():
                                    tt[k] = {"op": "+", "left": tt[k], "right": v} if k in tt else v
                                ds.append((p0 + p1, dict(a0, **a1), tt))
                        new.append((g0 + g1, ds))
                combos = new
                if sum(len(d) for _, d in combos) > MAX_DESTINATIONS:
                    raise Refused("the synchronised product has more than %d destinations (herman's all-process step: "
                                  "2^N commands of up to 2^N destinations each); a per-automaton encoding is the work"
                                  % MAX_DESTINATIONS)
            cmds.extend(combos)
        return cmds

    def state_transient(self, name):
        """The expression of a transient variable in a state: the locations' transient-values, else its initial value."""
        cases = []
        for a in self.j["automata"]:
            for l in a["locations"]:
                for t in l.get("transient-values", []):
                    if t["ref"] == name:
                        if a["name"] in self.loc_var:
                            lv, idx = self.loc_var[a["name"]]
                            cases.append(({"op": "=", "left": lv, "right": idx[l["name"]]}, t["value"]))
                        else:
                            cases.append((True, t["value"]))
        e = self.transient[name]
        for c, v in reversed(cases):
            e = v if c is True else {"op": "ite", "if": c, "then": v, "else": e}
        return e

    def resolve(self, e):
        """e with each transient variable replaced by its state expression."""
        if isinstance(e, str) and e in self.transient:
            return self.resolve(self.state_transient(e))
        if isinstance(e, dict):
            return {k: (self.resolve(v) if k not in ("op", "function") else v) if not isinstance(v, list)
                    else [self.resolve(x) for x in v] for k, v in e.items()}
        return e


# ---------------------------------------------------------------- exploration and value iteration

def explore(m, cmds, target, left, reward, rbound):
    """Explore from the initial state; returns (complete, overlap, value) with value by value iteration (or None).

    The expressions are evaluated by Model.cev's closures, in the plain interpretation's order, and what does not
    depend on the property -- a state's valuation and its enabled commands -- is computed once per model state and
    kept on the model for the instance's other properties; every value, every state's number and the transitions'
    order are those of the plain interpretation."""
    import itertools
    choices = [[v[3]] if v[3] is not None else list(range(v[1], v[2] + 1)) for v in m.vars]
    n_starts = 1
    for c in choices:
        n_starts *= len(c)
    if n_starts > EXPLORE_LIMIT:
        return False, None, None
    names = m.names
    nn = len(names)
    pos = {n: i for i, n in enumerate(names)}
    # per model state (its variables' values): (env, its enabled commands)
    base = m.__dict__.setdefault("_base", {})
    cmd_c = m.__dict__.get("_cmd_c")
    if cmd_c is None or cmd_c[0] is not cmds:
        # the commands of a synchronised product share their parts' guard objects: each distinct guard object is
        # evaluated at most once per state (gidx: its number), lazily, in the order the plain loop first reaches it
        gidx, gfun = {}, []
        for guards, _ in cmds:
            for g in guards:
                if id(g) not in gidx:
                    gidx[id(g)] = len(gfun)
                    gfun.append(m.cev(g))
        cmd_c = (cmds, [(tuple(gidx[id(g)] for g in guards),
                         [([m.cev(q) for q in probs], [(x, pos.get(x), m.cev(val)) for x, val in asg.items()], tr)
                          for probs, asg, tr in dests])
                        for guards, dests in cmds], gfun)
        m._cmd_c = cmd_c
        base.clear()
    ccmds, gfun = cmd_c[1], cmd_c[2]
    ng = len(gfun)
    f_target = m.cev(target)
    f_left = None if left is True else m.cev(left)
    f_srew = m.cev(reward[0]) if reward else None
    starts = [tuple(c) + ((0,) if rbound else ()) for c in itertools.product(*choices)]
    index, states, trans = {s: i for i, s in enumerate(starts)}, list(starts), []
    overlap = False
    k = 0
    while k < len(states):
        if len(states) > EXPLORE_LIMIT:
            return False, overlap, None
        s = states[k]
        key = s[:nn] if rbound else s
        bs = base.get(key)
        if bs is None:
            # the variables' values as ints (Model.cev: the same values as the plain interpretation's Fractions)
            env = dict(zip(names, s))
        else:
            env = bs[0]
        st = m.__dict__.setdefault("_st", [None, 0, {}, {}])
        st[0] = env
        st[1] += 1
        k += 1
        if f_target(env) and (not rbound or s[-1] <= rbound[1]):
            trans.append(("goal", []))
            continue
        if rbound and s[-1] > rbound[1]:
            trans.append(("fail", []))
            continue
        if f_left is not None and not f_left(env):
            trans.append(("fail", []))
            continue
        if bs is None:
            memo = [None] * ng
            en = []
            for c in ccmds:
                for gi in c[0]:
                    gv = memo[gi]
                    if gv is None:
                        gv = memo[gi] = (gfun[gi](env),)
                    if not gv[0]:
                        break
                else:
                    en.append(c)
            bs = base[key] = (env, en)
        en = bs[1]
        if len(en) > 1:
            overlap = True
        srew = f_srew(env) if reward else 0
        out = []
        for g, dests in en:
            for probs, asg, tr in dests:
                p = Fraction(1)
                for q in probs:
                    p *= q(env)
                if p == 0:
                    continue
                p /= len(en)
                nxt = list(s[:nn])
                for x, i, val in asg:
                    v = val(env)
                    nxt[i if i is not None else names.index(x)] = int(v)
                r = sum((m.cev(tr[rn])(env) for rn in reward[1] if rn in tr), Fraction(0)) if reward else 0
                if rbound:
                    nxt.append(s[-1] + int(sum((m.cev(tr[rn])(env) for rn in rbound[0] if rn in tr), Fraction(0))))
                t = tuple(nxt)
                if t not in index:
                    index[t] = len(states)
                    states.append(t)
                out.append((float(p), float(r), index[t]))
        trans.append((float(srew), out))
    # value iteration (Gauss-Seidel), from 0: the least fixpoint from below; skipped above VI_LIMIT transitions, and
    # given up (the value is then not reported: a check, not part of the output) once it has made VI_WORK transition
    # updates without converging -- a count, so that translated.tsv does not depend on the machine's speed.  The
    # arithmetic is the plain loop's (each state's sum taken in its transitions' order by sum(), the states in index
    # order, a terminal state's value fixed after the first sweep), so the value is that loop's to the last bit.
    work = sum(len(t[1]) for t in trans if t[0] != "goal" and t[0] != "fail")
    if work > VI_LIMIT:
        return True, overlap, None
    from operator import add, mul
    val = [0.0] * len(states)
    goalv = 0.0 if reward else 1.0
    live = [(i, t[0], [p for p, _, _ in t[1]], [r for _, r, _ in t[1]], [j for _, _, j in t[1]])
            for i, t in enumerate(trans) if t[0] != "goal" and t[0] != "fail"]
    get = val.__getitem__
    cut, sweeps, spent = False, 0, 0
    for _ in range(200000):
        if spent > VI_WORK:
            cut = True
            break
        delta = 0.0
        if sweeps == 0:
            # the first sweep visits every state, a terminal one moving from 0.0 to its fixed value
            for i, t in enumerate(trans):
                if t[0] == "goal":
                    v = goalv
                elif t[0] == "fail":
                    v = 0.0
                else:
                    v = sum(p * (r + val[j]) for p, r, j in t[1]) + t[0]
                d = abs(v - val[i])
                if d > delta:
                    delta = d
                val[i] = v
        else:
            # later sweeps: a terminal state's value no longer changes (difference 0.0), so only the others
            for i, srew, ps, rs, js in live:
                v = sum(map(mul, ps, map(add, rs, map(get, js)))) + srew
                d = abs(v - val[i])
                if d > delta:
                    delta = d
                val[i] = v
        sweeps += 1
        spent += len(trans) if sweeps == 1 else work
        if delta < 1e-13:
            break
    if cut:
        return True, overlap, None
    return True, overlap, max(val[:len(starts)])


# ---------------------------------------------------------------- the .qhes

def qhes(m, cmds, target, left, reward, rbound, chain, query, header, sup_vars):
    names = m.names
    acc = ["acc"] if rbound else []
    params = " ".join("(%s : real)" % n for n in names + acc)
    dom = ", ".join("%s <= %s, %s <= %s" % (num(lo), n, n, num(hi)) for (n, lo, hi, _) in m.vars if lo is not None)
    fn = "R" if reward else "P"

    def call(asg, tr):
        args = [m.term(asg.get(n, n)) if n in asg else n for n in names]
        if rbound:
            inc = [m.term(tr[rn]) for rn in rbound[0] if rn in tr]
            args.append("(acc + %s)" % " + ".join(inc) if inc else "acc")
        c = "%s %s" % (fn, " ".join(args))
        if reward:
            rs = [m.term(tr[rn]) for rn in reward[1] if rn in tr]
            if rs:
                return "(%s + %s)" % (" + ".join(rs), c)
        return c

    def command(guards, dests):
        g = " and ".join(m.form(x) for x in guards) or "true"
        if len(dests) == 1:
            body = call(dests[0][1], dests[0][2])
        else:
            probs = [" * ".join(m.term(q) for q in d[0]) for d in dests]
            parts, cum = [], []
            for p, d in zip(probs[:-1], dests[:-1]):
                cum.append(p)
                parts.append("if u <= %s then %s else " % (" + ".join(cum), call(d[1], d[2])))
            body = "(rnd u in [0.0, 1.0]. " + "".join(parts) + call(dests[-1][1], dests[-1][2]) + ")"
        return g, body

    cs = [command(g, d) for g, d in cmds]
    if chain:
        # (if g1 then b1 else (if g2 then b2 else ... 0.0)), built in one pass
        rest = "".join("(if %s then %s else " % (g, b) for g, b in cs) + "0.0" + ")" * len(cs)
    else:
        num_ = " + ".join("(if %s then %s else 0.0)" % (g, b) for g, b in cs)
        den = " + ".join("(if %s then 1.0 else 0.0)" % g for g, _ in cs)
        rest = "(if %s then ((%s) / (%s)) else 0.0)" % (" or ".join(g for g, _ in cs), num_, den)
    if reward and reward[0] != 0:
        rest = "(%s + %s)" % (m.term(reward[0]), rest)
    body = rest
    if left is not True:
        body = "(if %s then %s else 0.0)" % (m.form(left), body)
    goal = m.form(target)
    if rbound:
        body = "(if acc > %s then 0.0 else if %s then 1.0 else %s)" % (num(rbound[1]), goal, body)
    else:
        body = "(if %s then %s else %s)" % (goal, "0.0" if reward else "1.0", body)
    init_args = [n if n in sup_vars else num(v[3]) for n, v in zip(names, m.vars)] + (["0.0"] if rbound else [])
    defs = "%s %s : real%s =mu\n  %s;\n" % (fn, params, (" requires " + dom) if dom else "", body)
    if sup_vars:
        ranges = " and ".join("(%s)" % " or ".join("%s = %s" % (n, num(k)) for k in range(lo, hi + 1))
                              for (n, lo, hi, _) in m.vars if n in sup_vars)
        lead = "Init %s\ns.t.\nInit : real =mu %s if %s then %s %s else 0.0;\n" % (
            query, " ".join("sup %s." % n for n in sup_vars), ranges, fn, " ".join(init_args))
        return header + "\n" + lead + defs
    return "%s\n%s %s %s\ns.t.\n%s" % (header, fn, " ".join(init_args), query, defs)


# ---------------------------------------------------------------- driver

def outward(v):
    """(down, up): v rounded to six significant digits towards 0-side below and above, as Fractions."""
    if v == 0:
        return Fraction(0), Fraction(0)
    with localcontext() as ctx:
        ctx.prec = 6
        d = Decimal(v.numerator) / Decimal(v.denominator)
        ctx.prec = 60
        exact = Decimal(v.numerator) / Decimal(v.denominator)
        ctx.prec = 6
        ctx.rounding = ROUND_FLOOR
        lo = +exact
        ctx.rounding = ROUND_CEILING
        hi = +exact
    del d
    return Fraction(lo), Fraction(hi)


def ref_value(r):
    v = r["value"]
    if isinstance(v, bool):
        return v
    if isinstance(v, dict):
        return Fraction(int(v["num"]), int(v["den"]))
    if isinstance(v, str):
        return v
    return Fraction(str(v))


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    src, out = sys.argv[1:]
    sys.set_int_max_str_digits(0)
    os.makedirs(out, exist_ok=True)
    root = os.path.join(src, "benchmarks", "dtmc")
    rows, refused = [], []
    for fam in sorted(os.listdir(root)):
        idx = json.load(open(os.path.join(root, fam, "index.json"), encoding="utf-8"))
        for f in idx["files"]:
            jani = json.load(open(os.path.join(root, fam, f["file"]), encoding="utf-8-sig"))
            props = {p["name"]: p for p in jani["properties"]}
            for o in f["open-parameter-values"]:
                params = {v["name"]: v["value"] for v in f.get("file-parameter-values", []) + o["values"]}
                inst = "%s(%s)" % (f["file"], ",".join("%s=%s" % kv for kv in sorted(params.items())))
                if not o.get("results"):
                    refused.append((inst, "index.json records no reference value"))
                    continue
                try:
                    m = Model(jani, params)
                    cmds = m.commands()
                except Refused as e:
                    refused.append((inst, str(e)))
                    continue
                nstates = (o.get("states") or [{}])[0].get("number")
                m.skip_explore = isinstance(nstates, int) and nstates > EXPLORE_LIMIT
                for r in o["results"]:
                    pname = r["property"]
                    try:
                        rows.extend(one(m, cmds, fam, f, params, props[pname], ref_value(r), r["note"], inst, out))
                    except Refused as e:
                        refused.append(("%s %s" % (inst, pname), str(e)))
    with open(os.path.join(out, "translated.tsv"), "w") as fh:
        fh.write("output\tinstance\tproperty\treference\tvalue_iteration\texplored\tencoding\texpected\n")
        for r in rows:
            fh.write("\t".join(str(x) for x in r) + "\n")
    with open(os.path.join(out, "refused.tsv"), "w") as fh:
        fh.write("instance\treason\n")
        for r in refused:
            fh.write("\t".join(r) + "\n")
    print("qvbs-dtmc: %d outputs, %d refused" % (len(rows), len(refused)))


def one(m, cmds, fam, f, params, prop, ref, note, inst, out):
    e = prop["expression"]
    if e.get("op") != "filter" or e.get("states", {}).get("op") != "initial":
        raise Refused("a property other than a filter over the initial states")
    fun, val = e["fun"], e["values"]
    boolean = False
    if val.get("op") == "≥" and val.get("right") == 1 and isinstance(val.get("left"), dict) \
            and val["left"].get("op") in ("Pmin", "Pmax"):
        val, boolean = val["left"], True
    reward, rbound, left = None, None, True
    if val["op"] in ("Pmin", "Pmax"):
        u = val["exp"]
        if u.get("op") != "U":
            raise Refused("a path formula other than until")
        left, target = m.resolve(u["left"]), m.resolve(u["right"])
        for b in u.get("reward-bounds", []):
            if left is not True or "lower" in b["bounds"] or b["bounds"].get("upper-exclusive") or b["accumulate"] != ["steps"]:
                raise Refused("a reward bound other than accumulated steps reward <= B")
            rbound = ([b["exp"]], int(m.const_eval(b["bounds"]["upper"])))
        if "step-bounds" in u or "time-bounds" in u:
            raise Refused("a step or time bound")
    elif val["op"] in ("Emin", "Emax"):
        if "reach" not in val:
            raise Refused("an expected reward without a reachability target")
        target = m.resolve(val["reach"])
        rn = val["exp"]
        if not isinstance(rn, str) or rn not in m.transient:
            raise Refused("a reward expression other than one transient variable")
        reward = (m.resolve(m.state_transient(rn)), [rn])
    else:
        raise Refused("an operator %s" % val["op"])
    if isinstance(ref, str):
        raise Refused("the reference value is %s, not finite" % ref)
    sup_vars = [v[0] for v in m.vars if v[3] is None]
    if sup_vars and fun != "max":
        raise Refused("several initial states and a filter %s (only max is a sup)" % fun)
    if any(v[1] is None for v in m.vars if v[0] in sup_vars):
        raise Refused("an initial value ranging over an unbounded variable")
    # an instance whose state count (index.json, Storm's) exceeds the limit cannot be explored completely: not tried
    complete, overlap, vi = (False, None, None) if getattr(m, "skip_explore", False) else \
        explore(m, cmds, target, left, reward, rbound)
    chain = complete and not overlap
    if boolean or ref is True:
        if ref is not True:
            raise Refused("a Boolean property whose reference value is %s" % ref)
        qs = [(">=", Fraction(1))]
    else:
        lo, hi = outward(ref)
        qs = [("<=", hi), (">=", lo)]
    stem = "%s_%s_%s" % (os.path.splitext(f["file"])[0].replace(".", "_").replace("-", "_"),
                         "_".join("%s%s" % (k, str(v).replace(".", "p")) for k, v in sorted(params.items())
                                  if k not in os.path.splitext(f["file"])[0]), prop["name"])
    stem = re.sub(r"_+", "_", stem)
    rows = []
    for op, b in qs:
        name = "%s_%s_valid.qhes" % (stem, "ub" if op == "<=" else "lb")
        refs = ("true" if ref is True else "%s (%s)" % (float(ref), "exact %s/%s" % (ref.numerator, ref.denominator)
                                                       if isinstance(ref, Fraction) else ref))
        header = ("/* QVBS (Hartmanns, Klauck, Parker, Quatmann, Ruijters, TACAS 2019, doi:10.1007/978-3-030-17462-0_20),\n"
                  "   ahartmanns/qcomp at %s (CC-BY 4.0), benchmarks/dtmc/%s/%s, parameters %s,\n"
                  "   property %s.  Reference value from that family's index.json (%s): %s.\n"
                  "   Translated by script/gen_qvbs_dtmc_qhes.py; the query is that value rounded outwards to six significant\n"
                  "   digits (expected: valid).  %s */" % (
                      COMMIT, fam, f["file"], ", ".join("%s=%s" % kv for kv in sorted(params.items())), prop["name"],
                      note, refs, "Several enabled commands are averaged (PRISM's uniform choice)." if not chain else
                      "At most one command is enabled in each explored state."))
        txt = qhes(m, cmds, target, left, reward, rbound, chain, "%s %s" % (op, num(b)), header, sup_vars)
        if len(txt) > MAX_BYTES:
            raise Refused("the encoding is %d bytes, above %d" % (len(txt), MAX_BYTES))
        open(os.path.join(out, name), "w").write(txt)
        rows.append((name, inst, prop["name"], refs, "%.12g" % vi if vi is not None else "-",
                     "complete" if complete else "partial", "chain" if chain else "average", "valid"))
    return rows


if __name__ == "__main__":
    main()
