#!/usr/bin/env python3
"""Make the instantiation of a generated dependency-quantified instance explicit: the small DQpCSP instance.

Input: an instance printed by RCaml's universal-interface encoding of predicate polymorphism (`set-logic DQHORN`,
`declare-forall-fun` universals X, `declare-dep-exists-fun` unknowns, the interface premise of each use skolemised into
`declare-fnp` witnesses).  Call it PHI.  Its unknowns split into the DEPENDENT ones (a non-empty dependency set: the
renamed predicates P' of a definition checked once, functions of the universals) and the OTHERS (an empty dependency
set: the clients' predicates, the uses' instances K and results Q, and a checked-once definition's predicates that
read no universal).  Each use's interface is, before skolemisation,

    (/\_X forall a. X(a) => K_X(c, a)) /\ P'(X..., y) => Q(c, y)          (c: the use's context variables)

and is printed as 2^n clauses, one per choice, for each universal X of P', between the skolem witness's half
`X(w) \\/ ...` and its other half `K_X(c, w) /\ ...`.

Output: the instance SMALL(PHI, s) for the assignment s that maps every other unknown R to its LEAST model in PHI
(computed by unfolding its defining clauses; a recursive one has no finite unfolding and the instance is refused):

  1. every interface is replaced by its explicit instantiation  P'(lambda a. s(K_X)(c, a) ..., y) => Q(c, y);  each
     dependent unknown takes its universals as explicit array arguments (`declare-dep-exists-fun P () ((Array ..)
     .. sorts) Bool`), the universals themselves in the clauses checked once, a lambda at each use;
  2. a client predicate whose every occurrence is in the body of a goal clause (a clause whose head has no unknown)
     is eliminated by resolution, so a use's result reaches the assertion it is checked against, as written;
  3. every other client predicate is replaced by its least model s(R);
  4. a clause that still mentions a dependent unknown is kept; every other clause is closed by s and must be VALID
     (checked by Z3): this is V(s).  A clause that is not shown valid refuses the instance.

What it means:
  (i)  PHI sat implies SMALL sat: PHI is Horn with the universals in bodies only, so its least model is a solution
       when PHI is satisfiable; its other-unknown part is s and its dependent part solves SMALL (the interface at
       X := s(K) is the explicit instantiation).
  (ii) SMALL sat and V(s) and H/E imply PHI sat: H/E = every kept clause has at most one unknown in its head, that
       head is a dependent unknown, and every universal application is in a body.  Replace the dependent part of a
       solution by the least model of the clauses checked once, which is then monotone in the universals, so the
       interface holds at every X below s(K); the clauses closed by s hold by V(s).
  So a native violating run of the program (program unsafe, so PHI unsat by the encoding's soundness) makes SMALL
  unsat, and every satisfiability label of PHI carries over to SMALL.

Another s (--sigma spec, or --sigma auto when the least model does not converge in MAX_ROUNDS Kleene rounds): the
other-unknown part of a model of SPEC(PHI), the first-order Horn system in which every dependent unknown is copied at
each instance assignment it is used with (its universals replaced by the instances' relations), found by Z3's Horn
engine; when SPEC(PHI) has no model, of SPEC(PHI) without the goals SMALL keeps.  (ii) holds for every s with V(s), so
an unsat whole instance still makes SMALL unsat; (i) does not, and a sat label then needs its own evidence: a model of
SPEC(PHI) itself, re-verified clause by clause (`spec-model=verified:N`), shows PHI and SMALL satisfiable when H/E
hold and no clause keeps a universal free outside a definition (`spec-free=0`).  SPEC(PHI) unsat (`spec=unsat`)
shows PHI unsat once the solver's refutation is re-verified (below).

When SPEC(PHI) is unsat, Z3's Horn engine is run on it again with proofs on and the refutation is re-verified step by
step (`spec-refutation=verified:N` or `failed:<why>`): each step a ground instance of a clause of SPEC as built here,
its body atoms earlier steps, its arithmetic side condition checked valid by Z3.  Every solution of PHI gives a model
of SPEC (each specialised predicate read as its dependent unknown at the instance's relations, the instance TOP as
the full relation; no condition on H/E or free clauses, which only drop clauses), so a re-verified refutation shows
PHI unsat: the generator's SPEC unsat
rule.  `--refute-spec IN.smt2` computes only that and prints `SPEC <in> sat|unknown|unsat verified:N|unsat
failed:<why>`.

Usage: rcaml_dq_small.py [--sigma lfp|spec|auto] [--lfp-secs N] IN.smt2 [OUT.smt2]   (default auto, no time limit)
       rcaml_dq_small.py --refute-spec IN.smt2
Prints one line: `SMALL <out> universals=N dependent=N asserts=N lambdas=N closed-valid=N resolved=N substituted=N
he=ok|fail:<why> sigma=lfp|spec [spec=.. spec-free=.. spec-model=..]` or `REFUSED <in> <reason>`; exit 0 on SMALL, 3 on
REFUSED, 2 on usage.  With DQSMALL_INFO_JSON=FILE the record is also written to FILE as JSON; with
DQSMALL_SPEC_DUMP=PREFIX, SPEC(PHI) is written to PREFIX.smt2 (and PREFIX.nokept.smt2); with DQSMALL_SPEC_CLI=Z3, SPEC(PHI)
is posed to the z3 executable Z3 instead of the Python bindings (`spec-solver=cli` in the record), its model
re-verified the same way.
"""

import itertools
import json
import os
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from smt_sexpr import parse_tokens, tokenize  # noqa: E402

try:
    import z3
except ImportError:  # the transformation needs Z3's simplifier and validity checks
    z3 = None


TRACE = bool(os.environ.get("DQSMALL_TRACE"))


class Refuse(Exception):
    pass


class SpecAnswer(Exception):
    """--refute-spec: SPEC(PHI)'s answer, with the refutation's re-verification when it is unsat."""


# ---------------------------------------------------------------- S-expressions


def parse(text):
    return parse_tokens(tokenize(text))


def show(e):
    if isinstance(e, str):
        return e
    return "(" + " ".join(show(x) for x in e) + ")"


def key(sym):
    return sym[1:-1] if isinstance(sym, str) and sym.startswith("|") and sym.endswith("|") else sym


def quote(name):
    """name as an SMT-LIB symbol: simple when its characters allow it, else between bars."""
    return name if all(c.isalnum() or c in "~!@$%^&*_-+=<>.?/" for c in name) and not name[0].isdigit() \
        else "|%s|" % name


def head_of(e):
    return key(e[0]) if isinstance(e, list) and e and isinstance(e[0], str) else None


_fresh = itertools.count()


def fresh(prefix):
    return "|#sm%s_%d|" % (prefix, next(_fresh))


def subst(e, m):
    """Capture-avoiding substitution of the variables in m (keys: unquoted names) by terms, through forall, exists,
    let and lambda binders (a binder's variables are renamed apart from m's terms by making them fresh)."""
    if isinstance(e, str):
        return m.get(key(e), e)
    if not e:
        return e
    h = head_of(e)
    if h in ("forall", "exists", "lambda") and len(e) == 3:
        m2 = dict(m)
        binds = []
        for v, s in e[1]:
            nv = fresh("b")
            m2[key(v)] = nv
            binds.append([nv, s])
        return [e[0], binds, subst(e[2], m2)]
    if h == "let" and len(e) == 3:
        m2 = dict(m)
        binds = []
        for v, t in e[1]:
            nv = fresh("l")
            binds.append([nv, subst(t, m)])
            m2[key(v)] = nv
        return [e[0], binds, subst(e[2], m2)]
    return [subst(x, m) for x in e]


def inline_lets(e):
    if isinstance(e, str) or not e:
        return e
    if head_of(e) == "let" and len(e) == 3:
        m = {key(v): inline_lets(t) for v, t in e[1]}
        return inline_lets(subst(e[2], m))
    return [inline_lets(x) for x in e]


def conj(xs):
    xs = [x for x in xs if x != "true"]
    if "false" in xs:
        return "false"
    return "true" if not xs else xs[0] if len(xs) == 1 else ["and"] + xs


def disj(xs):
    xs = [x for x in xs if x != "false"]
    if "true" in xs:
        return "true"
    return "false" if not xs else xs[0] if len(xs) == 1 else ["or"] + xs


def flat(e, op):
    if head_of(e) == op:
        return [y for x in e[1:] for y in flat(x, op)]
    return [e]


def neg(e):
    if e == "true":
        return "false"
    if e == "false":
        return "true"
    if head_of(e) == "not":
        return e[1]
    return ["not", e]


def mentions(e, names):
    if isinstance(e, str):
        return key(e) in names
    return any(mentions(x, names) for x in e)


# ---------------------------------------------------------------- the instance


class Inst:
    def __init__(self, text):
        self.decls = []          # datatype declarations, verbatim
        self.unis = {}           # universal -> argument sorts
        self.deps = {}           # unknown -> dependency list (universal names)
        self.sorts = {}          # unknown -> argument sorts (without the dependency arrays)
        self.fnp = set()
        self.clauses = []
        for cmd in parse(text):
            h = head_of(cmd)
            if h in ("declare-datatypes", "declare-datatype", "declare-sort", "define-sort"):
                self.decls.append(cmd)
            elif h == "declare-forall-fun":
                self.unis[key(cmd[1])] = cmd[2]
            elif h == "declare-dep-exists-fun":
                self.deps[key(cmd[1])] = [key(x) for x in cmd[2]]
                self.sorts[key(cmd[1])] = cmd[3]
            elif h == "declare-fnp":
                self.fnp.add(key(cmd[1]))
            elif h == "assert":
                self.clauses.append(clause_of(cmd[1]))
            elif h in ("set-logic", "check-sat", "exit", "set-info", "set-option"):
                pass
            else:
                raise Refuse("unexpected command %s" % h)
        self.array_explicit = {}
        self.explicit_arrays()
        # the printer writes an application of a universal with many arguments as `(select (X a1 .. ak) a(k+1))`;
        # read it as the application `(X a1 .. a(k+1))`; a universal made of a clause's array variable (below) is
        # applied as `(select X a)`
        def unselect(e):
            if isinstance(e, str) or not e:
                return e
            e = [unselect(x) for x in e]
            if head_of(e) == "select" and len(e) == 3 and head_of(e[1]) in self.unis:
                return e[1] + [e[2]]
            if head_of(e) == "select" and len(e) == 3 and isinstance(e[1], str) and key(e[1]) in self.unis:
                return [e[1], e[2]]
            return e
        for c in self.clauses:
            c.body = [unselect(b) for b in c.body]
            c.head = [unselect(h) for h in c.head]
        # slicing first: an operation universal occurs whole as the leading argument of the universals it slices,
        # and only once those are rewritten does it occur whole nowhere but in Skolem witnesses' arguments
        self.sliced = {}
        self.slice_universals()
        self.unit_dropped = {}
        self.drop_one_value_positions()
        self.dependent = {p for p, d in self.deps.items() if d}
        self.others = {p for p, d in self.deps.items() if not d}

    def one_value_sorts(self):
        """The sorts with exactly one value: a datatype with one constructor and no field (`unit`), with its
        constructor's name."""
        out = {}
        for cmd in self.decls:
            if head_of(cmd) != "declare-datatypes" or len(cmd) != 3:
                continue
            for (name, *_), ctors in zip(cmd[1], cmd[2]):
                if isinstance(ctors, list) and len(ctors) == 1:
                    c = ctors[0]
                    if isinstance(c, str):
                        out[key(name)] = key(c)
                    elif isinstance(c, list) and len(c) == 1 and isinstance(c[0], str):
                        out[key(name)] = key(c[0])
        return out

    def drop_one_value_positions(self):
        """A universal's argument of a sort with one value (`unit`) carries nothing: X(a, (), b) is rewritten to
        X'(a, b), X' of the other sorts.  Exact: X |-> X' is a bijection between the relations of the two sorts, and
        every term of a one-value sort denotes that value, so each application reads the same truth value.  The
        printer writes an instance K of an interface on X without such positions (a skolem of sort unit is printed as
        `()` in the witness half and is absent from K's arguments), so without the rewrite the witness half's
        arguments never match K's.  A universal that occurs whole anywhere but as an argument of a Skolem witness
        (whose sorts are not read here) is left as it is."""
        ones = self.one_value_sorts()
        if not ones:
            return
        for x, sorts in list(self.unis.items()):
            drop = [i for i, srt in enumerate(sorts) if isinstance(srt, str) and key(srt) in ones]
            if not drop or len(drop) == len(sorts):
                continue
            ok = [True]

            def scan(e, under_fnp=False):
                if isinstance(e, str):
                    if key(e) == x and not under_fnp:
                        ok[0] = False
                    return
                if not e:
                    return
                h = head_of(e)
                if h == x:
                    if len(e) - 1 != len(sorts):
                        ok[0] = False
                    for a in e[1:]:
                        scan(a)
                    return
                if h in self.fnp:
                    for a in e[1:]:
                        scan(a, True)
                    return
                for y in (e[1:] if isinstance(e[0], str) else e):
                    scan(y)
            for c in self.clauses:
                for l in c.body + c.head:
                    scan(l)
            if not ok[0]:
                continue

            def rw(e):
                if isinstance(e, str) or not e:
                    return e
                if head_of(e) == x:
                    return [e[0]] + [rw(a) for i, a in enumerate(e[1:]) if i not in drop]
                return [rw(a) for a in e]
            for c in self.clauses:
                c.body = [rw(b) for b in c.body]
                c.head = [rw(h) for h in c.head]
            self.unis[x] = [srt for i, srt in enumerate(sorts) if i not in drop]
            self.unit_dropped[x] = drop

    def slice_universals(self):
        """A universal X whose leading arguments are arrays (per-operation polymorphism with the resumed value's type
        in the operation universal's scope: a definition's universal made inside the scope of an operation universal
        Y takes Y as its leading argument) is read only at the slice X(Y, .) when
          (C1) every application of X is full and its leading arguments are one fixed tuple Y of other universals'
               names, each of the sort X declares at that position;
          (C2) every other occurrence of X is an argument of a Skolem witness (declare-fnp) application that also has
               every Y_i as an argument;
          (C3) every unknown whose dependency set holds X also holds every Y_i.
        Then X(Y, a) is rewritten to X'(a), X' a universal of the remaining argument sorts.  The rewrite keeps
        satisfiability both ways, over universals ranging over every relation of their sort: a solution of the
        rewritten instance gives one of the original by reading each unknown that depends on X (or a witness taking
        X) at X' := X(Y, .), which (C2)/(C3) make a function of what the unknown may depend on; a solution of the
        original gives one of the rewritten instance by reading it at X(L, a) := X'(a) for every L, whose slice at Y
        is X'.  A universal applied at another universal's name in a leading position that breaks a condition is
        refused, naming the condition: no other reading of such an interface is justified here.  One never applied
        so (its leading arguments are data) is left as it is."""
        def arr_sort(sorts):
            srt = "Bool"
            for s in reversed(sorts):
                srt = ["Array", s, srt]
            return srt

        for x, sorts in list(self.unis.items()):
            k = 0
            for s in sorts:
                if isinstance(s, list) and s and s[0] == "Array":
                    k += 1
                else:
                    break
            if k == 0 or k == len(sorts):
                continue
            lead = [None]
            bad = []
            pending = []  # for each Skolem witness application taking X whole: the names among its arguments

            def scan(e):
                if isinstance(e, str):
                    if key(e) == x:
                        bad.append("(C2) %s occurs whole outside a Skolem witness's arguments" % x)
                    return
                if not e:
                    return
                h = head_of(e)
                if h == x:
                    args = e[1:]
                    if len(args) != len(sorts):
                        bad.append("(C1) %s applied to %d arguments of %d" % (x, len(args), len(sorts)))
                        return
                    tup = tuple(key(a) if isinstance(a, str) else None for a in args[:k])
                    if any(t is None or t not in self.unis or t == x for t in tup):
                        bad.append("(C1) %s applied at a leading argument that is not another universal's name" % x)
                        return
                    if lead[0] is None:
                        lead[0] = tup
                    elif lead[0] != tup:
                        bad.append("(C1) %s applied at two tuples of leading universals" % x)
                        return
                    for a in args[k:]:
                        scan(a)
                    return
                if h in self.fnp:
                    names = {key(a) for a in e[1:] if isinstance(a, str)}
                    for a in e[1:]:
                        if isinstance(a, str) and key(a) == x:
                            pending.append(names)
                        else:
                            scan(a)
                    return
                for y in (e[1:] if isinstance(e[0], str) else e):
                    scan(y)

            for c in self.clauses:
                for l in c.body + c.head:
                    scan(l)
            if lead[0] is None:
                continue  # never applied at universals' names: array data, not this shape; left as it is
            ys = lead[0]
            if any(not set(ys) <= nm for nm in pending):
                bad.append("(C2) %s passed to a Skolem witness without the universals %s" % (x, " ".join(ys)))
            for i, y in enumerate(ys):
                if show(sorts[i]) != show(arr_sort(self.unis[y])):
                    bad.append("(C1) %s's leading argument %d is not of %s's sort" % (x, i, y))
            for p, d in self.deps.items():
                if x in d and not set(ys) <= set(d):
                    bad.append("(C3) %s depends on %s but not on %s" % (p, x, " ".join(ys)))
            if bad:
                raise Refuse("a universal with leading array arguments: " + bad[0])

            def rw(e):
                if isinstance(e, str) or not e:
                    return e
                if head_of(e) == x:
                    return [e[0]] + [rw(a) for a in e[1 + k:]]
                return [rw(a) for a in e]
            for c in self.clauses:
                c.body = [rw(b) for b in c.body]
                c.head = [rw(h) for h in c.head]
            self.unis[x] = sorts[k:]
            self.sliced[x] = ys

    def explicit_arrays(self):
        """Polymorphic recursion is printed with the definition's predicates taking its predicate parameters as
        explicit array arguments (`declare-dep-exists-fun P () ((Array Int Bool) .. Int) Bool`, no dependency set).
        Three kinds of clause apply such an unknown P:
          - its definition at the definition's own universals X (`body(X) => P(X.., y)`, the parameters written as
            the universals' names): P depends on X, and the application is P's own (its universals implicit);
          - a clause that holds for every array (`forall Y. true => P(Y.., y)`) and mentions no other universal or
            dependent unknown: Y is renamed to X, which says the same (Y is bound by that clause alone);
          - a use, an interface on fresh array variables Y of the clause (`(forall a. Y(a) => K(c, a)) /\ P(Y.., y)
            => Q(c, y)`, the premise skolemised into witness halves `Y[w] \/ ..`): kept with its array arguments, and
            read by the interface step below with Y in place of P's universals.  Y must not be renamed to X there:
            the recursive use inside the definition has a K and a Q that depend on X, and Y is a different
            instance.
        P's universals are the X its definition clauses name; an unknown never applied at universals gets fresh ones.
        Any other application refuses."""
        def lead(p):
            k = 0
            for srt in self.sorts[p]:
                if isinstance(srt, list) and srt and srt[0] == "Array":
                    k += 1
                else:
                    break
            return k
        targets = {p: lead(p) for p, d in self.deps.items() if not d and lead(p) > 0}
        self.array_explicit = {}
        if not targets:
            return

        def sig(srt):
            out = []
            while isinstance(srt, list) and srt and srt[0] == "Array":
                out.append(srt[1])
                srt = srt[2]
            if srt != "Bool":
                raise Refuse("an array argument that is not a predicate: %s" % show(srt))
            return out

        # P's universals: the universal names its applications carry, the same in every one of them
        named = {}
        for c in self.clauses:
            def scan(e):
                if isinstance(e, str) or not e:
                    return
                h = head_of(e)
                if h in targets:
                    args = e[1:1 + targets[h]]
                    if all(isinstance(a, str) and key(a) in self.unis for a in args):
                        tup = tuple(key(a) for a in args)
                        if named.setdefault(h, tup) != tup:
                            raise Refuse("polymorphic recursion: %s defined at two lists of universals" % h)
                for x in e:
                    scan(x)
            for l in c.body + c.head:
                scan(l)
        by_sig = {}
        for p, tup in named.items():
            by_sig.setdefault(tuple(show(x) for x in self.sorts[p][:targets[p]]), tup)
        fresh_n = [0]
        for p, k in targets.items():
            sigs = tuple(show(x) for x in self.sorts[p][:k])
            if p not in named:
                if sigs not in by_sig:
                    names = ["!psi%d.%d" % (fresh_n[0], i) for i in range(k)]
                    fresh_n[0] += 1
                    for nm, srt in zip(names, self.sorts[p][:k]):
                        self.unis[nm] = sig(srt)
                    by_sig[sigs] = tuple(names)
                named[p] = by_sig[sigs]
            for u, srt in zip(named[p], self.sorts[p][:k]):
                if show(self.unis[u]) != show(sig(srt)):
                    raise Refuse("polymorphic recursion: %s's array argument does not match the universal %s" % (p, u))
            self.deps[p] = list(named[p])
            self.sorts[p] = self.sorts[p][k:]
            self.array_explicit[p] = k

        others_dep = {q for q, d in self.deps.items() if d and q not in targets}
        for c in self.clauses:
            vsorts = {key(v): srt for v, srt in c.vars}
            ren = {}
            interface = any(head_of(b) in self.fnp for b in c.body)

            def visit(e):
                """strip the leading arguments of P where they are P's universals; collect renamings"""
                if isinstance(e, str) or not e:
                    return e
                h = head_of(e)
                e = [visit(x) for x in e]
                if h in targets:
                    k = targets[h]
                    args = [key(a) if isinstance(a, str) else None for a in e[1:1 + k]]
                    if args == list(self.deps[h]):
                        return [e[0]] + e[1 + k:]
                    if all(a is not None and a in vsorts for a in args) and len(set(args)) == k:
                        if interface:
                            return e  # a use: read by the interface step
                        for a, u in zip(args, self.deps[h]):
                            if ren.get(a, u) != u:
                                raise Refuse("polymorphic recursion: one array variable for two parameters")
                            ren[a] = u
                        return [e[0]] + e[1 + k:]
                    raise Refuse("polymorphic recursion: %s applied to arrays that are neither its universals nor"
                                 " variables of the clause" % h)
                return e
            c.body = [visit(b) for b in c.body]
            c.head = [visit(h) for h in c.head]
            if ren:
                if mentions(c.body + c.head, set(self.unis) | others_dep):
                    raise Refuse("polymorphic recursion: a clause for every array that also mentions a universal")
                m = {v: quote(u) for v, u in ren.items()}
                c.body = [subst(b, m) for b in c.body]
                c.head = [subst(h, m) for h in c.head]
                c.vars = [[v, srt] for v, srt in c.vars if key(v) not in ren]

    def array_sort(self, x):
        s = "Bool"
        for a in reversed(self.unis[x]):
            s = ["Array", a, s]
        return s


class Clause:
    """forall vars. /\\ body => \\/ head (body: conjuncts, head: disjuncts)."""

    def __init__(self, vs, body, head):
        self.vars = vs      # list of [name, sort]
        self.body = body
        self.head = head

    def copy(self, rename=True):
        if not rename:
            return Clause(list(self.vars), list(self.body), list(self.head))
        m, vs = {}, []
        for v, s in self.vars:
            nv = fresh("v")
            m[key(v)] = nv
            vs.append([nv, s])
        return Clause(vs, [subst(b, m) for b in self.body], [subst(h, m) for h in self.head])

    def formula(self):
        f = ["=>", conj(self.body), disj(self.head)]
        return ["forall", self.vars, f] if self.vars else f


def clause_of(f):
    f = inline_lets(f)
    vs = []
    while head_of(f) == "forall":
        vs += f[1]
        f = f[2]
    if head_of(f) == "=>":
        body, head = flat(f[1], "and"), flat(f[2], "or")
    else:
        body, head = [], flat(f, "or")
    body = [b for b in body if b != "true"]
    head = [h for h in head if h != "false"]
    return Clause(vs, body, head)


def tidy(c):
    """The same clause with each body equality `v = t` between a bound variable v and a term t free of v used to
    substitute v away, and the bound variables that no longer occur dropped (an exact rewrite)."""
    c = Clause(list(c.vars), list(c.body), list(c.head))
    progress = True
    while progress:
        progress = False
        bound = {key(v) for v, _ in c.vars}
        for b in c.body:
            if head_of(b) == "=" and len(b) == 3:
                for v, t in ((b[1], b[2]), (b[2], b[1])):
                    if isinstance(v, str) and key(v) in bound and not mentions(t, {key(v)}):
                        m = {key(v): t}
                        c.body = [subst(x, m) for x in c.body if x is not b]
                        c.head = [subst(x, m) for x in c.head]
                        c.vars = [[w, s] for w, s in c.vars if key(w) != key(v)]
                        progress = True
                        break
            if progress:
                break
    c.body = [b for b in c.body if b != "true" and not (head_of(b) == "=" and len(b) == 3 and b[1] == b[2])]
    c.vars = [[w, s] for w, s in c.vars if mentions(c.body + c.head, {key(w)})]
    return c


# ---------------------------------------------------------------- Z3


QE_MS = 5000
# Z3's Horn engine on SPEC(PHI).  DQSMALL_SPEC_MS overrides the limit for one run (off by default; an answer it buys is
# re-verified exactly as one within the default, so it changes how long the run may take, never what a label rests on)
SPEC_MS = int(os.environ.get("DQSMALL_SPEC_MS", "120000"))
# DQSMALL_SPEC_CLI=<path of a z3 executable> poses SPEC(PHI) to that executable instead of the Python bindings (off by
# default).  On one instance (a per-operation encoding of a state handler, 54 predicates, 67 clauses) the Z3 5.1.0
# executable reading the system from a file answered sat in about 500 s, while the 5.1.0 and 4.15.4 bindings, given the
# same text and the same preprocessing switches, answered unknown at 3000 s and 2400 s.  A model either route returns
# is re-verified clause by clause before anything rests on it, so the switch changes which solver searches, never
# what a label rests on
SPEC_CLI = os.environ.get("DQSMALL_SPEC_CLI", "")


class Z3Box:
    def __init__(self, inst):
        if z3 is None:
            raise Refuse("the Python Z3 module is missing")
        self.prelude = "".join(show(d) + "\n" for d in inst.decls)
        # the universals, as uninterpreted predicates: a formula over them (a least model at the top of a definition
        # checked once) is simplified, and a closed clause mentioning them is valid, for every interpretation
        self.prelude += "".join("(declare-fun %s (%s) Bool)\n" % (quote(x), " ".join(show(a) for a in srt))
                                for x, srt in inst.unis.items())

    def _parse(self, vs, f):
        text = self.prelude + "".join("(declare-const %s %s)\n" % (v, show(s)) for v, s in vs)
        text += "(assert %s)\n" % show(f)
        return z3.And(*z3.parse_smt2_string(text))

    def simplify(self, vs, f):
        """f over the free variables vs, quantifier-eliminated where Z3 can, as an S-expression."""
        e = self._parse(vs, f)
        g = z3.Goal()
        g.add(e)
        try:
            r = z3.TryFor(z3.Then(z3.Tactic("simplify"), z3.Tactic("qe-light"), z3.Tactic("simplify")), QE_MS)(g)
            out = r.as_expr()
            if z3.is_quantifier(out) or "exists" in out.sexpr() or "forall" in out.sexpr():
                g2 = z3.Goal()
                g2.add(out)
                for qe in ("qe2", "qe"):
                    try:
                        out = z3.TryFor(z3.Then(z3.Tactic("simplify"), z3.Tactic(qe), z3.Tactic("simplify")),
                                        QE_MS)(g2).as_expr()
                        break
                    except z3.Z3Exception:
                        pass  # keep the quantifier: Z3's elimination gave up or ran out of time
        except z3.Z3Exception:
            out = e
        best = inline_lets(parse(out.sexpr())[0])
        # Contextual simplification of a quantifier-free result, kept only when it is smaller once its lets are inlined.
        # Contract: the returned formula is equivalent to f over vs (and the universals' predicates) whichever form is
        # kept -- ctx-simplify rewrites each subformula under the literals of its enclosing conjunctions and
        # disjunctions, eliminates no variable and has no model converter, so its goal is equivalent to its input -- and
        # it is never larger than the plain result.  Why: `simplify` and `qe-light` return a DAG whose shared subterms
        # are written as lets, and the size of the template after inlining depends on Z3's version: on one least model
        # (a recursive maximum over a client's list, four Kleene rounds) the Python bindings of Z3 4.15.4 made a
        # 534,426-character template where 4.12.2 made 15,348, and the instance carrying it was 1.1 MB against 52 KB;
        # with this pass the instance is 35 KB under 4.15.4 and 44 KB under 4.12.2, the same least model.  Since every
        # template is a formula equivalent to the one before, the least model s and so the small instance's meaning are
        # unchanged: only its text is.
        if not (z3.is_quantifier(out) or "exists" in out.sexpr() or "forall" in out.sexpr()):
            g3 = z3.Goal()
            g3.add(out)
            try:
                alt = inline_lets(parse(z3.TryFor(z3.Then(z3.Tactic("ctx-simplify"), z3.Tactic("simplify")),
                                                  QE_MS)(g3).as_expr().sexpr())[0])
                if len(show(alt)) < len(show(best)):
                    best = alt
            except z3.Z3Exception:
                pass  # keep the plain result: the contextual pass ran out of time
        return best

    def valid(self, c):
        s = z3.Solver()
        s.set("timeout", 20000)
        s.add(z3.Not(self._parse([], c.formula())))
        r = s.check()
        return r == z3.unsat, str(r)


# ---------------------------------------------------------------- the transformation


class Budget(Exception):
    """The least-model computation ran past its time budget."""


def small(text, sigma="lfp", lfp_secs=0, refute_only=False):
    """SMALL(PHI, s) as (text, info).  sigma: "lfp" (s the least model; refuse when it is not computed), "spec" (s the
    other-unknown part of a model of SPEC(PHI), found by Z3's Horn engine), or "auto" (the least model, and the
    SPEC model when the least model does not converge in MAX_ROUNDS or within lfp_secs seconds)."""
    inst = Inst(text)
    if not inst.unis:
        raise Refuse("no universal")
    if any(("^" in p and "'" in p) for p in inst.dependent):
        raise Refuse("a chained interface (the full-universal encoding's I_k): not handled")
    zb = Z3Box(inst)

    # an existential whose theory part is unsatisfiable is false, whatever its predicate atoms say.  The printer
    # writes the fall-through case of a match on a datatype as `exists r. X(r) /\ r <> C1 /\ not is-C2(r)` over a
    # datatype whose only constructors are C1 and C2: false, but with an unknown or a universal inside a quantifier,
    # which no Horn engine reads (an exact rewrite)
    names = set(inst.deps) | inst.fnp | set(inst.unis)

    def drop_empty_exists(e, vs):
        if isinstance(e, str) or not e:
            return e
        if head_of(e) == "exists" and len(e) == 3:
            body = flat(e[2], "and")
            theory = [b for b in body if not mentions(b, names)]
            if len(theory) < len(body) and theory:
                g = Clause(vs + e[1], [], [neg(conj(theory))])
                try:
                    if zb.valid(g)[0]:
                        return "false"
                except z3.Z3Exception:
                    pass
            return [e[0], e[1], drop_empty_exists(e[2], vs + e[1])]
        return [drop_empty_exists(x, vs) for x in e]

    for c in inst.clauses:
        if any(mentions(l, {"exists"}) for l in c.body + c.head):
            c.body = [drop_empty_exists(b, c.vars) for b in c.body]
            c.head = [h for h in (drop_empty_exists(h, c.vars) for h in c.head) if h != "false"]
            c.body = [b for b in c.body if b != "true"]
    unk = set(inst.deps) | inst.fnp

    def atoms(lits, names):
        return [l for l in lits if head_of(l) in names]

    def uni_lit(l):
        """(universal, args, polarity) of a literal `X(t)`, `(= true X(t))`, `(= false X(t))`, or None."""
        if head_of(l) in inst.unis:
            return head_of(l), l[1:], True
        if head_of(l) == "=" and len(l) == 3 and l[1] in ("true", "false") and head_of(l[2]) in inst.unis:
            return head_of(l[2]), l[2][1:], l[1] == "true"
        return None

    # 1. the interfaces: keep, of each use's 2^n skolemised clauses, the one with every K in its body, and make the
    #    instantiation explicit
    # the skolem witnesses of each universal, read off the witness halves `X(w1 .. wm) \\/ ...` (the 2^n clauses of
    # one interface share their variable names)
    # a use of a definition with explicit array parameters (polymorphic recursion) names the instance's arrays as
    # variables Y of the clause, and its witness halves read `Y[w1]..[wm]`: `(= true (select (select Y w1) w2))`
    def arr_lit(l, vs):
        """(array variable, arguments) of a positive literal `Y[w..]` on an array variable of the clause, or None."""
        e = l[2] if head_of(l) == "=" and len(l) == 3 and l[1] == "true" else l
        args = []
        while head_of(e) == "select" and len(e) == 3:
            args.insert(0, e[2])
            e = e[1]
        if args and isinstance(e, str) and key(e) in vs:
            return key(e), args
        return None

    witness_of = {}
    one_value_consts = set(inst.one_value_sorts().values())
    for c in inst.clauses:
        if atoms(c.body, inst.fnp):
            avs = {key(v) for v, srt in c.vars if head_of(srt) == "Array" or (isinstance(srt, list) and srt[0] == "Array")}
            for h in c.head:
                u = uni_lit(h)
                if u and u[2] and all(isinstance(t, str) for t in u[1]):
                    witness_of[tuple(key(t) for t in u[1])] = (u[0], len(inst.unis[u[0]]))
                a = arr_lit(h, avs)
                if a and all(isinstance(t, str) for t in a[1]):
                    witness_of[tuple(key(t) for t in a[1])] = ("@arr " + a[0], len(a[1]))
    kept, lam_count = [], 0
    for c in inst.clauses:
        fns = atoms(c.body, inst.fnp)
        if not fns:
            kept.append(c)
            continue
        avs = {key(v) for v, srt in c.vars if isinstance(srt, list) and srt and srt[0] == "Array"}
        if any(uni_lit(h) or arr_lit(h, avs) for h in c.head):
            continue  # a witness half: subsumed by the explicit instantiation
        lams = {}
        rest = [b for b in c.body if b not in fns]
        for b in list(rest):
            if head_of(b) not in inst.others and head_of(b) not in inst.dependent:
                continue
            for m in range(len(b) - 1, 0, -1):
                xa = witness_of.get(tuple(key(t) if isinstance(t, str) else None for t in b[len(b) - m:]))
                x = xa[0] if xa is not None and xa[1] == m else None
                if x is not None:
                    if x in lams:
                        raise Refuse("an interface with two instances of %s" % x)
                    lams[x] = ["@K", b[0]] + b[1:len(b) - m]
                    rest.remove(b)
                    break
        # a witness of a one-value sort is printed as that sort's constant (`()`), which other atoms of the clause
        # may name as the constant it is: not a witness to track
        sks = {key(a[-1]) for a in fns} - one_value_consts
        if any(mentions(b, sks) for b in rest) or any(mentions(h, sks) for h in c.head):
            raise Refuse("an interface whose witnesses occur outside its instances")
        deps_here = [b for b in rest if head_of(b) in inst.dependent]
        if len(deps_here) != 1:
            raise Refuse("an interface clause with %d dependent unknowns" % len(deps_here))
        p = deps_here[0]
        k = inst.array_explicit.get(head_of(p), 0)
        if k and all(isinstance(a, str) and key(a) in avs for a in p[1:1 + k]):
            # a use with explicit arrays: P's i-th universal is instantiated by the i-th array's instance
            order = ["@arr " + key(a) for a in p[1:1 + k]]
            if set(order) != set(lams):
                raise Refuse("an interface of %s whose premise does not cover its array arguments" % head_of(p))
            new_p = ["@inst", p[0], [lams[x] for x in order]] + p[1 + k:]
            rest[rest.index(p)] = new_p
            if any(mentions(b, set(key(a) for a in p[1:1 + k])) for b in rest if b is not new_p) or \
                    any(mentions(h, set(key(a) for a in p[1:1 + k])) for h in c.head):
                raise Refuse("an interface whose instance arrays occur outside it")
            lam_count += len(lams)
            kept.append(Clause([v for v in c.vars if key(v[0]) not in {key(a) for a in p[1:1 + k]}], rest, c.head))
            continue
        # a universal of P' that the premise does not instantiate (an operation's universal, which a use of a definition
        # checked once inside the operation's scope passes on: P' and Q both depend on it) stays itself: the clause
        # holds for every value of it, and at each value the interface is exact as below (P' is monotone in the
        # universals the premise instantiates, for every value of the others)
        if not lams or not set(lams) <= set(inst.deps[head_of(p)]):
            raise Refuse("an interface of %s whose premise does not cover its dependency set" % head_of(p))
        rest[rest.index(p)] = ["@inst", p[0], [lams[x] if x in lams else ["@U", quote(x)]
                                               for x in inst.deps[head_of(p)]]] + p[1:]
        lam_count += len(lams)
        kept.append(Clause(c.vars, rest, c.head))
    clauses = kept

    # the dependent unknowns' applications in the clauses checked once take their universals explicitly
    def explicit(e):
        if isinstance(e, str) or not e:
            return e
        if head_of(e) == "@inst":
            return e
        if head_of(e) in inst.dependent:
            return [e[0]] + [quote(x) for x in inst.deps[head_of(e)]] + [explicit(t) for t in e[1:]]
        return [explicit(x) for x in e]

    clauses = [Clause(c.vars, [explicit(b) for b in c.body], [explicit(h) for h in c.head]) for c in clauses]
    for c in clauses:
        for l in c.body + c.head:
            if not (head_of(l) in unk or head_of(l) == "@inst") and mentions(l, unk):
                raise Refuse("an unknown below a connective: %s" % show(l)[:120])

    def head_atom(c):
        hs = [h for h in c.head if head_of(h) in unk]
        if len(hs) > 1:
            raise Refuse("a clause with %d unknowns in its head" % len(hs))
        return hs[0] if hs else None

    defs = {}
    for c in clauses:
        h = head_atom(c)
        if h is not None:
            defs.setdefault(head_of(h), []).append(c)

    # 2. resolution of the client predicates that occur only in goal bodies
    used_in_lambda = set()
    for c in clauses:
        for b in c.body:
            if head_of(b) == "@inst":
                for lam in b[2]:
                    used_in_lambda.add(key(lam[1]))
    resolved = 0
    changed = True
    while changed:
        changed = False
        for q in sorted(inst.others):
            if q in used_in_lambda or q not in defs:
                continue
            occ = [c for c in clauses if any(head_of(b) == q for b in c.body)]
            if not occ or any(head_atom(c) is not None for c in occ):
                continue
            if any(any(head_of(b) == q for b in d.body) for d in defs[q]):
                continue  # recursive
            new = []
            for c in clauses:
                if c in defs[q]:
                    continue
                if c not in occ:
                    new.append(c)
                    continue
                todo = [c]
                while todo:
                    g = todo.pop()
                    at = next((b for b in g.body if head_of(b) == q), None)
                    if at is None:
                        new.append(g)
                        continue
                    for d in defs[q]:
                        d2 = d.copy()
                        h = head_atom(d2)
                        eqs = [["=", a, t] for a, t in zip(h[1:], at[1:])]
                        body = [b for b in g.body if b is not at] + d2.body + eqs + \
                            [neg(x) for x in d2.head if x is not h]
                        todo.append(Clause(g.vars + d2.vars, body, list(g.head)))
            clauses = new
            defs = {}
            for c in clauses:
                h = head_atom(c)
                if h is not None:
                    defs.setdefault(head_of(h), []).append(c)
            resolved += 1
            changed = True

    # 3. least models of the other unknowns, by unfolding.  An environment binds each universal to an instance
    #    (K, context terms): the universal is the array  lambda a. K(context, a).  The least model of an unknown is
    #    computed once per (unknown, the instances' K names and context lengths) as a template over fresh parameters
    #    (its arguments, then each instance's context), so the same question is not unfolded twice.  Unknowns that
    #    depend on themselves (a use's instance read by its own continuation, a recursive client) are solved by
    #    Kleene iteration from false, rounds of the whole computation, until every template on a cycle is
    #    equivalent (by Z3) to the previous round's; a cycle that has not converged after MAX_ROUNDS refuses under
    #    sigma=lfp and falls back to a model of SPEC under sigma=auto (below).  Converged means the least fixpoint:
    #    the rounds start from false and the operator is monotone.
    MAX_ROUNDS = 8
    MAX_DEPTH = 60
    fixed = {}  # other unknown -> (params, formula): s given rather than computed (the SPEC model)
    deadline = [None]

    # An environment binds each universal of the unknown being unfolded to an instance (K, context terms, K's own
    # environment): the universal is the relation  lambda a. K(context, a).  K is an other unknown (its environment
    # empty) or, for a use inside a definition checked once (polymorphic recursion), a dependent unknown of that
    # definition, whose own universals are bound by the third component.  SELF binds a universal to itself: the
    # least model is then a formula over the universal, as at the top of a definition checked once.
    SELF = ("@self", [], {})

    def envrepr(env, xs):
        out = []
        for x in xs:
            kname, ctx, kenv = env.get(x, SELF)
            out.append((x, kname, len(ctx), envrepr(kenv, inst.deps.get(kname, [])) if kenv else ()))
        return tuple(out)

    def envkey(p, env):
        # the shape of the environment only: every context term, an instance's own environment's included, is made
        # a parameter of the template (parametrize below)
        return envrepr(env, inst.deps.get(p, []))

    def parametrize(entry):
        """(the entry with each context term replaced by a fresh parameter, the parameters, the terms), recursively
        through an instance's own environment, in one fixed order"""
        kname, ctx, kenv = entry
        if kname == "@self":
            return entry, [], []
        cps = [[fresh("c"), srt] for srt in inst.sorts[kname][:len(ctx)]]
        params, actual, newk = list(cps), list(ctx), {}
        for y in inst.deps.get(kname, []):
            ne, ps, acts = parametrize(kenv.get(y, SELF))
            newk[y] = ne
            params += ps
            actual += acts
        return (kname, [c for c, _ in cps], newk), params, actual

    def ctx_of(entry):
        """the terms parametrize(entry) replaces, in its order"""
        kname, ctx, kenv = entry
        if kname == "@self":
            return []
        out = list(ctx)
        for y in inst.deps.get(kname, []):
            out += ctx_of(kenv.get(y, SELF))
        return out

    def least(p, args, env, depth=0, stack=()):
        if p in fixed:
            params, body = fixed[p]
            return subst(body, {key(q): a for (q, _), a in zip(params, args)})
        if deadline[0] is not None and time.time() > deadline[0]:
            raise Budget()
        if depth > MAX_DEPTH:
            raise Refuse("unfolding deeper than %d" % MAX_DEPTH)
        k = (p, envkey(p, env))
        ctx_terms = [t for x in inst.deps.get(p, []) for t in ctx_of(env[x])]  # SELF has none
        if k in stack:
            # a cycle: this round reads the previous round's approximation
            cyc.add(k)
            params, body = approx.get(k, (None, "false"))
            if params is None:
                return "false"
            return subst(body, {key(q): a for (q, _), a in zip(params, list(args) + ctx_terms)})
        if k not in memo:
            if TRACE:
                print("least %s depth=%d stack=%d memo=%d" % (k, depth, len(stack), len(memo)), file=sys.stderr)
            sig = inst.sorts[p]
            params = [[fresh("p"), s] for s in sig]
            env_t, cparams = {}, []
            for x in inst.deps.get(p, []):
                ne, ps, _ = parametrize(env[x])
                env_t[x] = ne
                cparams += ps
            disjuncts = []
            for d in defs.get(p, []):
                d2 = d.copy()
                h = head_atom(d2)
                # a dependent head carries its universals first
                hargs = h[1 + len(inst.deps[p]):] if p in inst.dependent else h[1:]
                parts = [["=", q, a] for (q, _), a in zip(params, hargs)]
                parts += [neg(x) for x in d2.head if x is not h]
                st = stack + (k,)
                for b in d2.body:
                    hb = head_of(b)
                    if hb == "@inst":
                        q = key(b[1])
                        env2 = {x: env_t.get(key(spec[1]), SELF) if spec[0] == "@U" else
                                (key(spec[1]), [beta(t, env_t, depth, st) for t in spec[2:]],
                                 {y: env_t.get(y, SELF) for y in inst.deps.get(key(spec[1]), [])})
                                for x, spec in zip(inst.deps[q], b[2])}
                        parts.append(least(q, b[3:], env2, depth + 1, st))
                    elif hb in inst.dependent:
                        env2 = {x: env_t.get(key(u), SELF) for x, u in zip(inst.deps[hb], b[1:])}
                        parts.append(least(hb, b[1 + len(inst.deps[hb]):], env2, depth + 1, st))
                    elif hb in inst.others:
                        parts.append(least(hb, b[1:], {}, depth + 1, st))
                    else:
                        parts.append(b)
                f = beta(conj(parts), env_t, depth, st)
                disjuncts.append(["exists", d2.vars, f] if d2.vars else f)
            body = zb.simplify(params + cparams, disj(disjuncts))
            if TRACE:
                print("  -> %s: %d chars" % (p, len(show(body))), file=sys.stderr)
            memo[k] = (params + cparams, body)
        params, body = memo[k]
        return subst(body, {key(q): a for (q, _), a in zip(params, list(args) + ctx_terms)})

    def beta(e, env, depth, stack):
        """Replace each application X(t) of a universal bound in env to (K, context) by K's least model at
        (context, t)."""
        if isinstance(e, str) or not e:
            return e
        h = head_of(e)
        if h in env:
            kname, ctx, kenv = env[h]
            if kname == "@self":
                return [e[0]] + [beta(t, env, depth, stack) for t in e[1:]]
            return least(kname, list(ctx) + [beta(t, env, depth, stack) for t in e[1:]], kenv, depth + 1, stack)
        return [beta(x, env, depth, stack) for x in e]

    def lam(spec):
        if spec[0] == "@U":
            return spec[1]  # a universal passed on: the array argument is the universal itself
        kname, ctx = key(spec[1]), list(spec[2:])
        sig = inst.sorts[kname]
        params = [[fresh("a"), s] for s in sig[len(ctx):]]
        body = least(kname, ctx + [v for v, _ in params], {y: SELF for y in inst.deps.get(kname, [])})
        for v, s in reversed(params):
            body = ["lambda", [[v, s]], body]
        return body

    # 4. substitute, keep what mentions a dependent unknown, check the rest
    def close(e):
        if isinstance(e, str) or not e:
            return e
        h = head_of(e)
        if h == "@inst":
            return [e[1]] + [lam(spec) for spec in e[2]] + [close(t) for t in e[3:]]
        if h in inst.others:
            substituted.add(h)
            return least(h, e[1:], {})
        return [close(x) for x in e]

    def same(t1, t2):
        (p1, b1), (p2, b2) = t1, t2
        vs = [[fresh("q"), s] for _, s in p1]
        f1 = subst(b1, {key(q): v for (q, _), v in zip(p1, [v for v, _ in vs])})
        f2 = subst(b2, {key(q): v for (q, _), v in zip(p2, [v for v, _ in vs])})
        return zb.valid(Clause(vs, [], [["=", f1, f2]]))[0]

    # SPEC(PHI): the clauses of PHI with every dependent unknown specialised at the instances it is used with, a
    # first-order Horn system over the other unknowns and one predicate per (dependent unknown, instances).  Each
    # specialised predicate S takes the dependent unknown's own arguments and then each instance's context; in its
    # defining clauses (the clauses checked once, copied) an application X(t) of a universal bound to the instance
    # (K, context) becomes K(context, t).  The clauses that keep a universal free and do not define a dependent
    # unknown (an assertion inside the definition checked once) have no counterpart in SPEC: `free` counts them,
    # except a clause in which every universal occurs at a monotone place: applied positively in the body (a literal
    # X(t) of the body, or `X(t) = false` in the head), or as a universal argument of a dependent unknown in the body.
    # Its body is then monotone in the universals (a dependent unknown's least model is, by E), its head does not
    # mention them, so it holds for every interpretation of the universals exactly when it holds at the largest one,
    # the full relation: it is put into SPEC with every universal read as `true` (the instance TOP), and `top` counts
    # these.
    TOP = ("@top", [])

    def monotone_in_unis(c):
        unis = set(inst.unis)
        for side, lits in (("body", c.body), ("head", c.head)):
            for l in lits:
                if not mentions(l, unis):
                    continue
                if side == "body" and head_of(l) in inst.dependent:
                    n = len(inst.deps[head_of(l)])
                    if all(isinstance(a, str) and key(a) in unis for a in l[1:1 + n]) and \
                            not any(mentions(t, unis) for t in l[1 + n:]):
                        continue
                    return False
                neg_l = head_of(l) == "not" and len(l) == 2
                u = uni_lit(l[1] if neg_l else l)
                if u is None or any(mentions(t, unis) for t in u[1]):
                    return False
                if u[2] != (side == "body") ^ neg_l:
                    return False
        return True

    def spec_system(drop_kept_goals):
        names, sorts_of, todo, out_c = {}, {}, [], []
        free = [0]
        top = [0]

        # An instance bound to a universal is (K, context) for an unknown K with no dependency set, or
        # (S, context, tail) for a dependent K read in the copy at the assignment of its own universals: S is K's
        # specialised predicate there and tail the context terms of that assignment, which S takes after K's own
        # arguments.  An application X(t) becomes K(context, t), or S(context, t, tail).
        tail_sorts = {}

        def ctx_sorts(entry):
            if len(entry) == 3:
                return tail_sorts[entry[0]][0][:len(entry[1])] + tail_sorts[entry[0]][1]
            return inst.sorts.get(entry[0], [])[:len(entry[1])]

        def ctx_terms(entry):
            return list(entry[1]) + (list(entry[2]) if len(entry) == 3 else [])

        def sname(p, env):
            k = (p, tuple((x, env[x][0], len(env[x][1])) for x in inst.deps[p]))
            if k not in names:
                names[k] = "|#spec%d|" % len(names)
                sorts_of[names[k]] = list(inst.sorts[p]) + [s for x in inst.deps[p] for s in ctx_sorts(env[x])]
                todo.append((k, p, env))
            return names[k]

        def dep_instance(kname, ctx, env):
            """the entry of an instance K that is a dependent unknown: K read at the copy's assignment of K's own
            universals (Definition SPEC's rule for a dependent atom), so K's universals must all be assigned here"""
            if any(y not in env for y in inst.deps[kname]):
                raise Refuse("SPEC: an instance %s that depends on a universal the enclosing copy does not assign: "
                             "not handled" % kname)
            envk = {y: env[y] for y in inst.deps[kname]}
            sk = sname(kname, envk)
            tail_sorts[sk] = (list(inst.sorts[kname]), [s for y in inst.deps[kname] for s in ctx_sorts(envk[y])])
            return (sk, ctx, [t for y in inst.deps[kname] for t in ctx_terms(envk[y])])

        def betas(e, env):
            if isinstance(e, str) or not e:
                return e
            h = head_of(e)
            if h in env:
                kname, ctx = env[h][:2]
                if kname == TOP[0]:
                    return "true"
                if len(env[h]) == 3:
                    return [kname] + list(ctx) + [betas(t, env) for t in e[1:]] + list(env[h][2])
                sorts_of.setdefault(quote(kname), list(inst.sorts[kname]))
                return [quote(kname)] + list(ctx) + [betas(t, env) for t in e[1:]]
            return [betas(x, env) for x in e]

        def lit(b, env):
            hb = head_of(b)
            if hb == "@inst":
                q = key(b[1])
                # an instance that is a dependent unknown is posed only when every universal it depends on is one
                # this interface passes on (an operation's universal, assigned by the enclosing copy): K is then read
                # at that same assignment.  Any other dependent instance (polymorphic recursion: K depends on the
                # definition's own universals) would unfold copies without end, and is refused
                passed = {key(spec[1]) for spec in b[2] if spec[0] == "@U"}
                if any(key(spec[1]) in inst.dependent and not set(inst.deps[key(spec[1])]) <= passed
                       for spec in b[2] if spec[0] != "@U"):
                    raise Refuse("SPEC: an instance that is a dependent unknown (polymorphic recursion): not handled")
                # a universal passed on (an operation's, used inside its scope) takes the instance the enclosing
                # copy assigns to it: the clause is the explicit instantiation of a predicate that depends on that
                # universal, read at the copy's assignment as every other clause of the copy is.  Outside a copy
                # that assigns it (a clause kept as it is) it stays second-order, which SPEC cannot pose
                if any(spec[0] == "@U" and key(spec[1]) not in env for spec in b[2]):
                    raise Refuse("SPEC: an interface that passes a universal on outside a copy that instantiates it: "
                                 "not handled")
                env2 = {x: (env[key(spec[1])] if spec[0] == "@U" else
                            dep_instance(key(spec[1]), [betas(t, env) for t in spec[2:]], env)
                            if key(spec[1]) in inst.dependent else
                            (key(spec[1]), [betas(t, env) for t in spec[2:]]))
                        for x, spec in zip(inst.deps[q], b[2])}
                return [sname(q, env2)] + [betas(t, env) for t in b[3:]] + \
                    [t for x in inst.deps[q] for t in ctx_terms(env2[x])]
            if hb in inst.dependent:
                n = len(inst.deps[hb])
                env2 = {x: env[key(u)] for x, u in zip(inst.deps[hb], b[1:1 + n])}
                return [sname(hb, env2)] + [betas(t, env) for t in b[1 + n:]] + \
                    [t for x in inst.deps[hb] for t in ctx_terms(env2[x])]
            if hb in inst.others:
                sorts_of.setdefault(quote(hb), list(inst.sorts[hb]))
                return b
            return betas(b, env)

        def emit(vs, body, head):
            # an atom written `(= true A)` or `(= false A)` (as the printer writes a universal's literal) is moved to
            # its side of the implication, so that every predicate application is an atom of the Horn clause
            def atom(e):
                if head_of(e) == "=" and len(e) == 3 and e[1] in ("true", "false") and not isinstance(e[2], str):
                    return e[2], e[1] == "true"
                if head_of(e) == "not":
                    return e[1], False
                return e, True
            b2, h2 = [], []
            for b in body:
                a, pos = atom(b)
                (b2 if pos else h2).append(a)
            for h in head:
                a, pos = atom(h)
                (h2 if pos else b2).append(a)
            out_c.append(Clause(vs, b2, h2))

        for c in clauses:
            h = head_atom(c)
            if h is not None and head_of(h) in inst.dependent:
                continue  # checked once: copied per instance below
            env0 = {}
            if mentions(c.body + c.head, set(inst.unis)):
                if not monotone_in_unis(c):
                    free[0] += 1
                    if TRACE:
                        print("SPEC free clause: %s" % show(c.formula())[:3000], file=sys.stderr)
                    continue
                env0 = {u: TOP for u in inst.unis}
                top[0] += 1
            if h is None and drop_kept_goals and mentions(c.body, inst.dependent | {"@inst"}):
                continue
            emit(c.vars, [lit(b, env0) for b in c.body], [lit(x, env0) for x in c.head])
        while todo:
            k, p, env = todo.pop()
            for d in defs.get(p, []):
                d2 = d.copy()
                h = head_atom(d2)
                cps, env_t = [], {}
                for x in inst.deps[p]:
                    ps = [[fresh("c"), s_] for s_ in ctx_sorts(env[x])]
                    cps += ps
                    vs_ = [v for v, _ in ps]
                    n_ctx = len(env[x][1])
                    env_t[x] = (env[x][0], vs_[:n_ctx], vs_[n_ctx:]) if len(env[x]) == 3 else (env[x][0], vs_)
                hargs = h[1 + len(inst.deps[p]):]
                head = [names[k]] + [betas(t, env_t) for t in hargs] + [v for v, _ in cps]
                emit(d2.vars + cps, [lit(b, env_t) for b in d2.body],
                     [head] + [betas(x, env_t) for x in d2.head if x is not h])
        return out_c, sorts_of, (free[0], top[0])

    def spec_model(drop_kept_goals):
        """(answer, model: name -> (params, formula), the system, its predicates' sorts, free)."""
        sys_c, sorts_of, free = spec_system(drop_kept_goals)
        text = zb.prelude + "".join("(declare-fun %s (%s) Bool)\n" % (n, " ".join(show(x) for x in ss))
                                    for n, ss in sorts_of.items())
        text += "".join("(assert %s)\n" % show(c.formula()) for c in sys_c)
        if os.environ.get("DQSMALL_SPEC_DUMP"):
            with open(os.environ["DQSMALL_SPEC_DUMP"] + (".nokept" if drop_kept_goals else "") + ".smt2", "w") as f:
                f.write("(set-logic HORN)\n" + text + "(check-sat)\n")
        if SPEC_CLI:
            return spec_model_cli(text, sys_c, sorts_of, free)
        s_ = z3.SolverFor("HORN")
        s_.set("timeout", SPEC_MS)
        # Z3's Horn preprocessing (slicing and inlining) rewrites the system and rebuilds the predicates'
        # interpretations afterwards, and a model read back through it is not trusted: the rule CoAR's Spacer backend
        # applies whenever it reads a solution or a counterexample (all three transformations off).  Seen here: on a
        # SPEC of the per-operation encoding of choose_sum the rebuilt model (an existential over the inlined
        # arguments) violated a goal under Z3 4.15.2, 4.15.4, 5.1.0, 5.3.2 and 5.4.0.  The clause-by-clause
        # re-verification below stays: it is what a label rests on
        s_.set("xform.slice", False)
        s_.set("xform.inline_linear", False)
        s_.set("xform.inline_eager", False)
        s_.add(z3.parse_smt2_string(text))
        r = s_.check()
        if r != z3.sat:
            return str(r), None, sys_c, sorts_of, free, text
        m = s_.model()
        model = {}
        decls = {d.name(): d for d in m.decls()}
        for n, ss in sorts_of.items():
            params = [[fresh("p"), x] for x in ss]
            d = decls.get(key(n))
            if d is None:
                model[n] = (params, "false")  # absent from the model: the solver chose the empty relation
                continue
            pre = zb.prelude + "".join("(declare-const %s %s)\n" % (v, show(x)) for v, x in params)
            args = [z3.parse_smt2_string(pre + "(assert (= %s %s))" % (v, v))[0].arg(0) for v, _ in params]
            # the interpretation is a function of its arguments: Var(i) stands for the i-th one.  (Not m.eval of an
            # application to fresh constants: model completion would give the constants values.)
            fi = m[d]
            if isinstance(fi, z3.FuncInterp):
                val = z3.substitute_vars(fi.else_value(), *args) if args else fi.else_value()
                for i in reversed(range(fi.num_entries())):
                    e = fi.entry(i)
                    cond = z3.And(*[a == e.arg_value(j) for j, a in enumerate(args)])
                    val = z3.If(cond, e.value(), val)
            else:
                val = fi if not args else z3.substitute_vars(fi, *args)
            val = z3.simplify(val)
            model[n] = (params, inline_lets(parse(val.sexpr())[0]))
        return "sat", model, sys_c, sorts_of, free, text

    def spec_model_cli(text, sys_c, sorts_of, free):
        """spec_model's answer from the Z3 executable SPEC_CLI on the same system text, with the same three Horn
        preprocessing steps off, the model read from its `(get-model)`.  Which solver found a model does not matter for
        what rests on it: the model is re-verified clause by clause (check_model) exactly as one from the bindings.
        An interpretation that names a function the model does not define is kept as printed, so its clauses fail
        that re-verification rather than pass by a guess."""
        with tempfile.TemporaryDirectory() as d:
            f_ = os.path.join(d, "spec.smt2")
            with open(f_, "w") as f:
                f.write("(set-logic HORN)\n" + text + "(check-sat)\n(get-model)\n")
            cmd = [SPEC_CLI, "-smt2", "fp.xform.slice=false", "fp.xform.inline_linear=false",
                   "fp.xform.inline_eager=false"]
            if SPEC_MS > 0:
                cmd.append("-T:%d" % max(1, SPEC_MS // 1000))
            r = subprocess.run(cmd + [f_], capture_output=True, text=True)
        out = r.stdout.strip()
        ans = out.split("\n", 1)[0].strip() if out else ""
        if ans not in ("sat", "unsat"):
            return "unknown", None, sys_c, sorts_of, free, text
        if ans == "unsat":
            return "unsat", None, sys_c, sorts_of, free, text
        es = parse(out.split("\n", 1)[1])
        defs = es[0] if es and isinstance(es[0], list) else []
        if defs and defs[0] == "model":  # older Z3 versions print (model (define-fun ...) ...)
            defs = defs[1:]
        model = {}
        for e in defs:
            if not (isinstance(e, list) and len(e) == 5 and e[0] == "define-fun"):
                continue
            n = quote(key(e[1]))
            if n not in sorts_of:
                continue
            params = [[fresh("p"), x] for _, x in e[2]]
            body = subst(inline_lets(e[4]), {key(v): q for (v, _), (q, _) in zip(e[2], params)})
            model[n] = (params, body)
        for n, ss in sorts_of.items():
            if n not in model:
                model[n] = ([[fresh("p"), x] for x in ss], "false")  # absent: the empty relation, as above
        return "sat", model, sys_c, sorts_of, free, text

    def check_model(model, sys_c):
        """Every clause of the system valid with the model substituted (Z3): (passed, failed)."""
        ok = bad = 0
        for c in sys_c:
            def sub(e):
                if isinstance(e, str):
                    if quote(key(e)) in model and not model[quote(key(e))][0]:
                        return model[quote(key(e))][1]
                    return e
                if e and isinstance(e[0], str) and quote(key(e[0])) in model:
                    params, body = model[quote(key(e[0]))]
                    return subst(body, {key(q): sub(a) for (q, _), a in zip(params, e[1:])})
                return [sub(x) for x in e]
            c2 = Clause(c.vars, [sub(b) for b in c.body], [sub(h) for h in c.head])
            if zb.valid(c2)[0]:
                ok += 1
            else:
                bad += 1
                if TRACE:
                    print("SPEC model fails on %s\n  substituted: %s" % (show(c.formula())[:2000],
                                                                       show(c2.formula())[:2000]), file=sys.stderr)
        return ok, bad

    def check_refutation(text, sys_c, sorts_of):
        """Re-verify Z3's refutation of SPEC(PHI) in this script's own terms: `verified:N` when every step of a ground
        derivation of false re-verifies (N steps), else `failed:<why>`.

        Z3's Horn engine is run again with proofs on, and its proof is read as a hyper-resolution DAG whose nodes
        conclude ground facts P(t).  Each step that the derivation of a goal needs is checked against SPEC's clauses as
        this script built them, not against the formula Z3 asserted: some clause C = (forall v. B_pred /\ B_c =>
        H_pred \/ H_c) with H_pred the step's conclusion (none for a goal, which Z3 renames `query!N`) and B_pred's
        predicates those of the step's premises; Z3 finds v0 with the arguments of B_pred equal to the premises', of
        H_pred to the conclusion's, B_c true and H_c false, and the ground instance at v0 is then checked VALID by Z3
        (an element of an uninterpreted sort in a fact, Z3's `S!val!k`, is read as a free constant, so the instance
        must hold for every value of it).  A valid ground instance whose premises are derived facts derives its
        conclusion in every model, so a re-verified goal step shows SPEC(PHI), hence PHI, unsatisfiable.  Z3's
        preprocessing that renames or merges predicates is off (inlining, slicing), so the facts name SPEC's own
        predicates."""
        preds = {key(n) for n in sorts_of}
        try:
            ctx = z3.Context(proof=True)
            s_ = z3.SolverFor("HORN", ctx=ctx)
            s_.set("timeout", SPEC_MS)
            s_.set("xform.inline_linear", False)
            s_.set("xform.inline_eager", False)
            s_.set("xform.slice", False)
            s_.add(z3.parse_smt2_string(text, ctx=ctx))
            r = s_.check()
            if r != z3.unsat:
                return "failed:with proofs on, Z3 answered %s" % r
            proof = s_.proof()
        except z3.Z3Exception as e:
            return "failed:no proof (%s)" % str(e)[:80]
        consts = {}  # an uninterpreted element's printed name -> (fresh constant, sort)

        def fact_of(e):
            """The fact a z3 atom states, as (predicate, [argument S-expressions])."""
            todo = [e]
            while todo:
                t = todo.pop()
                if z3.is_app(t):
                    if t.num_args() == 0 and "!val!" in t.decl().name() and t.sexpr() not in consts:
                        consts[t.sexpr()] = ("|#smu_%d|" % len(consts), parse(t.sort().sexpr())[0])
                    todo.extend(t.children())
            txt = e.sexpr()
            for k in sorted(consts, key=len, reverse=True):
                txt = txt.replace(k, consts[k][0])
            a = parse(txt)[0]
            if isinstance(a, str):
                return key(a), []
            return key(a[0]), a[1:]

        def holds(vs, f):
            """f over the variables vs, every free constant declared: (valid, sat model or None)."""
            pre = zb.prelude + "".join("(declare-const %s %s)\n" % (n, show(srt)) for n, srt in consts.values())
            pre += "".join("(declare-const %s %s)\n" % (v, show(srt)) for v, srt in vs)
            e = z3.And(*z3.parse_smt2_string(pre + "(assert %s)\n" % show(f)))
            return e

        side_facts, in_progress, verified = {}, set(), {}

        def side_fact_ok(fact):
            """A body atom Z3's proof does not list as a premise (its preprocessing drops an atom whose predicate
            is true wherever the clause applies): its ground instance must itself be derived, by a step with no
            premises of Z3's (a clause whose other body atoms are such facts in turn)."""
            k = (fact[0], show(fact[1]))
            if k not in side_facts:
                if k in in_progress:
                    return False
                in_progress.add(k)
                side_facts[k] = step_ok(fact, [])
                in_progress.discard(k)
                if TRACE and not side_facts[k]:
                    print("SPEC refutation side fact not derived: %s %s" % k, file=sys.stderr)
            return side_facts[k]

        def ground(e, bound):
            return not mentions(e, bound)

        def step_ok(concl, prems):
            """A clause of SPEC of which (concl <= prems and the facts its other body atoms state) is a valid ground
            instance, those other facts derived in turn."""
            hp, hargs = concl
            goal = hp.startswith("query!")
            for c0 in sys_c:
                hs = [h for h in c0.head if head_of(h) in preds]
                bs = [b for b in c0.body if head_of(b) in preds]
                if (goal and hs) or (not goal and [head_of(h) for h in hs] != [hp]):
                    continue
                avail = [head_of(b) for b in bs]
                if any(avail.count(q) < [p for p, _ in prems].count(q) for q, _ in prems):
                    continue
                c = c0.copy()
                hs = [h for h in c.head if head_of(h) in preds]
                bs = [b for b in c.body if head_of(b) in preds]
                side = [b for b in c.body if head_of(b) not in preds] + \
                    [neg(h) for h in c.head if head_of(h) not in preds]
                head_eq = [] if goal else [["=", a, t] for a, t in zip(hs[0][1:], hargs)]
                # every injective assignment of the premises to body atoms of the same predicate (few: a body repeats
                # a predicate at most a handful of times); the body atoms left over are side facts
                cands = [[i for i, b in enumerate(bs) if head_of(b) == q] for q, _ in prems]
                assigns = (a for a in itertools.product(*cands) if len(set(a)) == len(a))
                for assign in itertools.islice(assigns, 200):
                    eqs = [["=", a, t] for j, i in enumerate(assign) for a, t in zip(bs[i][1:], prems[j][1])]
                    f = conj(eqs + head_eq + side)
                    try:
                        sv = z3.Solver()
                        sv.set("timeout", 20000)
                        e = holds(c.vars, f)
                        sv.add(e)
                        # the witness is searched first with the facts' uninterpreted elements pairwise distinct, so
                        # that each value in the model names one of them (only the search assumes it; the ground
                        # instance below is checked for every value of them)
                        by_sort = {}
                        for n, srt in consts.values():
                            by_sort.setdefault(show(srt), []).append(n)
                        dist = [["distinct"] + ns for ns in by_sort.values() if len(ns) > 1]
                        sv.push()
                        if dist:
                            sv.add(holds([], conj(dist)))
                        r1 = sv.check()
                        if r1 != z3.sat:
                            sv.pop()
                            if not dist or sv.check() != z3.sat:
                                continue
                        m = sv.model()
                        # the witness: each clause variable at its value in the model, with an uninterpreted
                        # element read back as the free constant it is the value of (or left a fresh constant)
                        cvals = {}
                        for n, _ in consts.values():
                            d = [x for x in m.decls() if x.name() == key(n)]
                            if d:
                                cvals[m[d[0]].sexpr()] = n
                        w, extra = {}, []
                        for v, srt in c.vars:
                            d = [x for x in m.decls() if x.name() == key(v)]
                            if d:
                                val = m[d[0]]
                            else:
                                # a variable the constraints leave free (one only a side fact mentions): any value
                                cv = z3.parse_smt2_string(zb.prelude + "(declare-const %s %s)\n(assert (= %s %s))\n"
                                                          % (v, show(srt), v, v))[0].arg(0)
                                val = m.eval(cv, model_completion=True)
                            txt = val.sexpr()
                            if "!val!" in txt:
                                if txt in cvals:
                                    w[key(v)] = cvals[txt]
                                    continue
                                nv = fresh("w")
                                extra.append([nv, srt])
                                w[key(v)] = nv
                                continue
                            w[key(v)] = parse(txt)[0]
                        g = subst(f, w)
                        rest = [[v, srt] for v, srt in c.vars if key(v) not in w] + extra
                        sides = [subst(bs[i], w) for i in range(len(bs)) if i not in assign]
                        if not all(ground(x, {key(v) for v, _ in rest}) for x in sides):
                            continue
                        sv2 = z3.Solver()
                        sv2.set("timeout", 20000)
                        sv2.add(z3.Not(holds(rest, ["exists", rest, g] if rest else g)))
                        known = {(q, show(a)) for q, a in prems} | {k for k, v in verified.items() if v}
                        if sv2.check() == z3.unsat and all((head_of(x), show(x[1:])) in known or
                                                           side_fact_ok((head_of(x), x[1:])) for x in sides):
                            return True
                    except z3.Z3Exception as ex:
                        if TRACE:
                            print("SPEC refutation step: Z3 error %s" % str(ex)[:300], file=sys.stderr)
                        continue
            return False

        def premises(n):
            ch = n.children()
            return [x for x in ch[1:-1]]

        failed = []

        def verify(n):
            if n.decl().name() != "hyper-res":
                return False
            concl = fact_of(n.children()[-1])
            k = (concl[0], show(concl[1]))
            if k in verified:
                return verified[k]
            verified[k] = False  # a cycle is not a derivation
            ps = premises(n)
            if not all(verify(q) for q in ps):
                return False
            ok = step_ok(concl, [fact_of(q.children()[-1]) for q in ps])
            verified[k] = ok
            if not ok:
                failed.append(concl[0])
                if TRACE:
                    print("SPEC refutation step not re-verified: %s %s <= %s" % (
                        concl[0], show(concl[1]), "; ".join("%s %s" % (q, show(a)) for q, a in
                                                            (fact_of(x.children()[-1]) for x in ps))),
                          file=sys.stderr)
            return ok

        # the goal steps: hyper-resolutions that conclude a query atom from facts of SPEC's predicates
        goals, seen, stack = [], set(), [proof]
        while stack:
            n = stack.pop()
            if n.get_id() in seen or not z3.is_app(n):
                continue
            seen.add(n.get_id())
            if n.decl().name() == "hyper-res":
                c = n.children()[-1]
                if z3.is_app(c) and c.decl().name().startswith("query!") and \
                        all(not q.children()[-1].decl().name().startswith("query!") for q in premises(n)):
                    goals.append(n)
            stack.extend(x for x in n.children() if z3.is_app(x) and x.sort().name() == "Proof")
        if not goals:
            return "failed:no goal step in the proof"
        for gnode in goals:
            ps = premises(gnode)
            if all(verify(q) for q in ps) and step_ok(("query!", []), [fact_of(q.children()[-1]) for q in ps]):
                return "verified:%d" % (1 + sum(1 for v in verified.values() if v))
        return "failed:a step did not re-verify (%s)" % (failed[0] if failed else "the goal step")

    spec_info = {}
    approx = {}
    lfp_why = None
    if sigma in ("lfp", "auto"):
        if lfp_secs:
            deadline[0] = time.time() + lfp_secs
        try:
            for rnd in range(MAX_ROUNDS):
                memo, cyc, substituted = {}, set(), set()
                out, closed, pending, out_src = [], 0, [], []
                for c in clauses:
                    c2 = Clause(c.vars, [close(b) for b in c.body], [close(h) for h in c.head])
                    if mentions(c2.body + c2.head, inst.dependent):
                        out.append(c2)
                        out_src.append(c)
                    else:
                        pending.append((c, c2))
                if not cyc:
                    break
                if all(k in approx and same(approx[k], memo[k]) for k in cyc):
                    break
                approx = {k: memo[k] for k in memo}
            else:
                lfp_why = "a cycle of unknowns whose least model did not converge in %d rounds" % MAX_ROUNDS
        except Budget:
            lfp_why = "the least model was not computed in %d s" % lfp_secs
        deadline[0] = None
        if lfp_why and sigma == "lfp":
            raise Refuse(lfp_why)
        rounds = rnd + 1 if not lfp_why else 0
    if sigma == "spec" or lfp_why:
        # s from a model of SPEC(PHI); when SPEC(PHI) has none (its goals fail), from a model of SPEC(PHI) without the
        # goals that the small instance keeps (they are posed by the small instance, not by s)
        ans, model, sys_c, sorts_of, free, spec_text = spec_model(False)
        if ans == "unsat":
            spec_info_r = check_refutation(spec_text, sys_c, sorts_of)
            if refute_only:
                raise SpecAnswer("unsat " + spec_info_r)
        elif refute_only:
            raise SpecAnswer(ans)
        spec_info = {"spec": ans, "spec-free": free[0], "spec-top": free[1]}
        if SPEC_CLI:
            spec_info["spec-solver"] = "cli"
        if ans == "unsat":
            spec_info["spec-refutation"] = spec_info_r
        if model is not None:
            okc, badc = check_model(model, sys_c)
            spec_info["spec-model"] = "verified:%d" % okc if badc == 0 else "failed:%d/%d" % (badc, okc + badc)
            if badc:
                # the solver's model does not satisfy SPEC (seen with Z3 4.15.4's Horn engine on a system with list
                # datatypes, where Z3 5.1.0 answers unsat): it is not used
                model = None
        if model is None:
            ans2, model, sys_c2, _, _, _ = spec_model(True)
            spec_info["spec-nokeptgoals"] = ans2
            if model is None:
                raise Refuse("%s; SPEC: %s, and without the kept goals: %s%s" % (
                    lfp_why or "sigma=spec", ans, ans2,
                    "; spec-refutation=" + spec_info["spec-refutation"] if "spec-refutation" in spec_info else ""))
        for n, (params, body) in model.items():
            if key(n) in inst.others:
                fixed[key(n)] = (params, body)
        memo, cyc, substituted = {}, set(), set()
        out, closed, pending, out_src = [], 0, [], []
        for c in clauses:
            c2 = Clause(c.vars, [close(b) for b in c.body], [close(h) for h in c.head])
            if mentions(c2.body + c2.head, inst.dependent):
                out.append(c2)
                out_src.append(c)
            else:
                pending.append((c, c2))
        rounds = 0
    for c, c2 in pending:
        ok, why = zb.valid(c2)
        if not ok:
            raise Refuse("V: a closed clause is not shown valid (%s): %s" % (why, show(c.formula())[:160]))
        closed += 1
    if not out:
        raise Refuse("no clause mentions a dependent unknown")
    out = [tidy(c) for c in out]

    # A client's clause must not mention a universal after the substitution: the whole instance's clients mention
    # none, so a universal there would make the small instance ask more than the whole one (a least model of a
    # definition's unknown substituted at a client without the definition's universals replaced by the client's
    # instances; seen with polymorphic recursion before its definitions' universals were identified).  A client's
    # clause is one that, before the substitution, mentions no universal and no dependent unknown other than the
    # unknown of an explicit instantiation whose instances are clients' predicates.
    unis_set = set(inst.unis)

    def client(c):
        def ok(e):
            if isinstance(e, str) or not e:
                return not (key(e) in unis_set or key(e) in inst.dependent) if isinstance(e, str) else True
            if head_of(e) == "@inst":
                return all(key(spec[1]) in inst.others and all(ok(t) for t in spec[2:]) for spec in e[2]) \
                    and all(ok(t) for t in e[3:])
            return all(ok(x) for x in e)
        return all(ok(l) for l in c.body + c.head)
    for c, c2 in zip(out_src, out):
        if client(c) and mentions(c2.body + c2.head, unis_set):
            raise Refuse("a client clause mentions a universal after the substitution: %s" % show(c2.formula())[:200])

    # H/E on the kept clauses
    he = "ok"
    for c in out:
        hs = [h for h in c.head if head_of(h) in inst.dependent]
        if len(hs) > 1 or any(mentions(h, inst.dependent) for h in c.head if h not in hs):
            he = "fail: a head with several or nested dependent unknowns"
        for h in c.head:
            u = uni_lit(h)
            # a universal in the head of a goal (no unknown in its head: the assertion of a recursive use inside a
            # definition checked once, whose result is the definition's own universal) is not a definition of a
            # dependent unknown, so the least model's monotonicity in the universals does not read it
            if u and u[2] and hs:
                he = "fail: a universal in the head of a clause defining a dependent unknown"
        for b in c.body:
            u = uni_lit(b)
            if u and not u[2]:
                he = "fail: a negated universal in a body"

    unis_used = sorted(x for x in inst.unis if any(mentions(c.body + c.head, {x}) for c in out))
    deps_used = sorted(p for p in inst.dependent if any(mentions(c.body + c.head, {p}) for c in out))
    lines = ["(set-logic DQHORN)"] + [show(d) for d in inst.decls]
    lines += ["(declare-forall-fun %s %s Bool)" % (quote(x), show(inst.unis[x])) for x in unis_used]
    for p in deps_used:
        arrs = [show(inst.array_sort(x)) for x in inst.deps[p]]
        lines.append("(declare-dep-exists-fun %s () (%s) Bool)" % (quote(p), " ".join(arrs + [show(s) for s in inst.sorts[p]])))
    lines += ["(assert %s)" % show(c.formula()) for c in out]
    lines += ["(check-sat)", "(exit)"]
    info = {"universals": len(unis_used), "dependent": len(deps_used), "asserts": len(out), "lambdas": lam_count,
            "closed-valid": closed, "resolved": resolved, "rounds": rounds, "substituted": len(substituted), "he": he,
            "sigma": "lfp" if not fixed else "spec"}
    if inst.sliced:  # universals read at their operation universals' slice (Inst.slice_universals)
        info["sliced"] = len(inst.sliced)
    if inst.unit_dropped:  # universals' one-value arguments dropped (Inst.drop_one_value_positions)
        info["unit-dropped"] = len(inst.unit_dropped)
    info.update(spec_info)
    return "\n".join(lines) + "\n", info


def main(argv):
    sigma, lfp_secs, rest, refute = "auto", 0, [], False
    i = 0
    while i < len(argv):
        if argv[i] == "--sigma" and i + 1 < len(argv) and argv[i + 1] in ("lfp", "spec", "auto"):
            sigma, i = argv[i + 1], i + 2
        elif argv[i] == "--refute-spec":
            refute, sigma, i = True, "spec", i + 1
        elif argv[i] == "--lfp-secs" and i + 1 < len(argv):
            lfp_secs, i = int(argv[i + 1]), i + 2
        elif argv[i].startswith("-"):
            print(__doc__)
            return 2
        else:
            rest.append(argv[i])
            i += 1
    if not rest or len(rest) > 2:
        print(__doc__)
        return 2
    src = rest[0]
    dst = rest[1] if len(rest) == 2 else None
    try:
        text, info = small(open(src).read(), sigma, lfp_secs, refute_only=refute)
    except SpecAnswer as e:
        print("SPEC\t%s\t%s" % (src, e))
        return 0
    except (Refuse, RecursionError) as e:
        print("REFUSED\t%s\t%s" % (src, e))
        return 3
    if dst:
        with open(dst, "w") as f:
            f.write(text)
    else:
        sys.stdout.write(text)
    print("SMALL\t%s\t%s" % (dst or "-", " ".join("%s=%s" % kv for kv in info.items())),
          file=sys.stderr if dst is None else sys.stdout)
    if os.environ.get("DQSMALL_INFO_JSON"):
        with open(os.environ["DQSMALL_INFO_JSON"], "w") as f:
            json.dump(info, f)
    return 0


if __name__ == "__main__":
    # Python randomises the hash of strings per process, and sets of unknown names are iterated in several places
    # here (the cycle points, the dependent unknowns' order of first use), so two runs on one instance could make
    # their fresh names and their Z3 queries in different orders and print different (equivalent) forms; the
    # staleness check compares a fresh derivation with the cached one, so the order is pinned
    if os.environ.get("PYTHONHASHSEED") != "0":
        os.environ["PYTHONHASHSEED"] = "0"
        os.execv(sys.executable, [sys.executable] + sys.argv)
    sys.exit(main(sys.argv[1:]))
