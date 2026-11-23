#!/usr/bin/env python3
"""Check an issy `--encode-muclp` output before it is kept as a `.hes` input of this tree.

issy (github.com/phheim/issy) is pinned at commit c59b2ac09 (2026-11-02).  Its earlier releases
(v3.0 and before) wrote text this reader refuses -- an integer numeral at a real position, a space
inside the parity predicate names, a negative numeral as a bare application argument, a Boolean
connective applied to an int-encoded Boolean, a missing implication -- and fixpoint systems this
reader accepts but that mean another game; up to 2026-11-07 this pass repaired the first three by
respelling.  The pinned issy writes none of them, so the pass no longer edits anything: an output
it accepts is written byte for byte, and an older issy's output that needed a respelling is
refused.  What it does:

  - Refuses an output issy wrote before failing.  issy prints its encoding lazily, so on a
    function its printer does not support (`mod`, for one) it has already written part of the
    file to stdout when it exits with status 1, and the partial file looks like an output.  The
    caller passes issy's exit status; a non-zero one is refused whatever the text.
  - Refuses a text that is not a complete equation list in this format's grammar (the reader's
    lexer and LR(1) grammar, transcribed rule for rule below; the grammar has no conflicts, so any
    derivation found is the reader's).  issy c59b2ac09 writes such a text when it prints a Boolean
    variable bound by a quantifier bare as a formula, `(not qvar0)` with `qvar0 : int`, instead of
    `(qvar0 = 1)`: its printer looks the variable's sort up by depth from the outside while the
    table is indexed from the inside, which goes wrong under nested quantifiers.
  - Refuses a text the reader would not type: an unbound variable, an undefined predicate or a
    wrong arity, an int term against a real one (the reader has no implicit coercion; the pinned
    issy compares an int state variable with a real one bare, `(min <= x)`, unless it carries the
    printer patch that writes the explicit conversion `(to_real min)`, which is read), and an
    integer numeral at a real position, the shape issy up to v3.0 printed.
  - Refuses the two fixpoint systems that read but mean another game than the one encoded: a
    parity encoding whose colour groups are not listed highest colour first, and a co-Buchi
    encoding in the shape issy printed it before the pinned commit.  The reader cannot see either
    (both are well-sorted), so these checks are kept although the pinned issy writes neither;
    the two checks below say why each shape means another game and how it is recognised.

Usage:
  issy_hes_postprocess.py [--issy-status N] [-o OUT] [--report] IN      (IN may be '-')
  issy_hes_postprocess.py --self-test
Exit status: 0 written, 1 refused, 2 usage error.
"""

import argparse
import os
import re
import sys
import tempfile
import threading


class Refused(Exception):
    pass

# ---------------------------------------------------------------- lexer
# The rules of the reader's lexer, in its order.  ocamllex takes the longest match and, among
# matches of equal length, the earliest rule; the same choice is made here.

_ID = r"[a-zA-Z#_][a-zA-Z0-9'_#]*"
_RULES = [
    ('SKIP', r"[ \t\r]+"),
    ('SKIP', r"\n"),
    ('SKIP', r"//[^\n]*?\n"),
    ('COMMENT', r"/\*"),
    ('TT', r"tt"), ('FF', r"ff"), ('TRUE', r"true"), ('FALSE', r"false"),
    ('INT', r"int"), ('BOOL', r"bool"), ('REAL', r"real"),
    ('EQFIX', r"=mu"), ('EQFIX', r"=nu"),
    ('AND', r"/\\"), ('OR', r"\\/"), ('NOT', r"!"), ('NOT', r"not"),
    ('AND', r"and"), ('OR', r"or"), ('IFF', r"<=>"), ('IMPLY', r"=>"),
    ('RCMP', r">=\."), ('RCMP', r">\."), ('RCMP', r"<=\."), ('RCMP', r"<\."),
    ('RADD', r"\+\."), ('RMINUS', r"-\."), ('RMULT', r"\*\."), ('RDIV', r"/\."),
    ('RABS', r"abs\."),
    ('TOREAL', r"to_real"), ('TOREAL', r"int_to_real"),
    ('REALL', r"real\(-?[0-9]+(?:/[0-9]+)?\)"),
    ('MINUS', r"-"), ('ADD', r"\+"), ('MULT', r"\*"),
    ('DIV', r"/"), ('DIV', r"div"), ('MOD', r"%"), ('MOD', r"mod"),
    ('NCMP', r">="), ('NCMP', r">"), ('NCMP', r"<="), ('NCMP', r"<"),
    ('EQ', r"="), ('EQ', r"!="),
    ('COLON', r":"), ('SEMI', r";"),
    ('BINDER', r"forall"), ('BINDER', r"exists"),
    ('WHERE', r"s\.t\."), ('WHERE', r"where"),
    ('DOT', r"\."), ('LPAREN', r"\("), ('RPAREN', r"\)"),
    ('ID', _ID),
    ('REALL', r"(?:0|[1-9][0-9]*)\.[0-9]*"),
    ('INTL', r"0|[1-9][0-9]*"),
]
_COMPILED = [(k, re.compile(p)) for k, p in _RULES]


class Tok:
    __slots__ = ('kind', 'text', 'start', 'end')

    def __init__(self, kind, text, start, end):
        self.kind, self.text, self.start, self.end = kind, text, start, end

    def __repr__(self):
        return f'{self.kind}:{self.text!r}@{self.start}'


def lex(text):
    toks, pos, n = [], 0, len(text)
    while pos < n:
        best = None
        for kind, rx in _COMPILED:
            m = rx.match(text, pos)
            if m and m.end() > pos and (best is None or m.end() > best[1]):
                best = (kind, m.end())
        if best is None:
            raise Refused(f'offset {pos}: unexpected character {text[pos]!r}')
        kind, end = best
        if kind == 'COMMENT':
            close = text.find('*/', end)
            if close < 0:
                raise Refused(f'offset {pos}: unterminated comment')
            pos = close + 2
            continue
        if kind != 'SKIP':
            toks.append(Tok(kind, text[pos:end], pos, end))
        pos = end
    toks.append(Tok('EOF', '', n, n))
    return toks




# ---------------------------------------------------------------- parity equation order
# issy's parity encoding for a max-parity game (the system wins when the largest colour seen
# infinitely often is odd) defines, per location L and colour c >= 1, an alias
#     P_c_L(v1)...(vn): bool =sigma (P_{c-1}_L v1 ... vn);      sigma = nu for odd c, mu for even c
# and P_0_L as the controllable predecessor into P_{col(L)}.  In this format the first equation
# is the outermost fixpoint, so the system means the game's winning region only when the
# colour groups are listed highest colour first (the largest colour outermost, P_0 innermost).
# issy up to v3.0 printed its equations in the order of their names as strings, which puts colour 0
# first (and colour 10 between 1 and 2): the aliases then collapse onto P_0 and the whole system is
# the least fixpoint of the controllable predecessor, "the system can force the play to stop",
# whatever the colours, so any answer is about another game.  The pinned issy lists the colour
# groups highest colour first; an input in the old order is refused, one whose chains are listed
# with colours non-increasing is accepted.
#
# A chain is recognised by its aliases alone (head p_c_L, body exactly the application of
# p_{c-1}_L to the head's parameters in order), so the test does not depend on the spelling of
# the names beyond the colour between underscores.

_COLOUR_SEP = re.compile(r'_(\d+)_')


def _name_splits(name):
    """Every (prefix, colour, location), both non-empty, with name == prefix_colour_location."""
    out = []
    for i in range(1, len(name)):
        m = _COLOUR_SEP.match(name, i)
        if m and m.end() < len(name):
            out.append((name[:i], int(m.group(1)), name[m.end():]))
    return out


def _alias_target(fun):
    """The predicate a definition is an exact alias of (same parameters, in order), or None."""
    _, bs, body = fun
    if not (isinstance(body, tuple) and body[0] == 'app') or len(body[2]) != len(bs):
        return None
    if any(not (a[0] == 'var' and a[1] == b[0]) for a, b in zip(body[2], bs)):
        return None
    return body[1]


def check_parity_order(funs):
    """Refuse a parity chain whose colour groups are not listed highest colour first."""
    chains = {}  # prefix -> colours linked by an alias step
    for f in funs:
        target = _alias_target(f)
        if target is None:
            continue
        for p, c, loc in _name_splits(f[0]):
            if c >= 1 and target == f'{p}_{c - 1}_{loc}':
                chains.setdefault(p, set()).update((c, c - 1))
    for p in sorted(chains):
        order = []
        for name, _, _ in funs:
            for q, c, _ in _name_splits(name):
                if q == p and c in chains[p]:
                    order.append((c, name))
                    break
        for (c1, n1), (c2, n2) in zip(order, order[1:]):
            if c2 > c1:
                raise Refused(f'parity equations listed lower colour first ({n1} before {n2}); the first '
                              f'equation is the outermost fixpoint here, so the system is not the '
                              f'max-parity winning region')


# issy's co-Buchi encoding (the system wins when the play eventually stays in a set S) defines per
# location L an alias  pLFP_L =mu (pGFP_L v...)  and  pGFP_L =nu CPre(...).  The pinned issy lists
# every LFP alias before every GFP equation and steps to pGFP inside S and to pLFP outside it, which
# is the co-Buchi formula  mu X. nu Y. (S /\ CPre(Y)) \/ CPre(X)  with the least fixpoint outermost.
# issy up to v3.0 printed the pair in name order, GFP first: then the alias is the inner equation,
# collapses onto pGFP, and the system is the greatest fixpoint of the controllable predecessor,
# "the play can go on forever" (its branches were also the other way round, which no order
# repairs).  So an LFP-to-GFP alias listed after the GFP equation it names is refused.  The Buchi
# encoding has the alias the other way (pGFP_L =nu (pLFP_L v...)) and is correct with GFP first,
# as issy prints it, so only an LFP-to-GFP alias whose GFP side is not itself an alias back is
# looked at.  The branch direction cannot be read from the text (S is not named in it); the order
# alone tells the two issy versions apart, since no issy printed the old branches LFP first.

def check_cobuechi(funs):
    alias = {f[0]: _alias_target(f) for f in funs}
    position = {f[0]: k for k, f in enumerate(funs)}
    for f in funs:
        target = alias[f[0]]
        if target is None:
            continue
        name = f[0]
        i = name.find('LFP_')
        while i >= 0:
            # A Buchi location whose step is a bare self-loop gives the two predicates as aliases of
            # each other, so the pair is the co-Buchi shape only when the GFP side is a real step.
            if (i > 0 and target == name[:i] + 'GFP_' + name[i + 4:] and alias.get(target) != name
                    and position.get(target, len(funs)) < position[name]):
                raise Refused(f'{name} is an alias of {target} and listed after it: the co-Buchi '
                              f'encoding of issy before 2026-11-02, which does not mean the co-Buchi '
                              f'winning region')
            i = name.find('LFP_', i + 1)


def check_fixpoint_order(funs):
    check_parity_order(funs)
    check_cobuechi(funs)


# ---------------------------------------------------------------- parser
# Recursive descent over the reader's grammar.  Every choice point below has alternatives that
# no input satisfies both of (the grammar is LR(1) without conflicts), and each is decided by
# trying the alternative whose derivation ends in a token the other cannot have.

class _Fail(Exception):
    pass


class Parser:
    def __init__(self, toks):
        self.t = toks
        self.memo = {}

    def peek(self, i):
        return self.t[i].kind

    def expect(self, i, kind):
        if self.t[i].kind != kind:
            raise _Fail(i)
        return i + 1

    def toplevel(self):
        q, i = self.formula(0)
        i = self.expect(i, 'WHERE')
        funs = []
        while True:
            f, i = self.fun(i)
            i = self.expect(i, 'SEMI')
            funs.append(f)
            if self.peek(i) == 'EOF':
                break
        return q, funs

    def bounds(self, i):
        bs = []
        while self.peek(i) == 'LPAREN':
            j = i + 1
            if self.peek(j) != 'ID':
                break
            name = self.t[j].text
            j = self.expect(j + 1, 'COLON')
            k = self.peek(j)
            if k not in ('INT', 'BOOL', 'REAL'):
                raise _Fail(j)
            j = self.expect(j + 1, 'RPAREN')
            bs.append((name, {'INT': 'int', 'BOOL': 'bool', 'REAL': 'real'}[k]))
            i = j
        return bs, i

    def fun(self, i):
        if self.peek(i) != 'ID':
            raise _Fail(i)
        name = self.t[i].text
        bs, i = self.bounds(i + 1)
        i = self.expect(i, 'COLON')
        i = self.expect(i, 'BOOL')
        i = self.expect(i, 'EQFIX')
        body, i = self.formula(i)
        return (name, bs, body), i

    def formula(self, i):
        if self.peek(i) == 'BINDER':
            bs, j = self.bounds(i + 1)
            j = self.expect(j, 'DOT')
            body, j = self.formula(j)
            return ('bind', bs, body), j
        left, i = self.imply(i)
        if self.peek(i) == 'IFF':
            right, i = self.imply(i + 1)
            return ('conn', [left, right]), i
        return left, i

    def imply(self, i):
        left, i = self.or_(i)
        if self.peek(i) == 'IMPLY':
            right, i = self.imply(i + 1)
            return ('conn', [left, right]), i
        return left, i

    def or_(self, i):
        left, i = self.and_(i)
        if self.peek(i) == 'OR':
            right, i = self.or_(i + 1)
            return ('conn', [left, right]), i
        return left, i

    def and_(self, i):
        left, i = self.neg(i)
        if self.peek(i) == 'AND':
            right, i = self.and_(i + 1)
            return ('conn', [left, right]), i
        return left, i

    def neg(self, i):
        if self.peek(i) == 'NOT':
            return self.negparen(i + 1)
        return self.fatom(i)

    def negparen(self, i):
        if self.peek(i) == 'NOT':
            return self.negparen(i + 1)
        i = self.expect(i, 'LPAREN')
        f, i = self.formula(i)
        return f, self.expect(i, 'RPAREN')

    def fatom(self, i):
        # T_bool: T_num PREDSYM T_num -- the only atom followed by a comparison
        try:
            t1, j = self.tnum(i)
            k = self.peek(j)
            if k in ('NCMP', 'RCMP', 'EQ'):
                t2, j = self.tnum(j + 1)
                return ('cmp', {'NCMP': 'num', 'RCMP': 'real', 'EQ': 'eq'}[k], t1, t2), j
        except _Fail:
            pass
        k = self.peek(i)
        if k == 'ID':
            name, j = self.t[i].text, i + 1
            if self.peek(j) == 'LPAREN' and self.peek(j + 1) == 'RPAREN':
                return ('app', name, [], i), j + 2
            args = []
            try:
                a, j = self.argument(j)
            except _Fail:
                # a predicate of no arguments written bare, `(P)`: issy prints a game with no state
                # variable this way, and the reader reads it; a bare variable is refused when typed
                return ('app', name, [], i), j
            args.append(a)
            while True:
                try:
                    a, j2 = self.argument(j)
                except _Fail:
                    break
                args.append(a)
                j = j2
            return ('app', name, args, i), j
        if k in ('TRUE', 'FALSE'):
            return ('const',), i + 1
        i = self.expect(i, 'LPAREN')
        f, i = self.formula(i)
        return f, self.expect(i, 'RPAREN')

    def argument(self, i):
        # An application argument is a T_numatom.  A negative numeral written bare, `-1`, is not one
        # (in this grammar `P -1 x` is `P - (1 x)`); issy up to v3.0 printed negative constants that
        # way, and the pinned issy prints `(0 - 1)`.
        return self.tnumatom(i)

    def tnum(self, i):
        key = i
        if key in self.memo:
            r = self.memo[key]
            if r is None:
                raise _Fail(i)
            return r
        try:
            r = self._addsub(i)
        except _Fail:
            self.memo[key] = None
            raise
        self.memo[key] = r
        return r

    def _addsub(self, i):
        t, i = self._muldiv(i)
        while self.peek(i) in ('ADD', 'MINUS', 'RADD', 'RMINUS'):
            kind = 'real' if self.peek(i) in ('RADD', 'RMINUS') else 'num'
            u, i = self._muldiv(i + 1)
            t = ('op', kind, [t, u])
        return t, i

    def _muldiv(self, i):
        t, i = self._neg(i)
        while self.peek(i) in ('MULT', 'RMULT', 'RDIV', 'DIV', 'MOD'):
            k = self.peek(i)
            kind = {'MULT': 'num', 'RMULT': 'real', 'RDIV': 'real', 'DIV': 'divmod',
                    'MOD': 'divmod'}[k]
            u, i = self._neg(i + 1)
            t = ('op', kind, [t, u])
        return t, i

    def _neg(self, i):
        k = self.peek(i)
        if k == 'MINUS':
            t, i = self._neg(i + 1)
            return ('op', 'num', [t]), i
        if k in ('RMINUS', 'RABS'):
            t, i = self._neg(i + 1)
            return ('op', 'real', [t]), i
        if k == 'TOREAL':
            # an application: its argument is an atom, as for any application in this grammar
            t, i = self.tnumatom(i + 1)
            return ('toreal', t), i
        return self.tnumatom(i)

    def tnumatom(self, i):
        k = self.peek(i)
        if k == 'LPAREN':
            t, j = self.tnum(i + 1)
            return t, self.expect(j, 'RPAREN')
        if k == 'INTL':
            return ('intl', i), i + 1
        if k == 'REALL':
            return ('sort', 'real'), i + 1
        if k in ('TT', 'FF'):
            return ('sort', 'bool'), i + 1
        if k == 'ID':
            return ('var', self.t[i].text, i), i + 1
        raise _Fail(i)


def parse(toks, text):
    p = Parser(toks)
    try:
        return p.toplevel()
    except _Fail as e:
        i = e.args[0]
        tok = toks[i]
        line = text.count('\n', 0, tok.start) + 1
        col = tok.start - (text.rfind('\n', 0, tok.start) + 1) + 1
        what = 'end of input' if tok.kind == 'EOF' else repr(tok.text)
        raise Refused(f'{line}:{col}: syntax error at {what} (not a complete equation list)')
    except RecursionError:
        raise Refused('input nested too deeply for this checker')



# ---------------------------------------------------------------- typing
# The reader types a dot-less numeral as `int` and has no implicit coercion between int and real (only
# the explicit `to_real`, an int argument and a real result), so a file
# whose sorts do not work out is refused by it.  This pass refuses such a file before it is kept, by
# the same constraints with one relaxation that names the defect: every numeral gets a sort variable
# of its own, and a numeral the declared sorts, operators and comparisons force to be real is
# reported as an integer numeral at a real position (what issy up to v3.0 printed, and what this
# pass respelled `n.0` until 2026-11-07) rather than as a bare sort conflict.


class Sorts:
    """Union-find over sort variables; a class may be fixed to int, real or bool."""

    def __init__(self):
        self.parent, self.fixed, self.numeric = [], [], []

    def fresh(self, sort=None):
        self.parent.append(len(self.parent))
        self.fixed.append(sort)
        self.numeric.append(False)
        return len(self.parent) - 1

    def find(self, v):
        while self.parent[v] != v:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def unify(self, a, b, where):
        a, b = self.find(a), self.find(b)
        if a == b:
            return
        fa, fb = self.fixed[a], self.fixed[b]
        if fa and fb and fa != fb:
            raise Refused(f'{where}: sort conflict {fa} against {fb} (the reader has no coercion between int and real)')
        self.parent[b] = a
        self.fixed[a] = fa or fb
        self.numeric[a] = self.numeric[a] or self.numeric[b]

    def sort_of(self, v):
        return self.fixed[self.find(v)]


def infer(query, funs, toks, text):
    S = Sorts()
    cst = {s: S.fresh(s) for s in ('int', 'real', 'bool')}
    sig = {}
    for name, bs, _ in funs:
        if name in sig:
            raise Refused(f'predicate {name} defined twice')
        sig[name] = [s for _, s in bs]
    literals = []   # (token index, sort variable)
    divmods = []    # (sort variable of the node, literal sort variables beneath it)

    def where(i):
        tok = toks[i]
        return f'{text.count(chr(10), 0, tok.start) + 1}:{tok.start - (text.rfind(chr(10), 0, tok.start) + 1) + 1}'

    def term(t, env, lits):
        tag = t[0]
        if tag == 'intl':
            v = S.fresh()
            literals.append((t[1], v))
            lits.append(v)
            return v
        if tag == 'sort':
            return cst[t[1]]
        if tag == 'var':
            if t[1] not in env:
                raise Refused(f'{where(t[2])}: unbound variable {t[1]}')
            return env[t[1]]
        if tag == 'op':
            _, kind, args = t
            v = S.fresh('real' if kind == 'real' else None)
            S.numeric[S.find(v)] = True
            sub = []
            for a in args:
                S.unify(v, term(a, env, sub), 'operator')
            if kind == 'divmod':
                divmods.append((v, sub))
            lits.extend(sub)
            return v
        if tag == 'toreal':
            S.unify(term(t[1], env, lits), cst['int'], 'argument of to_real')
            return cst['real']
        raise AssertionError(t)

    def formula(f, env):
        tag = f[0]
        if tag == 'bind':
            env = dict(env)
            for name, s in f[1]:
                env[name] = cst[s]
            formula(f[2], env)
        elif tag == 'conn':
            for g in f[1]:
                formula(g, env)
        elif tag == 'const':
            pass
        elif tag == 'cmp':
            _, kind, t1, t2 = f
            a, b = term(t1, env, []), term(t2, env, [])
            S.unify(a, b, 'comparison')
            if kind == 'real':
                S.unify(a, cst['real'], 'real comparison')
            elif kind == 'num':
                S.numeric[S.find(a)] = True
        elif tag == 'app':
            _, name, args, i = f
            if name not in sig:
                raise Refused(f'{where(i)}: undefined predicate {name}')
            if len(sig[name]) != len(args):
                raise Refused(f'{where(i)}: {name} applied to {len(args)} arguments, declared with {len(sig[name])}')
            for a, s in zip(args, sig[name]):
                S.unify(term(a, env, []), cst[s], f'argument of {name}')
        else:
            raise AssertionError(f)

    formula(query, {})
    for _, bs, body in funs:
        formula(body, {n: cst[s] for n, s in bs})
    for v in range(len(S.parent)):
        r = S.find(v)
        if S.numeric[r] and S.fixed[r] == 'bool':
            raise Refused('a Boolean term under an arithmetic operator')
    for v, sub in divmods:
        if S.sort_of(v) == 'real' and any(S.sort_of(l) == 'real' for l in sub):
            raise Refused('a numeral forced to real under / or mod')
    return [i for i, v in literals if S.sort_of(v) == 'real']


# ---------------------------------------------------------------- driver

# The parser and the sort inference recurse once per nesting level and once per operand of a chain of
# one connective (`a /\ b /\ c` is right-nested), so an issy output of a few tens of kilobytes can need
# tens of thousands of frames: one Temos game (escalator-bidirectional, 50 KB) and two Syntheos games
# (19-22 MB) exceeded Python's default limit of 1,000 and were refused although the reader reads them.
# The check therefore runs in a thread with a large stack and a recursion limit to match; a file deeper
# than that is still refused, by name, never truncated.
RECURSION_LIMIT = 1_000_000
STACK_BYTES = 1 << 30


def process(text):
    """Return text unchanged if it is a complete, well-sorted equation list whose fixpoint order
    means the game it encodes; raise Refused otherwise.  Runs _process on a deep stack."""
    box = {}

    def work():
        try:
            box['out'] = _process(text)
        except BaseException as e:  # handed back to the caller's thread unchanged
            box['exc'] = e
    old_limit, old_stack = sys.getrecursionlimit(), threading.stack_size()
    sys.setrecursionlimit(RECURSION_LIMIT)
    threading.stack_size(STACK_BYTES)
    try:
        t = threading.Thread(target=work)
        t.start()
        t.join()
    finally:
        threading.stack_size(old_stack)
        sys.setrecursionlimit(old_limit)
    if 'exc' in box:
        raise box['exc']
    return box['out']


def _process(text):
    toks = lex(text)
    query, funs = parse(toks, text)
    check_fixpoint_order(funs)
    forced_real = infer(query, funs, toks, text)
    if forced_real:
        tok = toks[forced_real[0]]
        line = text.count('\n', 0, tok.start) + 1
        raise Refused(f'{line}: integer numeral {tok.text} at a real position ({len(forced_real)} in all), which '
                      f'this reader types as int')
    return text


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('input', nargs='?')
    ap.add_argument('-o', '--output')
    ap.add_argument('--issy-status', type=int, default=0)
    ap.add_argument('--report', action='store_true')
    ap.add_argument('--self-test', action='store_true')
    a = ap.parse_args(argv)
    if a.self_test:
        return self_test()
    if a.input is None:
        ap.print_usage(sys.stderr)
        return 2
    try:
        if a.issy_status != 0:
            raise Refused(f'issy exited with status {a.issy_status}; its output is a partial encoding')
        if a.input == '-':
            text = sys.stdin.buffer.read().decode('utf-8')
        else:
            with open(a.input, 'rb') as f:
                text = f.read().decode('utf-8')
        out = process(text)
    except (Refused, UnicodeDecodeError, OSError) as e:
        print(f'issy_hes_postprocess: refused {a.input}: {e}', file=sys.stderr)
        return 1
    if a.report:
        print(f'issy_hes_postprocess: {a.input}: checked, written unchanged', file=sys.stderr)
    data = out.encode('utf-8')
    if a.output:
        d = os.path.dirname(os.path.abspath(a.output))
        fd, tmp = tempfile.mkstemp(dir=d, prefix='.issy_hes_postprocess.')
        try:
            with os.fdopen(fd, 'wb') as f:
                f.write(data)
            os.replace(tmp, a.output)
        except BaseException:
            os.unlink(tmp)
            raise
    else:
        sys.stdout.buffer.write(data)
    return 0


# ---------------------------------------------------------------- self-test

_CASES = [
    # (name, input, True when accepted unchanged / False when refused)
    ('plain system kept', 'forall (x: real). P x\ns.t.\nP (x: real): bool =nu (0.0 - x) <= 0.0 \\/ P x;\n', True),
    ('comments and spacing kept', '/* c */ forall (x: real).   P x // q\ns.t.\nP (x: real): bool =nu x = 0.0;\n', True),
    ('integer numeral at a real position refused, no longer respelled',
     'forall (x: real). P x\ns.t.\nP (x: real): bool =nu (-1 * (x)) <= 0.0 \\/ P x;\n', False),
    ('integer context kept', 'forall (x: int). P x\ns.t.\nP (x: int): bool =nu (-1 * x) <= 0 /\\ x = 0;\n', True),
    ('literal-only comparison at real kept', 'forall (x: real). P x\ns.t.\nP (x: real): bool =nu 0 = 1 \\/ x = 0.0;\n', True),
    ('int against real refused', 'forall (x: real). forall (n: int). P x n\ns.t.\nP (x: real)(n: int): bool =nu n <= x;\n', False),
    ('int against real through to_real kept', 'forall (x: real). forall (n: int). P x n\ns.t.\nP (x: real)(n: int): bool =nu ((to_real n) + 1.0) <= x \\/ (to_real (n mod 2)) = x \\/ P x (n div 2);\n', True),
    ('int_to_real, the reader\'s own spelling, kept', 'forall (x: real). forall (n: int). P x n\ns.t.\nP (x: real)(n: int): bool =nu int_to_real n <= x;\n', True),
    ('to_real of a real refused', 'forall (x: real). P x\ns.t.\nP (x: real): bool =nu (to_real x) <= x;\n', False),
    ('to_real n + 1 against a real refused: the numeral is int', 'forall (x: real). forall (n: int). P x n\ns.t.\nP (x: real)(n: int): bool =nu to_real n + 1 <= x;\n', False),
    ('unbound variable refused', 'forall (x: real). P x\ns.t.\nP (x: real): bool =nu y = 0.0;\n', False),
    ('arity refused', 'forall (x: real). P x 1.0\ns.t.\nP (x: real): bool =nu x = 0.0;\n', False),
    ('Boolean quantified variable used as a formula refused', 'forall (x: int). P x\ns.t.\nP (x: int): bool =nu (forall (q: int). (not q) \\/ P x);\n', False),
    ('parity name with a space refused', 'forall (x: int). Pred_ 0_l0 x\ns.t.\nPred_ 0_l0 (x: int): bool =mu x >= 0;\n', False),
    ('negative numeral as a bare argument refused', 'forall (x: int). Q -1 x\ns.t.\nQ (a: int)(x: int): bool =nu a = x;\n', False),
    ('negative numeral as issy now prints it', 'forall (x: int). Q (0 - 1) x\ns.t.\nQ (a: int)(x: int): bool =nu a = x \\/ (Q (0 - 2) (x + 1));\n', True),
    ('subtraction kept', 'forall (x: int). Q (x -1) (x - 1)\ns.t.\nQ (a: int)(b: int): bool =nu a -1 <= b /\\ a = -1 /\\ (-1 + (a)) = b;\n', True),
    ('Boolean equation as an equivalence', 'forall (b: int). P b\ns.t.\nP (b: int): bool =nu (b = 1) <=> (not (b = 1)) \\/ P b;\n', True),
    ('implication', 'forall (x: int). P x\ns.t.\nP (x: int): bool =nu (x >= 1 => P (x - 1));\n', True),
    ('truncated', 'forall (x: real). P x\ns.t.\nP (x: real): bool =nu (x = 0.0) /\\ (x <=', False),
    ('no final semicolon', 'forall (x: real). P x\ns.t.\nP (x: real): bool =nu x = 0.0', False),
    ('nullary application', 'forall (x: real). P ()\ns.t.\nP : bool =nu 0 = 0;\n', True),
    ('nullary predicate written bare kept', '(P)\ns.t.\nP: bool =nu (0 = 1) \\/ ((P) /\\ (Q));\nQ: bool =mu (P);\n', True),
    ('nullary predicate applied to an argument refused', '(P)\ns.t.\nP: bool =nu (P 1);\n', False),
    ('bare variable as a formula still refused', 'forall (x: int). P x\ns.t.\nP (x: int): bool =nu (x) \\/ P x;\n', False),
    ('a conjunction chain of 20,000 atoms kept (deeper than the default recursion limit)',
     'forall (x: int). P x\ns.t.\nP (x: int): bool =nu ' + ' /\\ '.join(['(x >= 0)'] * 20000) + ';\n', True),
    ('nesting of 3,000 parentheses kept',
     'forall (x: int). P x\ns.t.\nP (x: int): bool =nu ' + '(' * 3000 + 'x >= 0' + ')' * 3000 + ';\n', True),
    ('parity lowest colour first refused', 'forall (x: int). P_2_a x\ns.t.\nP_0_a (x: int): bool =mu x >= 0 /\\ P_1_a (x + 1);\nP_1_a (x: int): bool =nu (P_0_a x);\nP_2_a (x: int): bool =mu (P_1_a x);\n', False),
    ('parity highest colour first kept', 'forall (x: int). P_2_a x\ns.t.\nP_2_a (x: int): bool =mu (P_1_a x);\nP_1_a (x: int): bool =nu (P_0_a x);\nP_0_a (x: int): bool =mu x >= 0 /\\ P_1_a (x + 1);\n', True),
    ('parity groups interleaved by location kept', 'forall (x: int). P_2_a x\ns.t.\nP_2_a (x: int): bool =mu (P_1_a x);\nP_2_b (x: int): bool =mu (P_1_b x);\nP_1_a (x: int): bool =nu (P_0_a x);\nP_1_b (x: int): bool =nu (P_0_b x);\nP_0_a (x: int): bool =mu P_2_b x;\nP_0_b (x: int): bool =mu P_1_a x;\n', True),
    ('parity colour 10 in name order refused', 'forall (x: int). P_10_a x\ns.t.\nP_0_a (x: int): bool =mu P_1_a x;\nP_1_a (x: int): bool =nu (P_0_a x);\nP_10_a (x: int): bool =mu (P_9_a x);\nP_2_a (x: int): bool =mu (P_1_a x);\nP_9_a (x: int): bool =nu (P_2_a x);\n', False),
    ('parity location with digits', 'forall (x: int). P_1_q_3_b x\ns.t.\nP_0_q_3_b (x: int): bool =mu x = 0;\nP_1_q_3_b (x: int): bool =nu (P_0_q_3_b x);\n', False),
    ('alias across locations is no chain', 'forall (x: int). P_1_a x\ns.t.\nP_0_b (x: int): bool =mu x = 0;\nP_1_a (x: int): bool =nu (P_0_b x);\n', True),
    ('alias with other arguments is no chain', 'forall (x: int). P_1_a x 0\ns.t.\nP_0_a (x: int)(y: int): bool =mu x = y;\nP_1_a (x: int)(y: int): bool =nu (P_0_a y x);\n', True),
    ('buechi pair kept', 'forall (x: int). PredGFP_a x\ns.t.\nPredGFP_a (x: int): bool =nu (PredLFP_a x);\nPredLFP_a (x: int): bool =mu x >= 0 /\\ PredGFP_a x;\n', True),
    ('buechi self-loop location kept', 'forall (x: int). PredGFP_a x\ns.t.\nPredGFP_a (x: int): bool =nu (PredLFP_a x);\nPredGFP_s (x: int): bool =nu (PredLFP_s x);\nPredLFP_a (x: int): bool =mu x >= 0 /\\ PredGFP_s x;\nPredLFP_s (x: int): bool =mu (PredGFP_s x);\n', True),
    ('co-buechi pair in name order refused', 'forall (x: int). PredLFP_a x\ns.t.\nPredGFP_a (x: int): bool =nu x >= 0 /\\ PredLFP_a (x + 1);\nPredLFP_a (x: int): bool =mu (PredGFP_a x);\n', False),
    ('co-buechi pair with the alias first kept', 'forall (x: int). PredLFP_a x\ns.t.\nPredLFP_a (x: int): bool =mu (PredGFP_a x);\nPredLFP_b (x: int): bool =mu (PredGFP_b x);\nPredGFP_a (x: int): bool =nu x >= 0 /\\ PredGFP_a (x + 1);\nPredGFP_b (x: int): bool =nu PredLFP_a x;\n', True),
]


def self_test():
    failures = 0
    for name, src, accepted in _CASES:
        try:
            got = process(src)
            why = ''
        except Refused as e:
            got = None
            why = str(e)
        ok = (got == src) if accepted else (got is None)
        failures += not ok
        print(f'{"ok  " if ok else "FAIL"} {name}' + ('' if ok else f': got {got!r} {why}'))
    # issy's exit status
    rc = main(['--issy-status', '1', '-'])
    failures += rc != 1
    print(f'{"ok  " if rc == 1 else "FAIL"} non-zero issy status refused')
    print(f'self-test: {len(_CASES) + 1 - failures} ok, {failures} failed')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
