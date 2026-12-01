#!/usr/bin/env python3
"""Encode an infinite-state reactive-synthesis problem in LLissy (`issy --compile` output) as a muCLP (`.hes`)
validity problem, without an omega-automaton, for the specifications whose formula part needs none.

    issy_llissy_to_hes.py [options] IN.llissy [-o OUT.hes]     encode one file (exit 0 written, 2 not handled)
    issy_llissy_to_hes.py --classify IN.llissy...               print one line per file: name, stage, reason
    issy_llissy_to_hes.py --self-test                           run the unit cases

The `.hes` is valid iff the system player wins the game the specification describes, under issy's own reading of
it (issy, github.com/phheim/issy; P. Heim and R. Dimitrova, "Translation of Temporal Logic for Efficient
Infinite-State Reactive Synthesis", POPL 2025): a round is synchronous and Mealy -- the environment picks the
inputs I, then the system picks the next state X' and, in every game, a next location -- and the games and the
formulas are interpreted conjunctively.  Two points of issy's reading are kept on purpose:

  * an input for which the system has no legal move (no transition of the product whose guard and target domain
    hold for some X') is won by the system: the controllable predecessor is
    forall I. validInput(l, X, I) => exists X'. move, as issy's own `cpreSys` reads;
  * in the product of safety games with a reachability game, reaching a target location (while every safety part
    has held so far) wins, and the safety parts are not required afterwards: issy redirects the transitions out of
    a location that is unsafe in a safety part to a losing sink, and its reachability encoding answers `true` at a
    target location.

What is encoded (stage E1): any number of Safety games plus at most one Safety, Reachability, Buechi or co-Buechi
game; formula blocks `(assumptions) -> (guarantees)` whose conjuncts are, after negations are pushed inward and
`G` is distributed over conjunctions, an initial proposition (no temporal operator: it constrains the first move),
`G p`, `F p`, `G F p` or `F G p` with `p` propositional.  Liveness comes from at most one place (the non-safety
game, or one formula block); that block's liveness guarantees are one `F p`, or one or more `G F g_j` under zero or
more assumptions `G F a_i` (GR(1)), or one or more `F G p` with no liveness assumption; at most one block has
assumptions, and when one does, every liveness part is in it and every game is a Safety game.  Anything else
(another temporal shape, a ParityMaxOdd game, two liveness parts) is reported as not handled, exit 2.

The encoding.  Positions are (L, X): L a location of the product of the games (only the tuples reachable over the
location graph from the initial tuple), plus a pseudo-location `init` for the first move when the formula has
initial propositions.  A move from L under input I is X' and L' with every game's transition guard and target
domain holding; the formula's atoms are read on the move (X, I, X'), as issy's translation labels the automaton's
transitions with them.  With S_h the conjunction of the `G` bodies of blocks without assumptions, S_a and S_g those
of the block with assumptions (and the initial propositions added at `init`), and K a continuation,

  Cpre_L[K](X) = forall I. VI_L(X, I) => exists X'. OR_{L'} T_{L,L'} /\\ dom_{L'}(X') /\\ S_h
                                           /\\ ((not S_a /\\ Esc_{L'}(X')) \\/ (S_a /\\ S_g /\\ K(L')))
  VI_L(X, I)   = exists X'. OR_{L'} T_{L,L'} /\\ dom_{L'}(X')

where Esc (nu) is the games' and S_h's safety alone: once an assumption fails the block holds whatever follows,
and the games still have to be won.  The predicates, one per location and fixpoint (P(L') is false at an unsafe
L'):

  safety only       W =nu Cpre[W]
  F g               Sf =nu Cpre[Sf];  R =mu Cpre[(g /\\ Sf') \\/ R']
  /\\_j GF g_j        Z =nu /\\_j Y_j;  Y_j =mu Cpre[(g_j /\\ Z') \\/ Y_j']
  FG g              Y =mu X;  X =nu Cpre[(g /\\ X') \\/ Y']
  GR(1)             Z =nu /\\_j Y_j;  Y_j =mu \\/_i X_ji;  X_ji =nu Cpre[(g_j /\\ Z') \\/ Y_j' \\/ (not a_i /\\ X_ji')]
  Reachability game R =mu (true at a target) or Cpre[R']
  Buechi game       G =nu Lf;  Lf =mu Cpre[acc(L) ? G' : Lf']
  co-Buechi game    Lf =mu G;  G =nu Cpre[stay(L) ? G' : Lf']

with the equations listed outermost first, and the query forall X. dom_{L0}(X) => Top_{L0 or init}(X).  The
fixpoint characterisations are the standard ones (generalised Buechi, co-Buechi; GR(1): R. Bloem, B. Jobstmann,
N. Piterman, A. Pnueli, Y. Sa'ar, "Synthesis of Reactive(1) Designs", JCSS 78(3), 2012), read with the atoms on
the move instead of on the position.

How the output is printed (each switchable, so two outputs differing in one choice can be compared):
  * an equation x' = t among the top-level conjuncts of a transition disjunct, t without primed variables,
    is substituted instead of quantifying x' (--no-subst keeps every `exists x'`);
  * Boolean variables stay of sort bool (--bool-as-int prints them as int tested by `= 1`, as issy does);
  * VI_L is left out when it is valid by its shape: some transition disjunct and target domain reduce to `true`
    after substitution (--keep-valid-input prints it anyway);
  * `mod` (SMT-LIB's Euclidean remainder, which this format's `mod` is), `abs`, `distinct`, `to_real` and
    term-level `ite` are printed (the last two by lifting the condition out of the atom); --issy-operators refuses
    a file with one of them, as issy's printer does.
"""

import argparse
import re
import sys

# ---------------------------------------------------------------------------------------------------------------
# s-expressions


class LLissyError(Exception):
    pass


class NotHandled(Exception):
    """The input is LLissy but outside what this encoder handles; the message says why (and its stage)."""

    def __init__(self, stage, reason):
        super().__init__(reason)
        self.stage = stage
        self.reason = reason


def tokenize(text):
    toks = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == ';':
            while i < n and text[i] not in '\r\n':
                i += 1
        elif c in ' \t\r\n':
            i += 1
        elif c in '()':
            toks.append(c)
            i += 1
        else:
            j = i
            while j < n and text[j] not in ' \t\r\n();':
                j += 1
            toks.append(text[i:j])
            i = j
    return toks


def parse_sexpr(text):
    toks = tokenize(text)
    pos = 0

    def rd():
        nonlocal pos
        if pos >= len(toks):
            raise LLissyError('unexpected end of input')
        t = toks[pos]
        pos += 1
        if t == '(':
            lst = []
            while True:
                if pos >= len(toks):
                    raise LLissyError('unbalanced parentheses')
                if toks[pos] == ')':
                    pos += 1
                    return lst
                lst.append(rd())
        if t == ')':
            raise LLissyError('unexpected )')
        return t

    e = rd()
    if pos != len(toks):
        raise LLissyError('trailing input after the specification')
    return e


# ---------------------------------------------------------------------------------------------------------------
# the specification

NAT_RE = re.compile(r'^[0-9]+$')
RAT_RE = re.compile(r'^[0-9]+\.[0-9]+$')
ID_RE = re.compile(r'^[A-Za-z][A-Za-z0-9_]*~?$')


class Spec:
    def __init__(self, sx):
        if not isinstance(sx, list) or len(sx) != 3 or not all(isinstance(p, list) for p in sx):
            raise LLissyError('a specification is ((VARDEC*) (FSPEC*) (GSPEC*))')
        vdecs, fspecs, gspecs = sx
        self.inputs, self.states, self.sort = [], [], {}
        for d in vdecs:
            if not (isinstance(d, list) and len(d) == 3 and d[0] in ('input', 'state') and d[1] in ('Int', 'Bool', 'Real')
                    and isinstance(d[2], str) and ID_RE.match(d[2]) and not d[2].endswith('~')):
                raise LLissyError(f'bad variable declaration {d}')
            if d[2] in self.sort:
                raise LLissyError(f'variable {d[2]} declared twice')
            (self.inputs if d[0] == 'input' else self.states).append(d[2])
            self.sort[d[2]] = d[1]
        self.formulas = []
        for f in fspecs:
            if not (isinstance(f, list) and len(f) == 2 and all(isinstance(p, list) for p in f)):
                raise LLissyError(f'bad formula specification {f}')
            self.formulas.append((f[0], f[1]))
        self.games = []
        for g in gspecs:
            if not (isinstance(g, list) and len(g) == 3 and isinstance(g[0], list) and isinstance(g[1], list)
                    and isinstance(g[2], list) and len(g[2]) == 2):
                raise LLissyError(f'bad game specification')
            locs = {}
            order = []
            for ld in g[0]:
                if not (isinstance(ld, list) and len(ld) == 3 and NAT_RE.match(str(ld[1]))):
                    raise LLissyError(f'bad location {ld}')
                locs[ld[0]] = (int(ld[1]), ld[2])
                order.append(ld[0])
            trans = {}
            for td in g[1]:
                if not (isinstance(td, list) and len(td) == 3 and td[0] in locs and td[1] in locs):
                    raise LLissyError(f'bad transition {td}')
                key = (td[0], td[1])
                trans[key] = ['or', trans[key], td[2]] if key in trans else td[2]
            init, kind = g[2]
            if init not in locs or kind not in ('Safety', 'Reachability', 'Buechi', 'CoBuechi', 'ParityMaxOdd'):
                raise LLissyError(f'bad objective {g[2]}')
            self.games.append({'locs': locs, 'order': order, 'trans': trans, 'init': init, 'kind': kind})


# ---------------------------------------------------------------------------------------------------------------
# formulas: negation normal form and the E1 shapes

TEMPORAL = ('X', 'F', 'G', 'U', 'W', 'R')


def is_prop(f):
    """A formula with no temporal operator (a Boolean combination of `ap` atoms)."""
    if isinstance(f, str):
        return f in ('true', 'false')
    if not f:
        return False
    op = f[0]
    if op == 'ap':
        return True
    if op in ('not', 'and', 'or'):
        return all(is_prop(a) for a in f[1:])
    return False


def nnf(f, neg=False):
    """Push `not` inward through and/or and the temporal operators (F/G, X, U/R are dual pairs; W is not
    dualised here and is left under a negation, which no E1 shape accepts)."""
    if isinstance(f, str):
        if f in ('true', 'false'):
            return ('false' if f == 'true' else 'true') if neg else f
        raise LLissyError(f'bad formula {f}')
    op = f[0]
    if op == 'ap':
        return ['not', f] if neg else f
    if op == 'not':
        return nnf(f[1], not neg)
    if op in ('and', 'or'):
        nop = {'and': 'or', 'or': 'and'}[op] if neg else op
        return [nop] + [nnf(a, neg) for a in f[1:]]
    if op in ('F', 'G'):
        nop = {'F': 'G', 'G': 'F'}[op] if neg else op
        return [nop, nnf(f[1], neg)]
    if op == 'X':
        return ['X', nnf(f[1], neg)]
    if op in ('U', 'R'):
        nop = {'U': 'R', 'R': 'U'}[op] if neg else op
        return [nop, nnf(f[1], neg), nnf(f[2], neg)]
    if op == 'W':
        return ['not', f] if neg else ['W', nnf(f[1]), nnf(f[2])]
    raise LLissyError(f'bad formula operator {op}')


def conjuncts(f):
    if isinstance(f, list) and f and f[0] == 'and':
        out = []
        for a in f[1:]:
            out.extend(conjuncts(a))
        return out
    if f == 'true':
        return []
    return [f]


def classify_conjunct(f):
    """('init'|'G'|'F'|'GF'|'FG', p) for an E1 conjunct, or None."""
    if is_prop(f):
        return ('init', f)
    if isinstance(f, list) and f[0] == 'G' and is_prop(f[1]):
        return ('G', f[1])
    if isinstance(f, list) and f[0] == 'F' and is_prop(f[1]):
        return ('F', f[1])
    if isinstance(f, list) and f[0] == 'G' and isinstance(f[1], list) and f[1][0] == 'F' and is_prop(f[1][1]):
        return ('GF', f[1][1])
    if isinstance(f, list) and f[0] == 'F' and isinstance(f[1], list) and f[1][0] == 'G' and is_prop(f[1][1]):
        return ('FG', f[1][1])
    # X G p and G X p are the same property (p on every move but the first); both are kept apart from `G p` so that
    # the first move, taken from the `init` pseudo-location, is exempt
    if isinstance(f, list) and f[0] in ('X', 'G') and isinstance(f[1], list) and f[1][0] == {'X': 'G', 'G': 'X'}[f[0]] \
            and is_prop(f[1][1]):
        return ('XG', f[1][1])
    return None


def split_items(lst):
    """The conjuncts of a list of formulas, with G distributed over conjunctions."""
    out = []
    stack = []
    for f in lst:
        stack.extend(conjuncts(nnf(f)))
    while stack:
        f = stack.pop(0)
        if isinstance(f, list) and f[0] == 'G' and isinstance(f[1], list) and f[1][0] == 'and':
            stack[0:0] = [['G', a] for a in conjuncts(f[1])]
            continue
        if isinstance(f, list) and f[0] == 'G' and isinstance(f[1], list) and f[1][0] == 'G':
            stack.insert(0, f[1])
            continue
        if isinstance(f, list) and f[0] == 'F' and isinstance(f[1], list) and f[1][0] == 'F':
            stack.insert(0, f[1])
            continue
        out.append(f)
    return out


def fmt_short(f):
    s = f if isinstance(f, str) else '(' + ' '.join(fmt_short(a) for a in f) + ')'
    return s if len(s) <= 60 else s[:57] + '...'


def analyse(spec):
    """Decide the stage and build the plan.  Raises NotHandled(stage, reason)."""
    for g in spec.games:
        if g['kind'] == 'ParityMaxOdd':
            raise NotHandled('E2', 'a ParityMaxOdd game')
    nonsafe_games = [i for i, g in enumerate(spec.games) if g['kind'] != 'Safety']
    if len(nonsafe_games) > 1:
        raise NotHandled('E2', 'two non-safety games')
    blocks = []
    for ai, (alist, glist) in enumerate(spec.formulas):
        b = {'A': {'init': [], 'G': [], 'XG': [], 'F': [], 'GF': [], 'FG': []},
             'G': {'init': [], 'G': [], 'XG': [], 'F': [], 'GF': [], 'FG': []}}
        for side, lst in (('A', alist), ('G', glist)):
            for f in split_items(lst):
                if f == 'false' and side == 'A':
                    b['A']['init'].append('false')
                    continue
                c = classify_conjunct(f)
                if c is None:
                    raise NotHandled('E2', f'formula conjunct {fmt_short(f)} has no E1 shape')
                b[side][c[0]].append(c[1])
        b['soft'] = any(b['A'][k] for k in b['A'])
        b['live_g'] = [k for k in ('F', 'GF', 'FG') if b['G'][k]]
        b['live_a'] = [k for k in ('F', 'GF', 'FG') if b['A'][k]]
        blocks.append(b)
    soft = [i for i, b in enumerate(blocks) if b['soft']]
    if len(soft) > 1:
        raise NotHandled('E2', 'two formula blocks with assumptions')
    sources = [('game', i) for i in nonsafe_games] + [('block', i) for i, b in enumerate(blocks)
                                                     if b['live_g'] or b['live_a']]
    if len(sources) > 1:
        raise NotHandled('E2', 'liveness in two places')
    kind = 'safety'
    live = None
    if sources:
        src, idx = sources[0]
        # assumptions in one block and the liveness in a game: the block's assumptions are safety ones (a liveness
        # assumption would be a second source), and the escape is the game's own fixpoint (Encoder.build)
        if soft and src == 'block' and idx != soft[0]:
            raise NotHandled('E2', 'assumptions in one block and liveness elsewhere')
        if src == 'game':
            kind = {'Reachability': 'reach', 'Buechi': 'buechi', 'CoBuechi': 'cobuechi'}[spec.games[idx]['kind']]
            live = idx
        else:
            b = blocks[idx]
            if b['A']['F'] or b['A']['FG']:
                raise NotHandled('E2', 'an F or FG assumption')
            lg = b['live_g']
            if len(lg) != 1:
                raise NotHandled('E2', 'guarantees mix ' + ' and '.join(lg) if lg else 'GF assumptions without GF guarantees')
            k = lg[0]
            if k == 'F':
                if len(b['G']['F']) != 1:
                    raise NotHandled('E2', 'several F guarantees')
                if b['A']['GF']:
                    raise NotHandled('E2', 'GF assumptions with an F guarantee')
                kind, live = 'F', b['G']['F'][0]
            elif k == 'FG':
                if b['A']['GF']:
                    raise NotHandled('E2', 'GF assumptions with an FG guarantee')
                kind, live = 'FG', ['and'] + b['G']['FG']
            else:
                if b['A']['GF']:
                    kind, live = 'GR1', (b['G']['GF'], b['A']['GF'])
                else:
                    kind, live = 'GF', b['G']['GF']
    xg = any(b[side]['XG'] for b in blocks for side in ('A', 'G'))
    plan = {'kind': kind, 'live': live, 'soft': soft[0] if soft else None, 'blocks': blocks,
            'stage': 'E2' if xg else 'E1', 'route': 'xg' if xg else 'e1'}
    return plan


# ---------------------------------------------------------------------------------------------------------------
# stage E2: a deterministic parity automaton of the formula (or a ParityMaxOdd game), class P


class Automaton:
    """A deterministic complete parity automaton read from Spot's HOA output: states 0..n-1, an initial state,
    proposition names, a min-even priority per state (state-based acceptance) and per state its edges as
    (label, target) with labels over proposition indices."""

    def __init__(self, states, initial, aps, priority, edges):
        self.states, self.initial, self.aps, self.priority, self.edges = states, initial, aps, priority, edges


def hoa_label(text):
    """A HOA label (`t`, `f`, integers, `!`, `&`, `|`, parentheses) as ('true'|'false'|int|('not',l)|('and'|'or',l,r))."""
    toks = re.findall(r'\d+|[tf!&|()]', text)
    if ''.join(toks) != re.sub(r'\s+', '', text):
        raise LLissyError(f'unreadable HOA label {text!r}')
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else None

    def or_():
        nonlocal pos
        a = and_()
        while peek() == '|':
            pos += 1
            a = ('or', a, and_())
        return a

    def and_():
        nonlocal pos
        a = not_()
        while peek() == '&':
            pos += 1
            a = ('and', a, not_())
        return a

    def not_():
        nonlocal pos
        t = peek()
        pos += 1
        if t == '!':
            return ('not', not_())
        if t == 't':
            return 'true'
        if t == 'f':
            return 'false'
        if t == '(':
            a = or_()
            if peek() != ')':
                raise LLissyError(f'unbalanced HOA label {text!r}')
            pos += 1
            return a
        if t is not None and t.isdigit():
            return int(t)
        raise LLissyError(f'unreadable HOA label {text!r}')
    lab = or_()
    if pos != len(toks):
        raise LLissyError(f'trailing input in HOA label {text!r}')
    return lab


def automaton_of_hoa(text):
    """The subset of HOA that CoAR's OmegaAutomata.Dpa reads (what `ltl2tgba -D -P -S -C --colored-parity="min
    even" -H` prints), read the same way: a colour c is priority c + 2 under "parity min even k" (c + 1 under "parity
    min odd k"), and a state with no colour has priority k + 2 (k + 1); anything else is refused."""
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    if '--BODY--' not in lines:
        raise LLissyError('HOA: no --BODY-- line')
    b = lines.index('--BODY--')
    header, body = lines[:b], lines[b + 1:]
    field = {}
    for ln in header:
        if ':' in ln:
            k, v = ln.split(':', 1)
            field.setdefault(k.strip(), v.strip())
    if 'Alias' in field:
        raise LLissyError('HOA: aliases are not read')
    states = int(field['States'])
    start = field['Start'].split('&')
    if len(start) != 1:
        raise LLissyError('HOA: a conjunction of initial states')
    initial = int(start[0])
    aps = re.findall(r'"([^"]*)"', field.get('AP', ''))
    acc = field.get('acc-name', '')
    m = re.match(r'parity min (even|odd) (\d+)$', acc)
    if not m:
        raise LLissyError(f'HOA: acceptance {acc!r}: only min-parity is read')
    shift, k = (2 if m.group(1) == 'even' else 1), int(m.group(2))
    priority = [None] * states
    edges = [[] for _ in range(states)]
    cur = None
    for ln in body:
        if ln == '--END--':
            continue
        if ln.startswith('State:'):
            rest = ln[len('State:'):].strip()
            cur = int(rest.split()[0])
            mc = re.search(r'\{([^}]*)\}', rest)
            if mc:
                cs = mc.group(1).split()
                if len(cs) != 1:
                    raise LLissyError(f'HOA: state {cur} has colours {cs}, one expected')
                priority[cur] = int(cs[0]) + shift
            else:
                priority[cur] = k + shift
            continue
        ml = re.match(r'\[([^\]]*)\]\s*(\d+)\s*(\{.*\})?$', ln)
        if cur is None or not ml:
            raise LLissyError(f'HOA: unreadable body line {ln!r}')
        if ml.group(3):
            raise LLissyError('HOA: a transition-based colour (state-based acceptance is read)')
        edges[cur].append((hoa_label(ml.group(1)), int(ml.group(2))))
    if any(p is None for p in priority):
        raise LLissyError('HOA: a declared state has no State: line')
    return Automaton(states, initial, aps, priority, edges)


class Bdd:
    """A minimal reduced ordered BDD over proposition indices (nodes are ints; 0 false, 1 true), enough to decide
    whether an automaton state's edge labels partition the valuations."""

    def __init__(self):
        self.node = [None, None]          # id -> (var, low, high)
        self.unique = {}
        self.memo = {}

    def mk(self, v, lo, hi):
        if lo == hi:
            return lo
        k = (v, lo, hi)
        if k not in self.unique:
            self.unique[k] = len(self.node)
            self.node.append(k)
        return self.unique[k]

    def var(self, v):
        return self.mk(v, 0, 1)

    def apply(self, op, a, b):
        if op == 'and':
            if a == 0 or b == 0:
                return 0
            if a == 1:
                return b
            if b == 1 or a == b:
                return a
        else:
            if a == 1 or b == 1:
                return 1
            if a == 0:
                return b
            if b == 0 or a == b:
                return a
        k = (op, min(a, b), max(a, b))
        if k in self.memo:
            return self.memo[k]
        va, vb = self.node[a][0], self.node[b][0]
        v = min(va, vb)
        a0, a1 = (self.node[a][1], self.node[a][2]) if va == v else (a, a)
        b0, b1 = (self.node[b][1], self.node[b][2]) if vb == v else (b, b)
        r = self.mk(v, self.apply(op, a0, b0), self.apply(op, a1, b1))
        self.memo[k] = r
        return r

    def neg(self, a):
        if a < 2:
            return 1 - a
        k = ('not', a)
        if k not in self.memo:
            v, lo, hi = self.node[a]
            self.memo[k] = self.mk(v, self.neg(lo), self.neg(hi))
        return self.memo[k]

    def of_label(self, lab):
        if lab == 'true':
            return 1
        if lab == 'false':
            return 0
        if isinstance(lab, int):
            return self.var(lab)
        if lab[0] == 'not':
            return self.neg(self.of_label(lab[1]))
        return self.apply(lab[0], self.of_label(lab[1]), self.of_label(lab[2]))


def check_exact(aut):
    """The exactness condition of the encoding: from every state, every valuation of the propositions enables edges
    to exactly one successor (deterministic and complete over all valuations -- stronger than over the letters a
    play can produce, which is what the encoding needs); None when it holds, else the reason."""
    bdd = Bdd()
    for q in range(aut.states):
        by_target = {}
        for lab, q2 in aut.edges[q]:
            by_target[q2] = bdd.apply('or', by_target.get(q2, 0), bdd.of_label(lab))
        targets = sorted(by_target)
        cover = 0
        for i, t1 in enumerate(targets):
            for t2 in targets[i + 1:]:
                if bdd.apply('and', by_target[t1], by_target[t2]) != 0:
                    return f'state {q}: a letter enables edges to {t1} and {t2} (nondeterministic)'
            cover = bdd.apply('or', cover, by_target[t1])
        if cover != 1:
            return f'state {q}: a letter enables no edge (incomplete)'
    return None


SPOT_FLAGS = ['-D', '-P', '-S', '-C', '--colored-parity=min even', '-H']


def ltl_of(f, apname):
    """An LLissy RP-LTL formula in Spot's syntax, each distinct `ap` term a proposition named by `apname`."""
    if isinstance(f, str):
        if f in ('true', 'false'):
            return f
        raise LLissyError(f'bad formula {f}')
    op = f[0]
    if op == 'ap':
        return apname(f[1])
    if op == 'not':
        return '!(' + ltl_of(f[1], apname) + ')'
    if op in ('and', 'or'):
        if len(f) == 1:
            return 'true' if op == 'and' else 'false'
        return '(' + (' & ' if op == 'and' else ' | ').join(ltl_of(a, apname) for a in f[1:]) + ')'
    if op in ('X', 'F', 'G'):
        return op + '(' + ltl_of(f[1], apname) + ')'
    if op in ('U', 'W', 'R'):
        return '((' + ltl_of(f[1], apname) + ') ' + op + ' (' + ltl_of(f[2], apname) + '))'
    raise LLissyError(f'bad formula operator {op}')


def ltl2tgba_path(opt):
    import os
    import shutil
    for c in ([opt] if opt else []) + [os.environ.get('LTL2TGBA'), './ltl2tgba']:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    p = shutil.which('ltl2tgba')
    if p:
        return p
    raise NotHandled('E2', 'no ltl2tgba (Spot) found: give --ltl2tgba PATH, set LTL2TGBA, or link ./ltl2tgba')


def analyse_e2(spec, opts):
    """The plan of the automaton route: the safety conjuncts of blocks without assumptions (initial, G, X G) stay
    out of the automaton, as in E1; every other conjunct, and every block with assumptions as a whole, goes into one
    formula, whose deterministic parity automaton (Spot, with the flags CoAR's OmegaAutomata.Dpa uses) joins the
    games as one more component.  Without such a formula a ParityMaxOdd game is the parity component.  The spec's
    game list is extended in place by the automaton.  Raises NotHandled('E2', reason)."""
    parity = [i for i, g in enumerate(spec.games) if g['kind'] == 'ParityMaxOdd']
    other = [i for i, g in enumerate(spec.games) if g['kind'] not in ('Safety', 'ParityMaxOdd')]
    if len(parity) + len(other) > 1:
        raise NotHandled('E2', 'two non-safety games')
    direct = {'init': [], 'G': [], 'XG': [], 'F': [], 'GF': [], 'FG': []}
    residue = []
    for alist, glist in spec.formulas:
        items_a = [x for x in split_items(alist) if x != 'true']
        if items_a:
            residue.append(['or', ['not', ['and'] + list(alist)], ['and'] + list(glist)])
            continue
        for f in split_items(glist):
            c = classify_conjunct(f)
            if c is not None and c[0] in ('init', 'G', 'XG'):
                direct[c[0]].append(c[1])
            else:
                residue.append(f)
    block = {'A': {k: [] for k in direct}, 'G': direct}
    plan = {'kind': 'parity', 'soft': None, 'blocks': [block], 'stage': 'E2'}
    if not residue:
        if not parity:
            raise NotHandled('E2', 'no formula conjunct needs an automaton and no parity game (an E1 file)')
        plan.update(live=parity[0], route='parity', automaton=None, automaton_states=0, ltl='')
        return plan
    if parity or other:
        raise NotHandled('E2', 'a non-safety game beside a formula that needs an automaton (two acceptance '
                               'conditions; no product of them is built)')
    names, terms = {}, []

    def apname(t):
        k = repr(t)
        if k not in names:
            names[k] = 'p%d' % len(terms)
            terms.append(t)
        return names[k]
    ltl = ' & '.join('(' + ltl_of(f, apname) + ')' for f in residue)
    import subprocess
    exe = ltl2tgba_path(getattr(opts, 'ltl2tgba', None))
    r = subprocess.run([exe] + SPOT_FLAGS + ['-f', ltl], capture_output=True, text=True, timeout=600)
    if r.returncode != 0:
        raise NotHandled('E2', f'ltl2tgba failed: {r.stderr.strip()[:200]}')
    aut = automaton_of_hoa(r.stdout)
    why = check_exact(aut)
    if why is not None:
        # an encoding that fixes a nondeterministic automaton's choice from the past is sound and incomplete;
        # this route encodes exactly or not at all
        raise NotHandled('E2', f'the automaton is not deterministic and complete ({why}); declined')
    index = {('p%d' % i): t for i, t in enumerate(terms)}

    def term_of(lab):
        if lab in ('true', 'false'):
            return lab
        if isinstance(lab, int):
            return index[aut.aps[lab]]
        if lab[0] == 'not':
            return ['not', term_of(lab[1])]
        return [lab[0], term_of(lab[1]), term_of(lab[2])]
    qn = lambda q: 'q%d' % q
    trans = {}
    for q in range(aut.states):
        for lab, q2 in aut.edges[q]:
            key = (qn(q), qn(q2))
            t = term_of(lab)
            trans[key] = ['or', trans[key], t] if key in trans else t
    spec.games.append({'locs': {qn(q): (aut.priority[q], 'true') for q in range(aut.states)},
                       'order': [qn(q) for q in range(aut.states)], 'trans': trans, 'init': qn(aut.initial),
                       'kind': 'Automaton'})
    gi = len(spec.games) - 1
    plan.update(live=gi, route='dpa', automaton=gi, automaton_states=aut.states, ltl=ltl,
                priorities=sorted(set(aut.priority)))
    return plan


# ---------------------------------------------------------------------------------------------------------------
# terms: sorts, ite lifting, printing

ARITH = ('+', '-', '*', '/', 'mod', 'abs', 'to_real')
CMP = ('=', '<', '>', '<=', '>=', 'distinct')
BOOLOPS = ('and', 'or', 'not', '=>')


class Ctx:
    def __init__(self, spec, opts):
        self.spec = spec
        self.opts = opts

    def base(self, v):
        return v[:-1] if v.endswith('~') else v

    def is_var(self, t):
        return isinstance(t, str) and (t in self.spec.sort or (t.endswith('~') and t[:-1] in self.spec.states))

    def sort_of(self, t):
        if isinstance(t, str):
            if t in ('true', 'false'):
                return 'Bool'
            if NAT_RE.match(t):
                return 'IntLit'
            if RAT_RE.match(t):
                return 'Real'
            if self.is_var(t):
                return self.spec.sort[self.base(t)]
            raise LLissyError(f'unbound name {t}')
        op = t[0]
        if op in BOOLOPS or op in CMP:
            return 'Bool'
        if op == 'ite':
            s1, s2 = self.sort_of(t[2]), self.sort_of(t[3])
            return join_sort(s1, s2)
        if op in ('/', 'to_real'):
            return 'Real'
        if op == 'mod':
            return 'Int'
        if op in ('+', '-', '*', 'abs'):
            s = 'IntLit'
            for a in t[1:]:
                s = join_sort(s, self.sort_of(a))
            return s
        raise LLissyError(f'unknown operator {op}')


def join_sort(a, b):
    if a == b:
        return a
    if a == 'IntLit':
        return b
    if b == 'IntLit':
        return a
    if {a, b} == {'Int', 'Real'}:
        # mixed arithmetic is Real, the Int side read through to_real, as issy's own parser types it
        return 'Real'
    raise LLissyError(f'sort mismatch {a} / {b}')


def uses_extended(t):
    if isinstance(t, str):
        return False
    return t[0] in ('mod', 'abs', 'distinct', 'to_real', 'ite') or any(uses_extended(a) for a in t[1:])


def find_ite(t, ctx):
    """A non-Boolean `ite` subterm of the term t (not descending into Boolean connectives), or None."""
    if isinstance(t, str):
        return None
    if t[0] == 'ite' and ctx.sort_of(t) != 'Bool':
        return t
    for a in t[1:]:
        r = find_ite(a, ctx)
        if r is not None:
            return r
    return None


def elim_abs(t):
    """abs(a) as ite(a >= 0, a, -a)."""
    if isinstance(t, str):
        return t
    t = [t[0]] + [elim_abs(a) for a in t[1:]]
    if t[0] == 'abs':
        return ['ite', ['>=', t[1], '0'], t[1], ['-', t[1]]]
    return t


def replace_sub(t, old, new):
    if t is old:
        return new
    if isinstance(t, str):
        return t
    return [t[0]] + [replace_sub(a, old, new) for a in t[1:]]


# The output formula AST:
#   ('and', [F]) ('or', [F]) ('not', F) ('const', bool) ('atom', T) ('app', name, [T]) ('q', 'forall'|'exists', [v], F)
# with T an LLissy term; variables are LLissy names (x, x~, i), renamed at printing.

TRUE = ('const', True)
FALSE = ('const', False)


def mk_and(fs):
    out = []
    for f in fs:
        if f == FALSE:
            return FALSE
        if f == TRUE:
            continue
        if f[0] == 'and':
            out.extend(f[1])
        else:
            out.append(f)
    if not out:
        return TRUE
    return out[0] if len(out) == 1 else ('and', out)


def mk_or(fs):
    out = []
    for f in fs:
        if f == TRUE:
            return TRUE
        if f == FALSE:
            continue
        if f[0] == 'or':
            out.extend(f[1])
        else:
            out.append(f)
    if not out:
        return FALSE
    return out[0] if len(out) == 1 else ('or', out)


def mk_not(f):
    if f == TRUE:
        return FALSE
    if f == FALSE:
        return TRUE
    if f[0] == 'not':
        return f[1]
    return ('not', f)


def of_bool_term(t, ctx):
    """An LLissy Boolean term as an output formula (connectives become AST nodes; atoms stay terms)."""
    if t == 'true':
        return TRUE
    if t == 'false':
        return FALSE
    if isinstance(t, list):
        op = t[0]
        if op == 'and':
            return mk_and([of_bool_term(a, ctx) for a in t[1:]])
        if op == 'or':
            return mk_or([of_bool_term(a, ctx) for a in t[1:]])
        if op == 'not':
            return mk_not(of_bool_term(t[1], ctx))
        if op == '=>':
            return mk_or([mk_not(of_bool_term(t[1], ctx)), of_bool_term(t[2], ctx)])
        if op == 'ite' and ctx.sort_of(t) == 'Bool':
            c = of_bool_term(t[1], ctx)
            return mk_or([mk_and([c, of_bool_term(t[2], ctx)]), mk_and([mk_not(c), of_bool_term(t[3], ctx)])])
        if op == '=' and len(t) == 3 and ctx.sort_of(t[1]) == 'Bool' and ctx.sort_of(t[2]) == 'Bool':
            if any(isinstance(x, str) and x.endswith('~') for x in t[1:]):
                return ('atom', t)
            a, b = of_bool_term(t[1], ctx), of_bool_term(t[2], ctx)
            return mk_or([mk_and([a, b]), mk_and([mk_not(a), mk_not(b)])])
        if op == 'distinct':
            args = t[1:]
            if all(ctx.sort_of(a) == 'Bool' for a in args):
                if len(args) > 2:
                    return FALSE
                a, b = of_bool_term(args[0], ctx), of_bool_term(args[1], ctx)
                return mk_or([mk_and([a, mk_not(b)]), mk_and([mk_not(a), b])])
            return mk_and([mk_not(('atom', ['=', args[i], args[j]]))
                           for i in range(len(args)) for j in range(i + 1, len(args))])
        if op in ('=', '<', '>', '<=', '>=') and len(t) > 3:
            return mk_and([('atom', [op, t[i], t[i + 1]]) for i in range(1, len(t) - 1)])
        if op in ('=', '<', '>', '<=', '>='):
            t = elim_abs(t)
            it = find_ite(t, ctx)
            if it is not None:
                c = of_bool_term(it[1], ctx)
                return mk_or([mk_and([c, of_bool_term(replace_sub(t, it, it[2]), ctx)]),
                              mk_and([mk_not(c), of_bool_term(replace_sub(t, it, it[3]), ctx)])])
    return ('atom', t)


def of_formula(f, ctx):
    """An E1 propositional formula (ap/not/and/or) as an output formula."""
    if f == 'true':
        return TRUE
    if f == 'false':
        return FALSE
    if f[0] == 'ap':
        return of_bool_term(f[1], ctx)
    if f[0] == 'not':
        return mk_not(of_formula(f[1], ctx))
    if f[0] == 'and':
        return mk_and([of_formula(a, ctx) for a in f[1:]])
    if f[0] == 'or':
        return mk_or([of_formula(a, ctx) for a in f[1:]])
    raise LLissyError(f'not propositional: {f}')


# ---------------------------------------------------------------------------------------------------------------
# printing

RESERVED = {'tt', 'ff', 'true', 'false', 'if', 'then', 'else', 'int', 'bool', 'real', 'and', 'or', 'not', 'mod',
            'div', 'ediv', 'erem', 'tdiv', 'rem', 'trem', 'fdiv', 'frem', 'cdiv', 'crem', 'forall', 'exists',
            'where', 'store', 'const', 'to_real', 'int_to_real', 'abs'}
BV_LIKE = re.compile(r'^(add|sub|mul|smod|[su]div|[su]rem|not|neg|extract|sext|zext|int_to_bv|bv_to_[su]int|and|or|'
                     r'xor|nand|nor|xnor|shl|lshr|ashr|concat|[su](le|ge|lt|gt)|bv)[0-9?]')


def safe_name(v):
    if v in RESERVED or BV_LIKE.match(v) or v.startswith('real'):
        return 'v_' + v
    return v


class Printer:
    def __init__(self, ctx):
        self.ctx = ctx
        self.bool_int = ctx.opts.bool_as_int

    def sort_kw(self, s):
        if s == 'Bool':
            return 'int' if self.bool_int else 'bool'
        return {'Int': 'int', 'Real': 'real'}[s]

    def num(self, t, target):
        if NAT_RE.match(t):
            return t + '.0' if target == 'Real' else t
        return t

    def term(self, t, env, target):
        """A non-Boolean term; target is the sort its numerals take ('Int' or 'Real').  An Int-sorted term in a
        Real context is printed under to_real (the format's mixed Int/Real arithmetic, as issy and SMT-LIB solvers
        coerce it)."""
        ctx = self.ctx
        if target == 'Real' and not (isinstance(t, str) and t in env) and ctx.sort_of(t) == 'Int':
            return '(to_real (' + self.term(t, env, 'Int') + '))'
        if isinstance(t, str):
            if t in env:
                r = env[t]
                if isinstance(r, tuple):
                    return r[1]
                return '(' + self.term(r, env, target) + ')'
            if NAT_RE.match(t) or RAT_RE.match(t):
                return self.num(t, target)
            if ctx.is_var(t):
                return self.var_name(t)
            raise LLissyError(f'bad term {t}')
        op = t[0]
        if op in ('+', '*'):
            s = ' ' + op + ' '
            return '(' + s.join(self.term(a, env, target) for a in t[1:]) + ')'
        if op == '-':
            if len(t) == 2:
                return '(- ' + self.term(t[1], env, target) + ')'
            return '(' + ' - '.join(self.term(a, env, target) for a in t[1:]) + ')'
        if op == '/':
            return '(' + ' /. '.join(self.term(a, env, 'Real') for a in t[1:]) + ')'
        if op == 'mod':
            return '(' + self.term(t[1], env, 'Int') + ' mod ' + self.term(t[2], env, 'Int') + ')'
        if op == 'to_real':
            return '(to_real (' + self.term(t[1], env, 'Int') + '))'
        if op == 'ite':
            return ('(if ' + self.formula(of_bool_term(t[1], ctx), env) + ' then ' + self.term(t[2], env, target)
                    + ' else ' + self.term(t[3], env, target) + ')')
        if op == 'abs':
            return self.term(elim_abs(t), env, target)
        raise LLissyError(f'term operator {op} not printable here')

    def var_name(self, v):
        if v.endswith('~'):
            return safe_name(v[:-1]) + "'"
        return safe_name(v)

    def bool_value(self, t, env):
        """A Boolean term standing as a value (a predicate argument)."""
        if t in ('true', 'false'):
            return ('1' if t == 'true' else '0') if self.bool_int else ('tt' if t == 'true' else 'ff')
        if isinstance(t, str) and t in env:
            r = env[t]
            if isinstance(r, tuple):
                return r[1]
            return self.bool_value(r, env)
        if isinstance(t, str) and self.ctx.is_var(t):
            return self.var_name(t)
        f = self.formula(of_bool_term(t, self.ctx), env)
        if self.bool_int:
            return '(if ' + f + ' then 1 else 0)'
        return '(<' + f + '>)'

    def atom(self, t, env):
        ctx = self.ctx
        if isinstance(t, str):
            if t in ('true', 'false'):
                return t
            # a Boolean variable as a formula
            v = self.bool_value(t, env)
            if v in ('tt', 'ff', '1', '0'):
                return 'true' if v in ('tt', '1') else 'false'
            return '(' + v + (' = 1' if self.bool_int else ' = tt') + ')'
        op = t[0]
        if op in ('=', '<', '>', '<=', '>='):
            s1 = join_sort(ctx.sort_of(t[1]), ctx.sort_of(t[2]))
            if s1 == 'Bool':
                if op != '=':
                    raise LLissyError('Boolean comparison reached atom printing')
                a = self.formula(of_bool_term(t[1], ctx), env) if not self.ctx.is_var(t[1]) else self.atom(t[1], env)
                b = self.formula(of_bool_term(t[2], ctx), env) if not self.ctx.is_var(t[2]) else self.atom(t[2], env)
                return '(' + a + ' <=> ' + b + ')'
            target = 'Real' if s1 == 'Real' else 'Int'
            pop = op
            return '(' + self.term(t[1], env, target) + ' ' + pop + ' ' + self.term(t[2], env, target) + ')'
        raise LLissyError(f'atom {t}')

    def formula(self, f, env, depth=0):
        k = f[0]
        if k == 'const':
            return 'true' if f[1] else 'false'
        if k == 'atom':
            return self.atom(f[1], env)
        if k == 'not':
            return '(not ' + self.formula(f[1], env) + ')'
        if k in ('and', 'or'):
            s = ' /\\ ' if k == 'and' else ' \\/ '
            return '(' + s.join(self.formula(a, env) for a in f[1]) + ')'
        if k == 'app':
            args = []
            # every application's arguments are the state variables' values, in declaration order
            for t, x in zip(f[2], self.ctx.spec.states):
                s = self.ctx.spec.sort[x]
                if s == 'Bool':
                    args.append(self.bool_value(t, env))
                else:
                    args.append(self.term(t, env, 'Real' if s == 'Real' else 'Int'))
            return '(' + f[1] + ''.join(' ' + a for a in args) + ')' if args else f[1]
        if k == 'q':
            _, q, vs, body = f
            if not vs:
                return self.formula(body, env)
            env2 = dict(env)
            for v in vs:
                env2.pop(v, None)
            bs = ' '.join('(' + self.var_name(v) + ': ' + self.sort_kw(self.ctx.spec.sort[self.ctx.base(v)]) + ')'
                          for v in vs)
            return '(' + q + ' ' + bs + '. ' + self.formula(body, env2) + ')'
        raise LLissyError(f'formula node {k}')


# ---------------------------------------------------------------------------------------------------------------
# substitution of functional updates (exists x'. x' = t /\ R  ~>  R[t/x'])


def free_vars_term(t, acc):
    if isinstance(t, str):
        acc.add(t)
    else:
        for a in t[1:]:
            free_vars_term(a, acc)
    return acc


def free_vars(f, acc):
    k = f[0]
    if k == 'atom':
        free_vars_term(f[1], acc)
    elif k == 'not':
        free_vars(f[1], acc)
    elif k in ('and', 'or'):
        for a in f[1]:
            free_vars(a, acc)
    elif k == 'app':
        for t in f[2]:
            free_vars_term(t, acc)
    elif k == 'q':
        inner = free_vars(f[3], set())
        acc |= inner - set(f[2])
    return acc


def subst_term(t, s):
    if isinstance(t, str):
        return s.get(t, t)
    return [t[0]] + [subst_term(a, s) for a in t[1:]]


def subst(f, s):
    k = f[0]
    if k == 'atom':
        return ('atom', subst_term(f[1], s))
    if k == 'not':
        return mk_not(subst(f[1], s))
    if k == 'and':
        return mk_and([subst(a, s) for a in f[1]])
    if k == 'or':
        return mk_or([subst(a, s) for a in f[1]])
    if k == 'app':
        return ('app', f[1], [subst_term(t, s) for t in f[2]])
    if k == 'q':
        s2 = {v: r for v, r in s.items() if v not in f[2]}
        return ('q', f[1], f[2], subst(f[3], s2))
    return f


def simplify_bool_atoms(f, ctx):
    """Fold atoms that became Boolean constants or equalities of constants after substitution."""
    k = f[0]
    if k == 'atom':
        t = f[1]
        if t in ('true', 'false'):
            return TRUE if t == 'true' else FALSE
        if isinstance(t, list):
            return of_bool_term(t, ctx)
        return f
    if k == 'not':
        return mk_not(simplify_bool_atoms(f[1], ctx))
    if k == 'and':
        return mk_and([simplify_bool_atoms(a, ctx) for a in f[1]])
    if k == 'or':
        return mk_or([simplify_bool_atoms(a, ctx) for a in f[1]])
    if k == 'q':
        return ('q', f[1], f[2], simplify_bool_atoms(f[3], ctx))
    return f


def definition_of(c, primed, ctx):
    """(x~, t) when the conjunct c defines x~ = t with t free of primed variables, else None."""
    if c[0] == 'atom':
        t = c[1]
        if isinstance(t, str) and t in primed:
            return (t, 'true')
        if isinstance(t, list) and t[0] == '=' and len(t) == 3:
            for a, b in ((t[1], t[2]), (t[2], t[1])):
                if isinstance(a, str) and a in primed and not (free_vars_term(b, set()) & primed):
                    return (a, b)
    if c[0] == 'not' and c[1][0] == 'atom' and isinstance(c[1][1], str) and c[1][1] in primed:
        return (c[1][1], 'false')
    return None


def exists_next(body, ctx, do_subst):
    """exists X'. body, with the functional updates among body's top-level conjuncts substituted."""
    primed = {x + '~' for x in ctx.spec.states}
    if do_subst:
        s = {}
        changed = True
        while changed:
            changed = False
            cs = body[1] if body[0] == 'and' else [body]
            for i, c in enumerate(cs):
                d = definition_of(c, primed - set(s), ctx)
                if d is not None:
                    v, t = d
                    s1 = {v: t}
                    rest = [subst(x, s1) for j, x in enumerate(cs) if j != i]
                    body = simplify_bool_atoms(mk_and(rest), ctx)
                    s = {k: subst_term(r, s1) for k, r in s.items()}
                    s[v] = t
                    changed = True
                    break
    fv = free_vars(body, set())
    vs = [x + '~' for x in ctx.spec.states if x + '~' in fv]
    if body in (TRUE, FALSE):
        return body
    return ('q', 'exists', vs, body) if vs else body


# ---------------------------------------------------------------------------------------------------------------
# the product and the fixpoint system


def disjuncts(f):
    if f[0] == 'or':
        return f[1]
    return [f]


class Encoder:
    def __init__(self, spec, plan, opts):
        self.spec, self.plan, self.opts = spec, plan, opts
        self.ctx = Ctx(spec, opts)
        self.pr = Printer(self.ctx)
        self.esc_name = 'Esc'
        if opts.issy_operators:
            for t in self.all_terms():
                if uses_extended(t):
                    raise NotHandled('E1', 'an operator issy does not print (--issy-operators)')
        self.build_product()
        self.build_steps()

    def all_terms(self):
        for g in self.spec.games:
            for _, (_, d) in g['locs'].items():
                yield d
            yield from g['trans'].values()

        def ap_terms(f):
            if isinstance(f, list):
                if f[0] == 'ap':
                    yield f[1]
                else:
                    for a in f[1:]:
                        yield from ap_terms(a)
        for a, g in self.spec.formulas:
            for f in a + g:
                yield from ap_terms(f)

    def build_product(self):
        games = self.spec.games
        init = tuple(g['init'] for g in games)
        seen, order, work = {init}, [init], [init]
        succ = {}
        while work:
            L = work.pop(0)
            outs = []
            choices = [[(l2, g['trans'][(l1, l2)]) for (k1, l2) in g['trans'] if k1 == l1]
                       for g, l1 in zip(games, L)]
            combos = [((), [])]
            for ch in choices:
                combos = [(c + (l2,), gs + [gd]) for (c, gs) in combos for (l2, gd) in ch]
            for L2, guards in combos:
                outs.append((L2, guards))
                if L2 not in seen:
                    seen.add(L2)
                    order.append(L2)
                    work.append(L2)
            succ[L] = outs
        self.locs, self.succ, self.init = order, succ, init
        self.lname = {L: '_'.join(L) if L else 'top' for L in order}
        # the pseudo-location's name in predicate names: `init` unless a location tuple is already called that (a
        # game location `init`), then the first free `init_`, `init__`, ...
        self.init_name = 'init'
        while self.init_name in self.lname.values():
            self.init_name += '_'

    def dom(self, L, primed):
        ctx = self.ctx
        fs = []
        for g, l in zip(self.spec.games, L):
            d = of_bool_term(g['locs'][l][1], ctx)
            if primed:
                d = subst(d, {x: x + '~' for x in self.spec.states})
            fs.append(d)
        return mk_and(fs)

    def colour(self, L, gi):
        return self.spec.games[gi]['locs'][L[gi]][0]

    def safe(self, L):
        return all(self.colour(L, i) > 0 for i, g in enumerate(self.spec.games) if g['kind'] == 'Safety')

    def build_steps(self):
        ctx = self.ctx
        plan = self.plan
        sh, ih, sa, ia, sg, ig, xh, xa, xg = [], [], [], [], [], [], [], [], []
        for bi, b in enumerate(plan['blocks']):
            if bi == plan['soft']:
                sa += b['A']['G']
                ia += b['A']['init']
                xa += b['A'].get('XG', [])
                sg += b['G']['G']
                ig += b['G']['init']
                xg += b['G'].get('XG', [])
            else:
                sh += b['G']['G']
                ih += b['G']['init']
                xh += b['G'].get('XG', [])
        f = lambda lst: mk_and([of_formula(p, ctx) for p in lst])
        self.S_h, self.I_h, self.S_a, self.I_a, self.S_g, self.I_g = f(sh), f(ih), f(sa), f(ia), f(sg), f(ig)
        # X G p: p on every move except the first, which is the move from the `init` instance
        self.X_h, self.X_a, self.X_g = f(xh), f(xa), f(xg)
        # an escape is needed only when the block with assumptions has a safety assumption (initial, G or X G); GF
        # assumptions are handled by the GR(1) fixpoint itself
        self.has_soft = plan['soft'] is not None and any(x != TRUE for x in (self.S_a, self.I_a, self.X_a))
        # an `init` instance is needed for initial propositions (they hold on the first move only) and for X G (it
        # holds on every move but the first): both tell the first move apart
        self.has_init = any(x != TRUE for x in (self.I_h, self.I_a, self.I_g, self.X_h, self.X_a, self.X_g))

    def app(self, name, L, primed=True):
        xs = [x + '~' if primed else x for x in self.spec.states]
        return ('app', name + '_' + self.lname[L], xs)

    def cpre(self, L, cont, at_init=False):
        """Cpre_L[cont] as an output formula over X (cont: L' -> formula over X', the move's atoms)."""
        ctx = self.ctx
        S_h = mk_and([self.S_h, self.I_h]) if at_init else mk_and([self.S_h, self.X_h])
        S_a = mk_and([self.S_a, self.I_a]) if at_init else mk_and([self.S_a, self.X_a])
        S_g = mk_and([self.S_g, self.I_g]) if at_init else mk_and([self.S_g, self.X_g])
        moves, legal = [], []
        aut = self.plan.get('automaton')
        seen_legal = set()
        for L2, guards in self.succ[L]:
            if aut is None:
                g = mk_and([of_bool_term(gd, ctx) for gd in guards])
                if g == FALSE:
                    continue
                djs = [(dj, dj) for dj in disjuncts(g)]
            else:
                # the automaton's edge label is split into its disjuncts beside the games' (so that an update in
                # a label can be a top-level conjunct and get substituted); the legal-move test reads the games'
                # guards alone, since a complete automaton has a successor on every move
                g = mk_and([of_bool_term(gd, ctx) for i, gd in enumerate(guards) if i != aut])
                a = of_bool_term(guards[aut], ctx)
                if g == FALSE or a == FALSE:
                    continue
                djs = [(mk_and([dj, da]), dj) for dj in disjuncts(g) for da in disjuncts(a)]
            d2 = self.dom(L2, True)
            k = cont(L2)
            # the escape (an assumption fails on this move) and the ordinary move are quantified apart, so that an
            # update x' = t among the guarantees is a top-level conjunct and gets substituted
            if self.has_soft:
                esc = self.app(self.esc_name, L2) if self.safe(L2) else FALSE
                branches = [mk_and([mk_not(S_a), esc]), mk_and([S_a, S_g, k])]
            else:
                branches = [mk_and([S_g, k])]
            for dj, dl in djs:
                for br in branches:
                    moves.append(exists_next(mk_and([dj, d2, S_h, br]), ctx, self.opts.subst))
                lg = exists_next(mk_and([dl, d2]), ctx, self.opts.subst)
                if aut is not None:
                    key = repr(lg)
                    if key in seen_legal:
                        continue
                    seen_legal.add(key)
                legal.append(lg)
        step = mk_or(moves)
        vi = mk_or(legal)
        if vi == TRUE and not self.opts.keep_valid_input:
            body = step
        else:
            body = mk_or([mk_not(vi), step])
        ins = list(self.spec.inputs)
        fv = free_vars(body, set())
        ins = [i for i in ins if i in fv]
        return ('q', 'forall', ins, body) if ins else body

    def build(self):
        plan, ctx = self.plan, self.ctx
        kind = plan['kind']
        locs = list(self.locs)
        eqs = []  # (name, fix, L or 'init', body)
        live = plan['live']
        P = lambda name: (lambda L2: self.app(name, L2) if self.safe(L2) else FALSE)
        unsafe_false = lambda L, body: body if self.safe(L) else FALSE

        def fam(name, fix, body_of):
            for L in locs:
                eqs.append((name, fix, L, unsafe_false(L, body_of(L, False))))
            if self.has_init:
                eqs.append((name, fix, 'init', unsafe_false(self.init, body_of(self.init, True))))

        if self.has_soft:
            def cpre_esc(L, cont):
                save = self.has_soft
                self.has_soft = False
                S = (self.S_g, self.I_g, self.X_g, self.S_a, self.I_a, self.X_a)
                self.S_g = self.I_g = self.X_g = self.S_a = self.I_a = self.X_a = TRUE
                try:
                    return self.cpre(L, cont, False)
                finally:
                    self.S_g, self.I_g, self.X_g, self.S_a, self.I_a, self.X_a = S
                    self.has_soft = save

            def esc_fam(name, fix, body_of):
                for L in locs:
                    eqs.append((name, fix, L, unsafe_false(L, body_of(L))))
            # Esc: what is still owed once an assumption has failed on a move -- the games' objective and S_h alone,
            # a closed block of equations that the main ones read as a constant.  When the liveness is a game's, Esc
            # is that game's own fixpoint (Reachability, Buechi and co-Buechi are prefix-independent from a position
            # not yet won, so the position alone decides what is owed)
            gi = live
            if kind == 'reach':
                self.esc_name = 'EscR'
                esc_fam('EscR', 'mu', lambda L: TRUE if self.colour(L, gi) > 0 else cpre_esc(L, P('EscR')))
            elif kind == 'buechi':
                self.esc_name = 'EscG'
                esc_fam('EscG', 'nu', lambda L: self.here('EscLf', L, False))
                esc_fam('EscLf', 'mu', lambda L: cpre_esc(L, P('EscG') if self.colour(L, gi) > 0 else P('EscLf')))
            elif kind == 'cobuechi':
                self.esc_name = 'EscLf'
                esc_fam('EscLf', 'mu', lambda L: self.here('EscG', L, False))
                esc_fam('EscG', 'nu', lambda L: cpre_esc(L, P('EscG') if self.colour(L, gi) > 0 else P('EscLf')))
            else:
                esc_fam('Esc', 'nu', lambda L: cpre_esc(L, P('Esc')))
        if kind == 'safety':
            top = 'W'
            fam('W', 'nu', lambda L, i: self.cpre(L, P('W'), i))
        elif kind == 'F':
            top = 'R'
            g = of_formula(live, ctx)
            fam('Sf', 'nu', lambda L, i: self.cpre(L, P('Sf'), i))
            fam('R', 'mu', lambda L, i: self.cpre(L, lambda L2: mk_or([mk_and([g, P('Sf')(L2)]), P('R')(L2)]), i))
        elif kind == 'GF':
            gs = [of_formula(x, ctx) for x in live]
            top = 'Z'
            ys = ['Y%d' % (j + 1) for j in range(len(gs))] if len(gs) > 1 else ['Y']
            fam('Z', 'nu', lambda L, i: mk_and([self.here(y, L, i) for y in ys]))
            for y, gj in zip(ys, gs):
                fam(y, 'mu', lambda L, i, y=y, gj=gj: self.cpre(
                    L, lambda L2: mk_or([mk_and([gj, P('Z')(L2)]), P(y)(L2)]), i))
        elif kind == 'FG':
            g = of_formula(live, ctx)
            top = 'Y'
            fam('Y', 'mu', lambda L, i: self.here('X', L, i))
            fam('X', 'nu', lambda L, i: self.cpre(L, lambda L2: mk_or([mk_and([g, P('X')(L2)]), P('Y')(L2)]), i))
        elif kind == 'GR1':
            gl, al = live
            gs = [of_formula(x, ctx) for x in gl]
            as_ = [of_formula(x, ctx) for x in al]
            top = 'Z'
            ys = ['Y%d' % (j + 1) for j in range(len(gs))]
            fam('Z', 'nu', lambda L, i: mk_and([self.here(y, L, i) for y in ys]))
            for j, (y, gj) in enumerate(zip(ys, gs)):
                xs = ['X%d_%d' % (j + 1, k + 1) for k in range(len(as_))]
                fam(y, 'mu', lambda L, i, xs=xs: mk_or([self.here(x, L, i) for x in xs]))
                for x, ak in zip(xs, as_):
                    fam(x, 'nu', lambda L, i, x=x, y=y, gj=gj, ak=ak: self.cpre(
                        L, lambda L2: mk_or([mk_and([gj, P('Z')(L2)]), P(y)(L2), mk_and([mk_not(ak), P(x)(L2)])]), i))
        elif kind == 'reach':
            gi = live
            top = 'R'
            fam('R', 'mu', lambda L, i: TRUE if self.colour(L, gi) > 0 else self.cpre(L, P('R'), i))
        elif kind == 'buechi':
            gi = live
            top = 'G'
            fam('G', 'nu', lambda L, i: self.here('Lf', L, i))
            fam('Lf', 'mu', lambda L, i: self.cpre(L, P('G') if self.colour(L, gi) > 0 else P('Lf'), i))
        elif kind == 'cobuechi':
            gi = live
            top = 'Lf'
            fam('Lf', 'mu', lambda L, i: self.here('G', L, i))
            fam('G', 'nu', lambda L, i: self.cpre(L, P('G') if self.colour(L, gi) > 0 else P('Lf'), i))
        elif kind == 'parity':
            # min-even parity over the positions' priorities (the automaton's state, or the parity game's colour
            # turned into a priority): one predicate per priority and position, lowest priority outermost, nu for
            # an even priority; every level but the innermost is an alias of the next, and the innermost's Cpre
            # sends each successor to the level of its own priority (E. A. Emerson, C. S. Jutla, "Tree automata,
            # mu-calculus and determinacy", FOCS 1991)
            pri = self.priority
            prios = sorted({pri(L) for L in locs})
            top = 'P%d' % pri(self.init)
            for k, p in enumerate(prios):
                fix = 'nu' if p % 2 == 0 else 'mu'
                if k + 1 < len(prios):
                    fam('P%d' % p, fix, lambda L, i, nxt='P%d' % prios[k + 1]: self.here(nxt, L, i))
                else:
                    fam('P%d' % p, fix, lambda L, i: self.cpre(
                        L, lambda L2: self.app('P%d' % pri(L2), L2) if self.safe(L2) else FALSE, i))
        else:
            raise LLissyError(kind)
        return top, eqs

    def priority(self, L):
        """The min-even priority of a position: an automaton state's own (already min-even), or a ParityMaxOdd
        colour c turned into M - c + 2 with M the least odd number >= every colour, so that the largest colour is the
        least priority and an odd colour an even priority."""
        gi = self.plan['live']
        c = self.colour(L, gi)
        if self.spec.games[gi]['kind'] == 'Automaton':
            return c
        m = max(v[0] for v in self.spec.games[gi]['locs'].values())
        m += 1 - m % 2
        return m - c + 2

    def here(self, name, L, at_init):
        """The same position's predicate of another family (an alias body), at the init instance when at_init."""
        return ('app', name + '_' + (self.init_name if at_init else self.lname[L]), list(self.spec.states))

    def params(self):
        return list(self.spec.states)

    def render(self):
        top, eqs = self.build()
        pr = self.pr
        start = top + '_' + (self.init_name if self.has_init else self.lname[self.init])
        names = {}
        for name, fix, L, body in eqs:
            key = name + '_' + (self.init_name if L == 'init' else self.lname[L])
            names[key] = (fix, body, L)
        fixed = names
        # keep only the predicates reachable from the query
        reach, work = {start}, [start]
        while work:
            k = work.pop()
            for a in apps_of(fixed[k][1]):
                if a in fixed and a not in reach:
                    reach.add(a)
                    work.append(a)
        xs = self.spec.states
        dom0 = self.dom(self.init, False)
        q = mk_or([mk_not(dom0), ('app', start, list(xs))])
        q = ('q', 'forall', list(xs), q) if xs else q
        lines = [pr.formula(q, {})]
        lines.append('s.t.')
        params = ''.join('(' + pr.var_name(x) + ': ' + pr.sort_kw(self.spec.sort[x]) + ')' for x in xs)
        for key, (fix, body, L) in fixed.items():
            if key not in reach:
                continue
            lines.append(f'{key}{params}: bool ={fix} {pr.formula(body, {})};')
        return '\n'.join(lines) + '\n'


def apps_of(f, acc=None):
    acc = set() if acc is None else acc
    k = f[0]
    if k == 'app':
        acc.add(f[1])
    elif k == 'not':
        apps_of(f[1], acc)
    elif k in ('and', 'or'):
        for a in f[1]:
            apps_of(a, acc)
    elif k == 'q':
        apps_of(f[3], acc)
    return acc


# ---------------------------------------------------------------------------------------------------------------


def encode_text(text, opts):
    spec = Spec(parse_sexpr(text))
    try:
        plan = analyse(spec)
    except NotHandled as e:
        if e.stage != 'E2' or not getattr(opts, 'automaton', True):
            raise
        plan = analyse_e2(spec, opts)
    enc = Encoder(spec, plan, opts)
    return enc.render(), plan


def classify_text(text):
    try:
        spec = Spec(parse_sexpr(text))
    except LLissyError as e:
        return 'ERROR', str(e), ''
    try:
        plan = analyse(spec)
    except NotHandled as e:
        return e.stage, e.reason, ''
    games = ','.join(g['kind'] for g in spec.games) or '-'
    if plan['route'] == 'xg':
        return 'E2', 'X G p (E1 extension, kind %s)' % plan['kind'], games
    return 'E1', plan['kind'], games


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('inputs', nargs='*')
    ap.add_argument('-o', '--out')
    ap.add_argument('--classify', action='store_true')
    ap.add_argument('--no-subst', dest='subst', action='store_false')
    ap.add_argument('--bool-as-int', action='store_true')
    ap.add_argument('--keep-valid-input', action='store_true')
    ap.add_argument('--issy-operators', action='store_true')
    ap.add_argument('--self-test', action='store_true')
    ap.add_argument('--no-automaton', dest='automaton', action='store_false',
                    help='stage E1 (and its X G extension) only: report a file that needs an automaton as not handled')
    ap.add_argument('--ltl2tgba', help="Spot's ltl2tgba (default: $LTL2TGBA, ./ltl2tgba, then PATH)")
    ap.add_argument('--report', help='append one line per encoded file: name, stage, route, automaton states, '
                                     'priorities, the formula given to Spot')
    opts = ap.parse_args()
    if opts.self_test:
        return self_test()
    if opts.classify:
        for p in opts.inputs:
            with open(p) as fh:
                st, why, games = classify_text(fh.read())
            name = re.sub(r'\.llissy$', '', p.rsplit('/', 1)[-1])
            print(f'{name}\t{st}\t{why}\t{games}')
        return 0
    if len(opts.inputs) != 1:
        ap.error('one input file (or --classify FILES)')
    with open(opts.inputs[0]) as fh:
        text = fh.read()
    try:
        out, plan = encode_text(text, opts)
    except NotHandled as e:
        print(f'issy_llissy_to_hes: not handled ({e.stage}): {e.reason}', file=sys.stderr)
        return 2
    except LLissyError as e:
        print(f'issy_llissy_to_hes: error: {e}', file=sys.stderr)
        return 1
    if opts.report:
        name = re.sub(r'\.llissy$', '', opts.inputs[0].rsplit('/', 1)[-1])
        with open(opts.report, 'a') as fh:
            fh.write('\t'.join([name, plan['stage'], plan['route'], plan['kind'], str(plan.get('automaton_states', 0)),
                                 ','.join(map(str, plan.get('priorities', []))), plan.get('ltl', '')]) + '\n')
    if opts.out:
        with open(opts.out, 'w') as fh:
            fh.write(out)
    else:
        sys.stdout.write(out)
    return 0


SAMPLE = """(((input Int i) (state Int x)) (( () ((F (or (ap (> x 0)) (ap (= i 0))))) ))
 ( ( ((l0 1 true)) ((l0 l0 (or (= x~ (+ x i)) (= x~ (- x i))))) (l0 Safety) ) ))"""


def self_test():
    class O:
        subst, bool_as_int, keep_valid_input, issy_operators = True, False, False, False
    fails = 0

    def check(name, cond):
        nonlocal fails
        if not cond:
            fails += 1
            print('FAIL', name)

    out, plan = encode_text(SAMPLE, O())
    check('sample kind F', plan['kind'] == 'F')
    check('sample has mu R', 'R_l0(x: int): bool =mu' in out)
    check('sample substitutes x~', "exists" not in out)
    check('sample query', out.startswith('(forall (x: int). (R_l0 x))'))
    # ex 4.6-like: formula only, F with G updates
    ex = """(((state Int q) (state Int y) (input Int i)) ((() ((G (or (not (and (ap (> q 0)) (ap (> y 0))))
       (and (ap (= y~ 0)) (ap (= q~ i))))) (F (ap (<= q 0)))))) ())"""
    out, plan = encode_text(ex, O())
    check('ex46 kind', plan['kind'] == 'F')
    check('ex46 single location', '_top' in out)
    # classification of a non-E1 shape
    st, why, _ = classify_text("""(((state Int x)) ((() ((G (or (ap (> x 0)) (F (ap (= x 0)))))))) ())""")
    check('response not E1', st == 'E2')
    # Booleans stay Boolean, and an initial assumption makes an escape and an init pseudo-location
    b = """(((state Bool b) (input Int i)) ((((ap b)) ((G (ap (= b~ (not b))))))) ())"""
    out, plan = encode_text(b, O())
    check('bool sort', '(b: bool)' in out)
    check('init instance', 'W_init' in out and 'Esc_top' in out)
    # mixed Int/Real arithmetic: the Int side is read through to_real
    m = """(((input Real d) (state Real x) (state Int n)) ((() ((G (ap (<= x (+ n 1))))))) ())"""
    out, plan = encode_text(m, O())
    check('mixed to_real', '(x <= (to_real ((n + 1))))' in out)
    # X G p: exempt on the first move, so an init instance is made and the first move does not carry p
    xg = """(((state Int x) (input Int i)) ((() ((X (G (ap (> x 0))))))) ( ( ((l0 1 true)) ((l0 l0 (= x~ i))) (l0 Safety) ) ))"""
    out, plan = encode_text(xg, O())
    check('xg route', plan['route'] == 'xg' and plan['kind'] == 'safety')
    check('xg init free', 'W_init(x: int): bool =nu (forall (i: int). (W_l0 i))' in out)
    check('xg later moves', 'W_l0(x: int): bool =nu (forall (i: int). ((x > 0) /\\ (W_l0 i)))' in out)
    # a game location called `init` beside the pseudo-location gets a fresh name for the latter
    xi = xg.replace('l0', 'init')
    out, plan = encode_text(xi, O())
    check('init name clash', 'W_init_(' in out and 'W_init(' in out)
    # a ParityMaxOdd game: colours 1 (odd, good) and 2; max odd wins
    pg = """(((state Int x)) () ( ( ((a 1 true) (b 2 true)) ((a b (= x~ x)) (b a (= x~ x)) (a a (= x~ x))) (a ParityMaxOdd) ) ))"""
    out, plan = encode_text(pg, O())
    check('parity route', plan['route'] == 'parity')
    check('parity levels', 'P4_a(x: int): bool =nu ((P3_b x) \\/ (P4_a x))' in out and 'P3_b(x: int): bool =mu' in out)
    # HOA reading and the exactness check (a nondeterministic automaton is refused)
    hoa = """HOA: v1\nStates: 2\nStart: 0\nAP: 1 "p0"\nacc-name: parity min even 2\n--BODY--\nState: 0 {1}\n[t] 0\n[0] 1\nState: 1 {0}\n[0] 1\n[!0] 0\n--END--\n"""
    aut = automaton_of_hoa(hoa)
    check('hoa priorities', aut.priority == [3, 2])
    check('nondeterministic refused', check_exact(aut) is not None and 'nondeterministic' in check_exact(aut))
    aut.edges[0] = [('false', 0), (0, 1), (('not', 0), 0)]
    check('deterministic accepted', check_exact(aut) is None)
    # the automaton route, when Spot is at hand: a response G (p -> F q)
    try:
        ltl2tgba_path(getattr(O, 'ltl2tgba', None))
        have_spot = True
    except NotHandled:
        have_spot = False
    if have_spot:
        rs = """(((state Int x) (input Bool b)) ((() ((G (or (not (ap b)) (F (ap (> x 2))))))))
               ( ( ((l0 1 true)) ((l0 l0 (or (= x~ (+ x 1)) (= x~ 0)))) (l0 Safety) ) ))"""
        out, plan = encode_text(rs, O())
        check('dpa route', plan['route'] == 'dpa' and plan['automaton_states'] >= 2)
        check('dpa query', out.startswith('(forall (x: int). (P'))
    else:
        print('self-test: no ltl2tgba, the automaton route case skipped')
    if fails == 0:
        print('self-test: all passed')
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
