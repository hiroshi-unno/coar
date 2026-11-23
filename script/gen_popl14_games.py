#!/usr/bin/env python3
"""Generate the POPL 2014 games from the authors' ConSynth inputs, with the strategy templates dropped.

Source.  Beyene, Chaudhuri, Popeea and Rybalchenko, "A constraint-based approach to solving games on
infinite graphs", POPL 2014, pp. 221-233, https://doi.org/10.1145/2535838.2535860, Table 1 (games G1-G9).
The inputs are the authors' `.qarmc` files `ehsf/popl14/old/g1..g9` of ConSynth's benchmark tree, kept in
github.com/stanlysamuel/gensys (branch gensys-ltl, commit 1c80c45f, tools/consynth/Benchmarks/; no licence
stated, so neither the inputs nor the outputs are tracked).  `script/gen_ehsf_echc.py --fetch` downloads
them into benchmarks/ECHC/consynth-src/ and this script checks each against script/fetch/consynth.manifest.

What a template is, and what is dropped.  In these inputs the controlled player's move is written only
in a `skolem_template(Name, Args, _, Guard, Rel, ParamConstraint)`: a relation Rel_T between the
existential clause's universally quantified variables and its witnesses, with parameters T (constants the
tool chooses once, constrained by ParamConstraint).  The tool checks B /\\ Rel_T => H for the chosen T,
i.e. the template is the strategy space, and the clause `B => exists W. H` with no move in it asks a
different, trivial question.  The k-th template belongs to the k-th existential clause; its Args are the
clause's universal variables in order of first occurrence followed by the witnesses (checked: the counts
must agree).  The Guard is dropped.  The template becomes the player's move by one of two rules, chosen
per game (GAMES below says which and why):

  SK    (Skolem relation, parameters chosen per step)  B(x) => exists T. C(T) /\\ forall W. Rel_T(x, W) => H(W):
        the player picks the parameter values at every step instead of once, and the remaining
        nondeterminism of Rel_T (its disjuncts, the program's own branches) stays the opponent's.
        Written as two clauses through a fresh unknown Mid(x', T) (x' the variables of Rel_T among x):
        B => exists T. C /\\ Mid(x', T) and Mid(x', T) /\\ Rel_T => H.  When Rel_T is one conjunction
        G(x) /\\ W = e(x, T) with G free of T and W, the pair is the single clause
        B /\\ G => exists T W. C /\\ W = e /\\ H (exact when C is satisfiable, by the one-point rule).
        Used for the program games, where Rel_T is the program's transition relation with the suspect
        values replaced by parameters: the result is the program-repair reading (the environment
        schedules and resolves the program's choices, the controller picks the suspect values).
  SKEL  (skeleton)  B(x) => exists W. (\\/_i E_i(x, W)) /\\ H(W), E_i the equations of Rel_T's i-th DNF
        disjunct that have a witness on one side (parameters left in them are existential, with the
        ParamConstraint conjuncts that mention them): every move the template can make, with its
        strategy guards and coefficients dropped.  Used for Cinderella, whose move is unguarded in the
        paper (Section 2: she empties any two adjacent buckets).

Clause forms written (U = the player whose moves are universal, E = the existential player = Eve):
  ECHC   the source's clause set after the template rule, when it declares no wf: Horn clauses with
         existential heads, at most one unknown per body.  sat iff Eve wins (RULE SAFE, Figure 1 of the
         paper, is exact over arbitrary relations).
  UCHC   the complement dual of that ECHC (Lemma 4b.13.0 of the second-order proofs: each clause
         replaced by its contrapositive over the complement unknowns, de Morgan pushed to atoms, a fact
         becomes a goal); sat iff the ECHC is sat.
  muCLP  the nu-only HES of the ECHC (Theorem 4b.13: the greatest fixpoint of the body-indexed operator
         checked against the facts); valid iff the ECHC is sat.  In every .hes a quantified successor
         variable fixed by an equation is eliminated (exists over a disjunction distributes, forall over a
         disjunctive premise splits, then the one-point rule; exact), as the hand-written files write the
         successor into the unknown's arguments; skipped where it would grow a formula more than 8-fold.
  pfwnCSP  the source's clause set after the template rule, when it declares wf: the authors' proof-rule
         encoding (a ranking for reachability, a transitive closure for Buchi fairness) with
         (declare-wfp ...).  sat iff the rule holds.
  For a reachability rule (an existential head that conjoins a wf atom r(x, W) over the body unknown's
  arguments and the witnesses, the wf unknown occurring nowhere else): the rank is removed and the
  operator's least fixpoint is taken instead (muCLP mu: valid iff Eve wins; the stages of the least
  fixpoint are a ranking, and an infinite descent of a wf rank is impossible, so this is exact over
  arbitrary relations), and the opponent's safety game is written as the complement (ECHC: the
  complement nu-system, split through Mid; UCHC its dual), both sat iff the opponent wins.
  For the Buchi games G4, G5 (a product with the authors' Buchi automaton of the negated objective,
  fairness by a wf transitive closure): the muCLP is the co-Buchi product game the rule states,
  mu Y. nu X. Pre((not F /\\ X) \\/ Y), F the rule's accepting condition; no ECHC/UCHC (one fixpoint does
  not express it).
  G8 (Repair-Critical liveness): pfwnCSP only; see GAMES.

Every relation is read from the source (macros inlined, the template's Rel); only the choice of rule per
game, the sort and the expected winner are stated here.  Every form's expected verdict follows from the
expected winner (Table 1: the player named wins in every row).

Usage (from the repository root):
  python3 -I script/gen_popl14_games.py [--fetch] [--src DIR] [--out DIR] [--manifest FILE] [DEST]
--fetch downloads the nine sources (only those absent or not as pinned).  DEST, given by
`script/fetch_benchmarks.sh popl14-games`, must be OUT/ECHC/popl2014_games_gen.
With --printer BIN (a main.exe with the Printer's muclp_format), every muCLP game written is also printed as UCHC by
that Printer into OUT/UCHC/popl2014_games_gen_printed, so that this form has the muCLP file as its single source
(G4 and G5, whose queries mix least and greatest fixpoints, are refused and listed with the reason).
Writes OUT/<CLASS>/popl2014_games_gen/<stem>.<ext> for CLASS in ECHC, UCHC, muCLP, pfwnCSP and
OUT/ECHC/popl2014_games_gen/STATUS.tsv
(game, source, form, file, expected, rule, note).  Default OUT is benchmarks (files go to
benchmarks/<CLASS>/popl2014_games_gen/).  Exit 0 when every game has a record, 1 on a manifest mismatch.
"""

import argparse
import hashlib
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import qarmc_to_smt2 as q  # noqa: E402

GENSYS_COMMIT = '1c80c45f34a8462d7e93de68daebec7140d5ee62'
SUBDIR = 'popl2014_games_gen'

# game, source stem, rule, sort, Eve (the player named in Table 1, who wins in every row), stem, why
GAMES = [
    ('G1', 'g1-cindy-30', 'skel', 'Real', 'Cinderella', 'cinderella_c30_safety',
     'Cinderella G not overflow, overflow = some bucket >= 31 (pour 10 per round: c = 3.1 in the paper\'s '
     'units). SKEL: the template\'s round-robin register R becomes an inert state component (Eve sets it '
     'freely, nothing reads it).'),
    ('G2', 'g2-cindy-20', 'skel', 'Real', 'Cinderella', 'cinderella_c20_safety',
     'Cinderella G not overflow, overflow = some bucket >= 21 (c = 2.1). The body atom id(cindy) names '
     'the Skolem relation by the tool\'s convention and is dropped.'),
    ('G3', 'g3-stepmother-14', 'sk', 'Real', 'Stepmother', 'cinderella_c14_stepmother_reach',
     'Stepmother F overflow, overflow = some bucket > 14 (c = 1.4); Cinderella (cinderella macro) moves '
     'first. The template is one conjunction B\' = B + D with D the parameters, so SK is the closure '
     'exists D (the stepmother macro of the same file).'),
    ('G4', 'g4-parity', 'skel', 'Real', 'Cinderella', 'cinderella_buchi_g4',
     'Buchi (win(0)): the authors\' automaton for FG(some bucket >= 15) read universally, fairness by '
     'wf(fair).'),
    ('G5', 'g5-parity', 'skel', 'Real', 'Cinderella', 'cinderella_parity_g5',
     'win(0) or win(2): the authors\' automaton for the negated objective read universally, fairness by '
     'wf(fair).'),
    ('G6', 'g6-repair-lock', 'sk', 'Int', 'controller', 'repair_lock_suspect',
     'Repair-Lock G not error. SK: the environment takes the program\'s transitions, the controller picks '
     'the suspect values gl\' = T1 (at pc 2) and T2 (at pc 6) per step, within ParamConstraint [0, 150000].'),
    ('G7', 'g7-repair-critsec', 'sk', 'Int', 'controller', 'repair_critical_suspect',
     'Repair-Critical G dst. The deterministic transitions (nextDT) are universal in the source; SK makes '
     'the controller pick t1b\' in {0,1} at thread 1\'s l2, enabled at pc1 = 2 only.'),
    ('G8', 'g8-repair-critical', 'sk', 'Int', 'controller', 'repair_critical_progress',
     'Repair-Critical G(at p -> F not at p) under the fairness counters K1, K2 of the paper\'s reference '
     '[36]: pfwnCSP only. Its AF obligations rank the unrestricted transition relation `next` (t1b free at '
     'l2) from the states the controller\'s strategy reaches, so the encoding is a sound sufficient '
     'condition, not a game whose winning region a single nu or mu system states, and its ranks are kinds '
     '(Theorem 4b.13 excludes them; no complement dual exists for a wf).'),
    ('G9', 'g9-synth-synchronization', 'sk', 'Int', 'controller', 'synth_synchronization_suspect',
     'Synth-Synchronization G not error, three existential clauses (one per thread). SK: the environment '
     'schedules the thread and the controller picks, per step, whether the thread runs a single statement '
     'or an atomic section (T1, T2); an atomic section whose final test fails blocks, as in the input.'),
]


class Gen(Exception):
    pass


# ---------------------------------------------------------------- formulas (q's tuples, plus quantifiers)
# ('exists', vars, f) ('forall', vars, f) ('imp', a, b) in addition to q's.

def conj_items(fs):
    out = []
    for f in fs:
        if f[0] == 'and':
            out.extend(conj_items(f[1]))
        elif f[0] != 'true':
            out.append(f)
    return out


def conj(fs):
    out = conj_items(fs)
    if any(f[0] == 'false' for f in out):
        return ('false',)
    return out[0] if len(out) == 1 else ('and', out) if out else ('true',)


def fv(f, acc=None):
    acc = set() if acc is None else acc
    k = f[0]
    if k in ('and', 'or'):
        for g in f[1]:
            fv(g, acc)
    elif k == 'not':
        fv(f[1], acc)
    elif k == 'imp':
        fv(f[1], acc)
        fv(f[2], acc)
    elif k == 'cmp':
        q.tvars(f[2], acc)
        q.tvars(f[3], acc)
    elif k == 'pred':
        for a in f[2]:
            q.tvars(a, acc)
    elif k in ('exists', 'forall'):
        acc |= fv(f[2]) - set(f[1])
    return acc


def sub(f, s):
    """Substitution; the bound variables of a quantifier are never in s's domain or range here (all
    generated names are distinct), which callers ensure by renaming."""
    k = f[0]
    if k in ('and', 'or'):
        return (k, [sub(g, s) for g in f[1]])
    if k == 'not':
        return ('not', sub(f[1], s))
    if k == 'imp':
        return ('imp', sub(f[1], s), sub(f[2], s))
    if k == 'cmp':
        return ('cmp', f[1], q.subst_t(f[2], s), q.subst_t(f[3], s))
    if k == 'pred':
        return ('pred', f[1], [q.subst_t(a, s) for a in f[2]])
    if k in ('exists', 'forall'):
        s2 = {x: y for x, y in s.items() if x not in f[1]}
        return (k, f[1], sub(f[2], s2))
    return f


def neg(f):
    """not f pushed to atoms; an unknown P becomes its complement P__bar."""
    k = f[0]
    if k == 'true':
        return ('false',)
    if k == 'false':
        return ('true',)
    if k == 'and':
        return ('or', [neg(g) for g in f[1]])
    if k == 'or':
        return ('and', [neg(g) for g in f[1]])
    if k == 'not':
        return dual_pos(f[1])
    if k == 'imp':
        return conj([dual_pos(f[1]), neg(f[2])])
    if k == 'cmp':
        return ('cmp', {'=': '!=', '!=': '=', '<': '>=', '>=': '<', '>': '<=', '<=': '>'}[f[1]], f[2], f[3])
    if k == 'pred':
        return ('pred', bar(f[1]), f[2])
    if k == 'exists':
        return ('forall', f[1], neg(f[2]))
    if k == 'forall':
        return ('exists', f[1], neg(f[2]))
    raise AssertionError(f)


def dual_pos(f):
    """f itself with unknowns complemented twice (identity); f must be predicate-free here."""
    if has_pred(f):
        raise Gen('an unknown under negation')
    return f


def has_pred(f):
    k = f[0]
    if k == 'pred':
        return True
    if k in ('and', 'or'):
        return any(has_pred(g) for g in f[1])
    if k in ('not',):
        return has_pred(f[1])
    if k == 'imp':
        return has_pred(f[1]) or has_pred(f[2])
    if k in ('exists', 'forall'):
        return has_pred(f[2])
    return False


def bar(p):
    return p + '__bar'


# ---------------------------------------------------------------- printing

def smt_t(t, real):
    k = t[0]
    if k == 'var':
        return 'x_' + t[1]
    if k == 'int':
        s = ('%d.0' if real else '%d') % abs(t[1])
        return s if t[1] >= 0 else '(- %s)' % s
    if k == 'neg':
        return '(- %s)' % smt_t(t[1], real)
    return '(%s %s %s)' % ({'add': '+', 'sub': '-', 'mul': '*'}[k], smt_t(t[1], real), smt_t(t[2], real))


def smt_f(f, sort):
    real = sort == 'Real'
    k = f[0]
    if k in ('true', 'false'):
        return k
    if k in ('and', 'or'):
        if not f[1]:
            return 'true' if k == 'and' else 'false'
        if len(f[1]) == 1:
            return smt_f(f[1][0], sort)
        return '(%s %s)' % (k, ' '.join(smt_f(g, sort) for g in f[1]))
    if k == 'not':
        return '(not %s)' % smt_f(f[1], sort)
    if k == 'imp':
        return '(=> %s %s)' % (smt_f(f[1], sort), smt_f(f[2], sort))
    if k == 'cmp':
        if f[1] == '!=':
            return '(not (= %s %s))' % (smt_t(f[2], real), smt_t(f[3], real))
        return '(%s %s %s)' % (f[1], smt_t(f[2], real), smt_t(f[3], real))
    if k == 'pred':
        return '(%s %s)' % (f[1], ' '.join(smt_t(a, real) for a in f[2])) if f[2] else f[1]
    if k in ('exists', 'forall'):
        if not f[1]:
            return smt_f(f[2], sort)
        return '(%s (%s) %s)' % (k, ' '.join('(x_%s %s)' % (v, sort) for v in f[1]), smt_f(f[2], sort))
    raise AssertionError(f)


def hes_t(t, real):
    k = t[0]
    if k == 'var':
        return 'x_' + t[1]
    if k == 'int':
        s = ('%d.0' if real else '%d') % abs(t[1])
        return s if t[1] >= 0 else '(%s - %s)' % ('0.0' if real else '0', s)
    if k == 'neg':
        return '(%s - %s)' % ('0.0' if real else '0', hes_t(t[1], real))
    return '(%s %s %s)' % (hes_t(t[1], real), {'add': '+', 'sub': '-', 'mul': '*'}[k], hes_t(t[2], real))


def hes_f(f, sort):
    real = sort == 'Real'
    s = sort.lower()
    k = f[0]
    if k in ('true', 'false'):
        return k
    if k in ('and', 'or'):
        if not f[1]:
            return 'true' if k == 'and' else 'false'
        if len(f[1]) == 1:
            return hes_f(f[1][0], sort)
        return '(' + (' /\\ ' if k == 'and' else ' \\/ ').join(hes_f(g, sort) for g in f[1]) + ')'
    if k == 'not':
        return '(not %s)' % hes_f(f[1], sort)
    if k == 'imp':
        return '(%s => %s)' % (hes_f(f[1], sort), hes_f(f[2], sort))
    if k == 'cmp':
        return '(%s %s %s)' % (hes_t(f[2], real), f[1], hes_t(f[3], real))
    if k == 'pred':
        return '(%s %s)' % (hname(f[1]), ' '.join('(%s)' % hes_t(a, real) for a in f[2]))
    if k in ('exists', 'forall'):
        if not f[1]:
            return hes_f(f[2], sort)
        return '(%s %s. %s)' % (k, ' '.join('(x_%s: %s)' % (v, s) for v in f[1]), hes_f(f[2], sort))
    raise AssertionError(f)


def hname(p):
    return 'P_' + p


# ---------------------------------------------------------------- clauses
# A clause: dict(body=[unknown atoms], phi=formula (predicate-free), head=formula); every free variable
# is universally quantified.

def clause_smt(c, sort):
    body = conj(c['body'] + [c['phi']])
    f = ('imp', body, c['head'])
    vs = sorted(fv(f))
    return '(assert %s)' % smt_f(('forall', vs, f), sort)


def preds_in(f, acc):
    k = f[0]
    if k == 'pred':
        acc[f[1]] = len(f[2])
    elif k in ('and', 'or'):
        for g in f[1]:
            preds_in(g, acc)
    elif k in ('not',):
        preds_in(f[1], acc)
    elif k == 'imp':
        preds_in(f[1], acc)
        preds_in(f[2], acc)
    elif k in ('exists', 'forall'):
        preds_in(f[2], acc)
    return acc


def arities(clauses):
    acc = {}
    for c in clauses:
        for a in c['body']:
            preds_in(a, acc)
        preds_in(c['head'], acc)
    return acc


def to_smt2(clauses, sort, header, wf=()):
    out = ['; ' + line if line else ';' for line in header]
    out.append('(set-logic HORN)')
    for p, n in sorted(arities(clauses).items()):
        out.append('(declare-%s %s (%s) Bool)' % ('wfp' if p in wf else 'fun', p, ' '.join([sort] * n)))
    out.extend(clause_smt(c, sort) for c in clauses)
    out.append('(check-sat)')
    return '\n'.join(out) + '\n'


def dual(clauses):
    """Lemma 4b.13.0: phi /\\ P(t) => psi  becomes  phi /\\ not psi => Pbar(t); a fact phi => psi becomes the
    goal phi /\\ not psi => false (not psi with every unknown complemented)."""
    out = []
    for c in clauses:
        if len(c['body']) > 1:
            raise Gen('a body with two unknowns has no single-head dual')
        nh = neg(c['head'])
        if c['body']:
            a = c['body'][0]
            out.append(dict(body=[], phi=conj([c['phi'], nh]), head=('pred', bar(a[1]), a[2])))
        else:
            out.append(dict(body=[], phi=conj([c['phi'], nh]), head=('false',)))
    return out


def uchc_smt(dclauses, sort, header):
    """A definite system whose bodies may hold unknowns under forall: printed with each clause's free
    variables universal (an unknown in phi is the body's)."""
    out = ['; ' + line if line else ';' for line in header]
    out.append('(set-logic HORN)')
    for p, n in sorted(arities([dict(body=[c['phi']], head=c['head']) for c in dclauses]).items()):
        out.append('(declare-fun %s (%s) Bool)' % (p, ' '.join([sort] * n)))
    for c in dclauses:
        f = ('imp', c['phi'], c['head'])
        out.append('(assert %s)' % smt_f(('forall', sorted(fv(f)), f), sort))
    out.append('(check-sat)')
    return '\n'.join(out) + '\n'


def operator(clauses):
    """Per unknown P: [(params, formula)] with P(params) <= formula the body-indexed conjunct of
    Theorem 4b.13 (forall x. (u = t /\\ phi) => psi, parameters renamed into the argument variables when
    the arguments are distinct variables), and the facts' formulas (the query)."""
    eqs, query = {}, []
    for c in clauses:
        if not c['body']:
            f = ('imp', c['phi'], c['head'])
            query.append(('forall', sorted(fv(f)), f))
            continue
        a = c['body'][0]
        n = len(a[2])
        params = ['p%d' % i for i in range(n)]
        ren, eqsf = {}, []
        for p, t in zip(params, a[2]):
            if t[0] == 'var' and t[1] not in ren:
                ren[t[1]] = ('var', p)
            else:
                eqsf.append(('cmp', '=', ('var', p), t))
        f = ('imp', conj([sub(g, ren) for g in eqsf] + [sub(c['phi'], ren)]), sub(c['head'], ren))
        f = ('forall', sorted(fv(f) - set(params)), f)
        eqs.setdefault(a[1], []).append(f)
    return eqs, query


def to_hes(clauses, sort, header, fix='nu', order=None):
    eqs, query = operator(clauses)
    ar = arities(clauses)
    names = order or sorted(ar)
    lines = ['/* ' + '\n'.join(header) + ' */']
    lines.append(hes_f(op1(conj(query)), sort) if query else 'true')
    lines.append('s.t.')
    s = sort.lower()
    for p in names:
        params = ' '.join('(x_p%d: %s)' % (i, s) for i in range(ar[p]))
        lines.append('%s %s: bool =%s %s;' % (hname(p), params, fix, hes_f(op1(conj(eqs.get(p, []))), sort)))
    return '\n'.join(lines) + '\n'


def mu_query_hes(clauses, sort, header, names):
    """The least-fixpoint reading of the same operator (used for a reachability rule with its rank
    removed): valid iff every fact holds under the least fixpoint."""
    return to_hes(clauses, sort, header, fix='mu', order=names)


# ---------------------------------------------------------------- reading a source file

class Source:
    def __init__(self, text, sort):
        self.pb = q.Problem()
        self.pb.stutter = False
        self.sort = sort
        self.templates, self.wf, self.terms, self.dropped = [], [], [], []
        for t in q.Reader(q.lex(text)).clauses():
            if t[0] == 'app' and t[1] == ':=' and len(t[2]) == 2:
                lhs, rhs = t[2]
                ps = [a[1] for a in lhs[2]]
                if len(set(ps)) != len(ps) or any(a[0] != 'var' for a in lhs[2]):
                    raise Gen('macro %s with a repeated or non-variable parameter' % lhs[1])
                self.pb.macros[(lhs[1], len(ps))] = (ps, rhs)
            elif t[0] == 'app' and t[1] == 'skolem_template':
                self.templates.append(t)
            elif t[0] == 'app' and t[1] == 'wf':
                a = t[2][0]
                self.wf.append(a[2][0][1])
            elif t[0] == 'app' and t[1] in ('query_naming', 'query_finite_sorts', 'template', 'prog_rep'):
                pass
            else:
                self.terms.append(t)
        self.fresh = 0
        self.notes = []

    def fresh_name(self, base):
        self.fresh += 1
        return '%s_%d' % (base.lstrip('_'), self.fresh)

    def form(self, t):
        return self.pb.formula(t, 'body', True)

    def clauses(self, rule):
        """The source clauses with each existential clause's template applied by `rule`."""
        out, k = [], 0
        for t in self.terms:
            t = self.pb.rename_anon(t)
            if t[0] == 'app' and t[1] == ':-' and len(t[2]) == 2:
                head, body = t[2]
            else:
                head, body = t, ('app', 'true', [])
            bconj = []
            for c in self.pb.src_conj(body):
                if c[0] == 'app' and c[1] == 'id':
                    self.dropped.append(q.show(c))
                    continue
                bconj.append(c)
            order = []
            for c in bconj:
                for v in self.vars_in_order(c):
                    if v not in order:
                        order.append(v)
            bf = [self.form(c) for c in bconj]
            flat = []
            for f in bf:
                g = conj([f])
                flat.extend(g[1] if g[0] == 'and' else [] if g[0] == 'true' else [g])
            body_preds = [f for f in flat if f[0] == 'pred']
            phi = conj([f for f in flat if f[0] != 'pred'])
            if head[0] == 'app' and head[1] == 'exists':
                ws = [w[1] for w in head[2][0][1]]
                h = conj([self.form(c) for c in self.pb.src_conj(head[2][1])])
                if k >= len(self.templates):
                    raise Gen('an existential clause without a template')
                tmpl = self.templates[k]
                k += 1
                out.extend(self.apply(rule, tmpl, order, ws, body_preds, phi, h))
            else:
                hf = conj([self.form(c) for c in self.pb.src_conj(head)])
                out.append(dict(body=body_preds, phi=phi, head=hf))
        if k != len(self.templates):
            raise Gen('%d templates for %d existential clauses' % (len(self.templates), k))
        return out

    def vars_in_order(self, t):
        if t[0] == 'var':
            return [t[1]]
        if t[0] == 'app':
            out = []
            for a in t[2]:
                out.extend(self.vars_in_order(a))
            return out
        return []

    def apply(self, rule, tmpl, order, ws, body_preds, phi, h):
        name, args, _, _guard, rel, pc = tmpl[2]
        targs = [a[1] for a in args[1]]
        if len(targs) != len(order) + len(ws):
            raise Gen('template %s has %d arguments for %d universal and %d witness variables'
                      % (q.show(name), len(targs), len(order), len(ws)))
        ren = {a: ('var', v) for a, v in zip(targs, order + ws)}
        tv = set(self.vars_in_order(rel)) | set(self.vars_in_order(pc))
        params = sorted(tv - set(targs))
        for p in params:
            ren[p] = ('var', self.fresh_name(p))
        params = [ren[p][1] for p in params]
        relf = sub(self.form(rel), ren)
        pcf = sub(self.form(pc), ren)
        ds = q.dnf(relf)
        if ds is None:
            raise Gen('template relation too large')
        wset = set(ws)
        if rule == 'skel':
            moves = []
            for d in ds:
                eqs = [l for l in d if l[0] == 'cmp' and l[1] == '='
                       and ((l[2][0] == 'var' and l[2][1] in wset) or (l[3][0] == 'var' and l[3][1] in wset))]
                m = conj(eqs)
                if m not in moves:
                    moves.append(m)
            mv = ('or', moves)
            used = fv(mv) & set(params)
            pcs = [g for g in (pcf[1] if pcf[0] == 'and' else [pcf]) if fv(g) & used]
            head = ('exists', ws + sorted(used), conj([mv] + pcs + [h]))
            self.notes.append('SKEL move of %s: %d distinct moves' % (q.show(name), len(moves)))
            return [dict(body=body_preds, phi=phi, head=head)]
        # SK
        if len(ds) == 1:
            d = ds[0]
            fixed, rest = {}, []
            for l in d:
                if l[0] == 'cmp' and l[1] == '=' and l[2][0] == 'var' and l[2][1] in wset \
                        and l[2][1] not in fixed and not (q.tvars(l[3], set()) & wset):
                    fixed[l[2][1]] = l[3]
                elif l[0] == 'cmp' and l[1] == '=' and l[3][0] == 'var' and l[3][1] in wset \
                        and l[3][1] not in fixed and not (q.tvars(l[2], set()) & wset):
                    fixed[l[3][1]] = l[2]
                else:
                    rest.append(l)
            if set(fixed) == wset and not any(fv(l) & (wset | set(params)) for l in rest):
                head = ('exists', ws + params, conj([pcf] + [('cmp', '=', ('var', w), fixed[w]) for w in ws] + [h]))
                self.notes.append('SK %s: one conjunction, written as the closure (guard into the body)'
                                  % q.show(name))
                return [dict(body=body_preds, phi=conj([phi] + rest), head=head)]
        mid = 'mid_' + q.show(name)
        xs = [v for v in order if v in fv(relf)]
        margs = [('var', v) for v in xs + params]
        self.notes.append('SK %s: %d disjuncts, through %s(%d)' % (q.show(name), len(ds), mid, len(margs)))
        c1 = dict(body=body_preds, phi=phi, head=('exists', params, conj([pcf, ('pred', mid, margs)])))
        c2 = dict(body=[('pred', mid, margs)], phi=relf, head=h)
        return [c1, c2]


# ---------------------------------------------------------------- the forms

# ---------------------------------------------------------------- one-point elimination (muCLP only)

MAX_SPLIT = 64


def solve_eqs(vs, items):
    """Eliminate bound variables fixed by an equation v = e (e free of v), one at a time, substituting into the
    other items: exists/forall v. (v = e /\\ F) is F[v := e] (the one-point rule).  Returns (vars left, items)."""
    vs, items = list(vs), list(items)
    changed = True
    while changed:
        changed = False
        for i, l in enumerate(items):
            if l[0] != 'cmp' or l[1] != '=':
                continue
            for a, b in ((l[2], l[3]), (l[3], l[2])):
                if a[0] == 'var' and a[1] in vs and a[1] not in q.tvars(b, set()):
                    v = a[1]
                    rest = items[:i] + items[i + 1:]
                    items = [sub(g, {v: b}) for g in rest]
                    vs.remove(v)
                    changed = True
                    break
            if changed:
                break
    return vs, items


def split_or(items):
    """items with one 'or' item whose disjuncts are distributed: a list of item lists, or None."""
    def disj(g):
        return [x for d in g[1] for x in (disj(d) if d[0] == 'or' else [d])]
    for i, g in enumerate(items):
        if g[0] == 'or' and len(disj(g)) <= MAX_SPLIT:
            return [items[:i] + conj_items([d]) + items[i + 1:] for d in disj(g)]
    return None


def op1(f):
    """onepoint(f), unless distributing the disjunctions multiplies the formula's size by more than 8 (G5's
    26-transition automaton read twice per round would grow it 270-fold); then f as it is."""
    g = onepoint(f)
    return g if len(repr(g)) <= 8 * len(repr(f)) else f


def onepoint(f):
    """An equivalent formula with quantified variables fixed by equations eliminated: exists distributes over a
    disjunction of its body and forall over a disjunction in its premise, then the one-point rule applies.
    Exact over any structure (no division, no bound); used to write the muCLP the way the hand-written files are
    written (a successor substituted into the unknown), which the fixpoint solvers handle far better than an
    equation under a quantifier."""
    k = f[0]
    if k in ('and', 'or'):
        return (k, [onepoint(g) for g in f[1]])
    if k == 'not':
        return ('not', onepoint(f[1]))
    if k == 'imp':
        return ('imp', onepoint(f[1]), onepoint(f[2]))
    if k == 'exists':
        vs = f[1]
        items = conj_items([onepoint(f[2])])
        parts = split_or(items) if set(vs) & fv(conj(items)) else None
        alts = parts if parts is not None else [items]
        out = []
        for it in alts:
            v2, it2 = solve_eqs(vs, it)
            body = conj(it2)
            v2 = [v for v in v2 if v in fv(body)]
            out.append(('exists', v2, body) if v2 else body)
        return out[0] if len(out) == 1 else ('or', out)
    if k == 'forall':
        vs = f[1]
        body = onepoint(f[2])
        if body[0] != 'imp':
            v2 = [v for v in vs if v in fv(body)]
            return ('forall', v2, body) if v2 else body
        prem = conj_items([body[1]])
        parts = split_or(prem)
        alts = parts if parts is not None else [prem]
        out = []
        for it in alts:
            # the conclusion rides along (wrapped, so it is never taken as an equation) and receives the same
            # substitutions as the premise
            v2, it2 = solve_eqs(vs, it + [('not', ('not', body[2]))])
            concl = it2[-1][1][1]
            g = ('imp', conj(it2[:-1]), concl)
            v2 = [v for v in v2 if v in fv(g)]
            out.append(('forall', v2, g) if v2 else g)
        return out[0] if len(out) == 1 else ('and', out)
    return f


def blob_sha1(data):
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def manifest(path):
    out = {}
    with open(path) as fh:
        for line in fh:
            if line.startswith('#') or not line.strip():
                continue
            p, sha, _ = line.rstrip('\n').split('\t')
            out[p] = sha
    return out


def header(game, src, rule, form, why, expected, extra):
    h = ['Game %s of Beyene, Chaudhuri, Popeea, Rybalchenko, "A constraint-based approach to solving games' % game,
         'on infinite graphs", POPL 2014, https://doi.org/10.1145/2535838.2535860 (Table 1).',
         'Generated by script/gen_popl14_games.py from the authors\' ConSynth input %s' % src,
         '(github.com/stanlysamuel/gensys @ %s, tools/consynth/Benchmarks/); template rule %s.' % (GENSYS_COMMIT[:8], rule.upper()),
         why]
    h += extra
    h.append('Form: %s.' % form)
    h.append('expected: %s' % expected)
    return h


def strip_wf(clauses, wf):
    """Remove the wf atoms (rank conjuncts) from heads; refuse a wf unknown anywhere else."""
    out = []

    def strip(f):
        if f[0] == 'pred' and f[1] in wf:
            return ('true',)
        if f[0] in ('and', 'or'):
            return conj([strip(g) for g in f[1]]) if f[0] == 'and' else ('or', [strip(g) for g in f[1]])
        if f[0] == 'exists':
            return ('exists', f[1], strip(f[2]))
        return f
    for c in clauses:
        if any(a[1] in wf for a in c['body']):
            raise Gen('a wf unknown in a body')
        out.append(dict(body=c['body'], phi=c['phi'], head=strip(c['head'])))
    return out


def complement_echc(clauses):
    """For a linear system whose every unknown has one rule P(x) /\\ phi => psi, and whose facts fix one
    initial point: the complement nu-system Q(x) => exists x'. phi /\\ not psi[P := not Q], written as ECHC:
    psi's existential witnesses W become universal after negation, so the shape
    phi => exists W. E(W) /\\ P(W)  turns into  Q(x) => exists y. phi /\\ Mid(y), Mid(y) /\\ E => Q(W),
    with y the clause's variables other than x that E mentions.  Facts init => P(t) become init => Q(t)
    (one initial point: the complement holds at it iff P does not)."""
    out, rules = [], {}
    for c in clauses:
        if not c['body']:
            h = c['head']
            if h[0] != 'pred':
                raise Gen('a fact with a non-atomic head')
            out.append(dict(body=[], phi=c['phi'], head=('pred', 'q_' + h[1], h[2])))
            continue
        a = c['body'][0]
        if a[1] in rules:
            raise Gen('two rules for one unknown')
        rules[a[1]] = c
        xs = [t[1] for t in a[2]]
        h = c['head']
        if h[0] != 'exists':
            raise Gen('a rule head without a witness')
        ws = h[1]
        parts = h[2][1] if h[2][0] == 'and' else [h[2]]
        atoms = [g for g in parts if g[0] == 'pred']
        cons = conj([g for g in parts if g[0] != 'pred'])
        if len(atoms) != 1:
            raise Gen('a rule head with %d unknowns' % len(atoms))
        at = atoms[0]
        ys = sorted((fv(cons) | fv(c['phi'])) - set(ws) - set(xs))
        ys = [y for y in ys if y in fv(cons)]
        mid = 'mid_c_' + a[1]
        margs = [('var', v) for v in xs + ys]
        out.append(dict(body=[('pred', 'q_' + a[1], a[2])], phi=('true',),
                        head=('exists', sorted(fv(c['phi']) - set(xs)), conj([c['phi'], ('pred', mid, margs)]))))
        out.append(dict(body=[('pred', mid, margs)], phi=cons, head=('pred', 'q_' + at[1], at[2])))
    return out


def gen_buchi(src, sort):
    """G4/G5: the co-Buchi product game of the authors' rule (see the module doc)."""
    S = src
    fm = lambda name, args: S.pb.formula(('app', name, [('var', a) for a in args]), 'body', False)  # noqa
    b = ['B1', 'B2', 'B3', 'B4', 'B5']
    bp = [x + 'p' for x in b]
    bpp = [x + 'pp' for x in b]
    adam = conj([fm('stepmother', b + bp), fm('nextBA', ['PC'] + bp + ['PCp'])])
    tmpl = S.templates[0]
    # the SKEL move of the template, with its Args renamed to (B, PC, Bp, PCp, Bpp)
    order = b + ['PC'] + bp + ['PCp']
    cl = S.apply('skel', tmpl, order, bpp, [], ('true',), ('pred', 'HOLE', []))[0]
    eve = cl['head']   # exists Bpp. moves /\ HOLE
    F = ('or', [fm('accBA', ['PC']), fm('accBA', ['PCp'])])
    nxt = fm('nextBA', ['PCp'] + bpp + ['PCpp'])
    X = ('pred', 'X', [('var', v) for v in bpp + ['PCpp']])
    Y = ('pred', 'Y', [('var', v) for v in bpp + ['PCpp']])
    target = ('forall', ['PCpp'], ('imp', nxt, ('or', [conj([neg(F), X]), Y])))

    def fill(f):
        if f == ('pred', 'HOLE', []):
            return target
        if f[0] in ('and', 'or'):
            return (f[0], [fill(g) for g in f[1]])
        if f[0] in ('exists', 'forall'):
            return (f[0], f[1], fill(f[2]))
        return f
    xbody = ('forall', bp + ['PCp'], ('imp', adam, fill(eve)))
    init = conj([fm('init', b), fm('initBA', ['PC0']), fm('nextBA', ['PC0'] + b + ['PC'])])
    query = ('forall', b + ['PC0', 'PC'], ('imp', init, ('pred', 'Y', [('var', v) for v in b + ['PC']])))
    s = sort.lower()
    params = ' '.join('(x_%s: %s)' % (v, s) for v in b + ['PC'])
    return query, [('Y', params, 'mu', ('pred', 'X', [('var', v) for v in b + ['PC']])),
                   ('X', params, 'nu', xbody)]


GENSYS_RAW = 'https://raw.githubusercontent.com/stanlysamuel/gensys/%s/tools/consynth/Benchmarks/%s'


def fetch_sources(src, man):
    """Download each game's source into SRC unless a file there already has the pinned git blob sha1; a download
    is written only when it has that sha1.  Returns the number of sources that could not be placed.  Reads the
    network only for an absent or differing file, so a second run is offline."""
    import urllib.request
    bad = 0
    for _, stem_src, *_ in GAMES:
        rel = 'ehsf/popl14/old/%s.qarmc' % stem_src
        dst = os.path.join(src, rel)
        if os.path.isfile(dst):
            with open(dst, 'rb') as fh:
                if blob_sha1(fh.read()) == man.get(rel):
                    continue
        try:
            with urllib.request.urlopen(GENSYS_RAW % (GENSYS_COMMIT, rel), timeout=60) as r:
                data = r.read()
        except OSError as e:
            print('cannot fetch %s: %s' % (rel, e), file=sys.stderr)
            bad += 1
            continue
        if blob_sha1(data) != man.get(rel):
            print('fetched %s does not match the manifest' % rel, file=sys.stderr)
            bad += 1
            continue
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        with open(dst, 'wb') as fh:
            fh.write(data)
    return bad


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as fh:
        fh.write(text)


PRINTED_SUBDIR = 'popl2014_games_gen_printed'


def print_uchc(binary, out_root, rows):
    """Print every muCLP game written above as UCHC with main.exe's Printer (muclp_format UCHC; lib/muCLP/toChc.ml),
    so that this form has the muCLP file as its one source.  The label follows
    the first line the printer writes ('satisfiable iff the query is valid' or '... invalid') and the muCLP file's
    expected verdict.  A game the printer refuses (a query mixing least and greatest fixpoints: G4, G5) gets a
    STATUS row with the printer's reason.  Returns the number of failures (not refusals)."""
    import subprocess
    import tempfile
    failed = 0
    with tempfile.TemporaryDirectory() as d:
        cfg = os.path.join(d, 'printer.json')
        with open(cfg, 'w') as fh:
            fh.write('["Printer",{"muclp_format":["UCHC"]}]\n')
        for r in list(rows):
            game, srcname, form, rel = r[0], r[1], r[2], r[3]
            if not form.startswith('muCLP'):
                continue
            hes = os.path.join(out_root, rel)
            stem, verdict = os.path.basename(hes)[:-len('.hes')].rsplit('_', 1)
            try:
                p = subprocess.run([binary, '-c', cfg, '-p', 'muclp', hes], capture_output=True, text=True, timeout=120)
            except subprocess.TimeoutExpired:
                rows.append((game, srcname, 'UCHC-printed', '-', '-', r[5], 'printer timed out'))
                failed += 1
                continue
            first = p.stdout.split('\n', 1)[0]
            if p.returncode != 0 or not first.startswith('; UCHC form'):
                why = (p.stderr.strip().splitlines() or ['status %d' % p.returncode])[-1]
                if 'form of this muCLP' in why or 'refus' in why:
                    rows.append((game, srcname, 'UCHC-printed', '-', '-', r[5], 'refused: %s' % why))
                else:
                    rows.append((game, srcname, 'UCHC-printed', '-', '-', r[5], 'failed: %s' % why))
                    failed += 1
                continue
            sat_iff_valid = 'iff the query is valid' in first
            label = 'sat' if (verdict == 'valid') == sat_iff_valid else 'unsat'
            f = os.path.join(out_root, 'UCHC', PRINTED_SUBDIR, '%s_%s.smt2' % (stem, label))
            write(f, '; Game %s (%s), printed by main.exe from %s (muclp_format UCHC)\n; expected: %s\n%s'
                  % (game, srcname, rel, label, p.stdout))
            rows.append((game, srcname, 'UCHC-printed', os.path.relpath(f, out_root), label, r[5], '-'))
    return failed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--src', default='benchmarks/ECHC/consynth-src')
    ap.add_argument('--out', default='benchmarks')
    ap.add_argument('--manifest', default='script/fetch/consynth.manifest')
    ap.add_argument('--fetch', action='store_true',
                    help='download the nine sources from the pinned gensys commit when absent or not as pinned')
    ap.add_argument('--printer', metavar='BIN',
                    help='also print each muCLP game as UCHC with BIN (main.exe) under the Printer\'s muclp_format '
                         'UCHC, into OUT/UCHC/%s (the muCLP file as the single source of that form)' % PRINTED_SUBDIR)
    ap.add_argument('dest', nargs='?',
                    help='(for script/fetch_benchmarks.sh) must be OUT/ECHC/popl2014_games_gen; the other classes '
                         'are written beside it')
    a = ap.parse_args()
    if a.dest is not None and os.path.normpath(a.dest) != os.path.normpath(os.path.join(a.out, 'ECHC', SUBDIR)):
        print('destination %s is not %s' % (a.dest, os.path.join(a.out, 'ECHC', SUBDIR)), file=sys.stderr)
        return 2
    man = manifest(a.manifest)
    if a.fetch and fetch_sources(a.src, man):
        return 1
    rows, bad = [], 0
    for game, stem_src, rule, sort, eve, stem, why in GAMES:
        rel = 'ehsf/popl14/old/%s.qarmc' % stem_src
        p = os.path.join(a.src, rel)
        if not os.path.isfile(p):
            print('%s absent (run with --fetch)' % p, file=sys.stderr)
            bad += 1
            continue
        with open(p, 'rb') as fh:
            data = fh.read()
        if blob_sha1(data) != man.get(rel):
            print('%s does not match the manifest' % p, file=sys.stderr)
            bad += 1
            continue
        S = Source(data.decode(), sort)
        srcname = 'ehsf/popl14/old/%s.qarmc' % stem_src

        def out(cls, name, ext, text, expected, form):
            f = os.path.join(a.out, cls, SUBDIR, '%s_%s.%s' % (name, expected, ext))
            write(f, text)
            rows.append((game, srcname, form, os.path.relpath(f, a.out), expected, rule, '; '.join(dict.fromkeys(S.notes))))

        try:
            cls = S.clauses(rule)
        except Gen as e:
            rows.append((game, srcname, '-', '-', '-', rule, 'refused: %s' % e))
            continue
        notes = ['Every variable is %s.' % sort]
        if S.dropped:
            notes.append('Dropped body atoms (the tool\'s naming of a Skolem relation): %s.' % ', '.join(S.dropped))
        notes += ['Template handling: %s.' % n for n in S.notes]
        wf = set(S.wf)
        if not wf:
            # ECHC, its dual, its nu-HES: Eve (the existential player) wins iff sat / valid
            out('ECHC', stem, 'smt2', to_smt2(cls, sort, header(
                game, srcname, rule, 'ECHC, the source clause set after the template rule; sat iff %s wins' % eve,
                why, 'sat', notes)), 'sat', 'ECHC')
            out('UCHC', stem, 'smt2', uchc_smt(dual(cls), sort, header(
                game, srcname, rule, 'UCHC, the complement dual (Lemma 4b.13.0) of the ECHC of the same stem; '
                'sat iff %s wins' % eve, why, 'sat', notes)), 'sat', 'UCHC')
            out('muCLP', stem, 'hes', to_hes(cls, sort, header(
                game, srcname, rule, 'muCLP, the nu-only HES (Theorem 4b.13) of the ECHC of the same stem; '
                'valid iff %s wins' % eve, why, 'valid', notes)), 'valid', 'muCLP-nu')
            continue
        out('pfwnCSP', stem, 'smt2', to_smt2(cls, sort, header(
            game, srcname, rule, 'pfwnCSP, the authors\' rule after the template rule; sat iff the rule holds '
            '(%s wins)' % eve, why, 'sat', notes), wf=wf), 'sat', 'pfwnCSP')
        if game == 'G3':
            s2 = strip_wf(cls, wf)
            ar = arities(s2)
            out('muCLP', stem, 'hes', mu_query_hes(s2, sort, header(
                game, srcname, rule, 'muCLP, the reachability rule with its rank removed and the operator\'s '
                'least fixpoint taken; valid iff %s wins' % eve, why, 'valid', notes), sorted(ar)), 'valid', 'muCLP-mu')
            comp = complement_echc(s2)
            out('ECHC', stem.replace('stepmother_reach', 'cinderella_safety'), 'smt2', to_smt2(comp, sort, header(
                game, srcname, rule, 'ECHC, the opponent\'s safety game (the complement of the muCLP\'s least '
                'fixpoint as a nu-system); sat iff Cinderella wins', why, 'unsat', notes)), 'unsat', 'ECHC')
            out('UCHC', stem, 'smt2', uchc_smt(dual(comp), sort, header(
                game, srcname, rule, 'UCHC, the complement dual (Lemma 4b.13.0) of the ECHC; sat iff '
                'Cinderella wins', why, 'unsat', notes)), 'unsat', 'UCHC')
        elif game in ('G4', 'G5'):
            query, eqs = gen_buchi(S, sort)
            lines = ['/* ' + '\n'.join(header(game, srcname, rule,
                     'muCLP, the co-Buchi product game of the authors\' rule: mu Y. nu X. Pre((not F /\\ X) \\/ Y) '
                     'with F = accBA(pc) \\/ accBA(pc\'), Adam = stepmother and the automaton steps, Eve = '
                     'Cinderella; valid iff Cinderella wins', why, 'valid', notes)) + ' */',
                     hes_f(op1(query), sort), 's.t.']
            for n, params, fix, body in eqs:
                lines.append('%s %s: bool =%s %s;' % (hname(n), params, fix, hes_f(op1(body), sort)))
            out('muCLP', stem, 'hes', '\n'.join(lines) + '\n', 'valid', 'muCLP-cobuchi')
    if a.printer:
        bad += print_uchc(a.printer, a.out, rows)
    os.makedirs(os.path.join(a.out, 'ECHC', SUBDIR), exist_ok=True)
    with open(os.path.join(a.out, 'ECHC', SUBDIR, 'STATUS.tsv'), 'w') as fh:
        fh.write('game\tsource\tform\tfile\texpected\trule\tnote\n')
        for r in rows:
            fh.write('\t'.join(r) + '\n')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
