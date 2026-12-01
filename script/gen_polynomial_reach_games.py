#!/usr/bin/env python3
"""Write the polynomial reachability games of Chatterjee, Kafshdar Goharshady, Karrabi, Seeliger and Zikelic,
"Automated Approach for Solving Infinite-state Polynomial Reachability Games", IJCAI 2026, pp. 45-53,
https://doi.org/10.24963/ijcai.2026/6 (extended version arXiv:2605.10169v1, whose Appendix F defines the robot game),
as muCLP and as universally quantified CHC.  The paper gives its games in prose and formulas only (no files); every
file here is OUR encoding of that text, and the choices the text leaves open are stated below and in each file.

  script/gen_polynomial_reach_games.py OUT_HES OUT_UCHC
  script/gen_polynomial_reach_games.py --hes OUT_HES      (only the muCLP files)
  script/gen_polynomial_reach_games.py --uchc OUT_UCHC    (only the UCHC files)
  (generated, not tracked: script/fetch_benchmarks.sh polynomial-reach-games-muclp and polynomial-reach-games-uchc
  write benchmarks/muCLP/polynomial_reach_games and benchmarks/UCHC/polynomial_reach_games, one directory each, and
  check every file against its manifest)

The games (the paper's Table 1 and Section 5, 11 instances, plus one reading of the robot game):
  * Cinderella-Stepmother (Example 1, after Bodlaender, Hurkens, Kusters, Staals, Woeginger and Zantema): five
    real-valued buckets on a circle, all empty; Stepmother (REACH) moves first and pours, then Cinderella (SAFE)
    empties two neighbouring buckets; REACH wins once a bucket holds more than the capacity U after a pour (the
    target O = {(C, b) | some b_i > U}, checked where Cinderella is to move).
      - classical pour (Fig. 1): b_i' >= b_i and sum_i (b_i' - b_i) = 1;
      - non-linear pour (Section 5): b_i' >= b_i and sum_i (b_i' - b_i)^2 <= 1.  The text says "distribute 1 liter of
        water across five buckets in any way that ensures ||b - b'||_2 <= 1, rather than ||b - b'||_1 <= 1"; read
        with the sum kept at 1 the 2-norm bound would always hold and nothing would be non-linear, so the sum
        constraint is read as replaced by the 2-norm bound.  Every classical pour is such a pour, so whatever
        Stepmother can force classically she can force here.
    at U = 1.5, 1.7, 1.9, 2 - 10^-10 and 2 - eps for every eps > 0 (eps a parameter fixed during play, the query
    universally quantified over it, as the paper's "eps' = eps on each transition" with eps > 0 in X).  The paper's
    domain X = [0, U + 1]^5 is not written: a pour adds at most 1 to a bucket that holds at most U, so no move from
    a non-target state leaves it, and the target ends the play.
    Expected: Stepmother wins at every capacity below 2 in both variants (the paper, Section 5: "In both variants of
    the game, the stepmother has a winning strategy for any bucket capacity U < 2", after Bodlaender et al. for the
    classical game; for the non-linear one it follows from the inclusion of moves above).
  * The faulty mixing robot (Appendix F of the extended version): (a, b) >= 0 from (0, 0); the robot (REACH) adds
    delta_a, delta_b >= 0 with delta_a + delta_b <= 1, the fault (SAFE) adds eps_a, eps_b in [0, 0.2]; the target,
    checked after the robot's move, is a > 9b and a + b > 10.
      - alternating, as Appendix F defines it (Robot -> Fault -> Robot): SAFE wins, by hand: the fault adds 0.2 to b
        at each of its turns, so after the robot's k-th move a <= k and b = 0.2 (k - 1), and a > 9b needs k < 2.25,
        when a + b <= 2.2.  This contradicts the paper's report that its method solves the game; the main text
        describes the fault as acting "in every other step", which the second reading takes literally:
      - the fault acting after every second robot move (Robot1 -> Robot2 -> Fault -> Robot1), target after either
        robot move: REACH wins, by hand: adding 1 to a at every move gives a >= m and b <= 0.1 (m - 1) after the m-th
        move, so a > 9b always and a + b > 10 from m = 11 on.
    Neither verdict is the paper's: it reports a time, and that its method "solves" the game, which for its method
    means a REACH strategy was found.

What is non-linear: only the five non-linear Cinderella games (a sum of squares of the pour in Stepmother's move).
The classical games, the symbolic capacity 2 - eps (b_i > 2 - eps is linear in b and eps) and both robot games are
linear real arithmetic.

Encodings, each exact for the game as read above:
  muCLP  OUT_HES/<name>_{valid,invalid}.hes   one least fixpoint per label; valid iff REACH (Stepmother, the robot)
                                              wins from the initial state (for every eps > 0)
  UCHC   OUT_UCHC/<name>_{unsat,sat}.smt2     the attractor as a definite system whose premises hold SAFE's moves
                                              under a universal; the goal (initial state) -> false is unsat iff
                                              REACH wins
Standard library only; deterministic output.
"""
import os
import sys

CITE = ('Chatterjee, Kafshdar Goharshady, Karrabi, Seeliger, Zikelic, "Automated Approach for Solving Infinite-state\n'
        'Polynomial Reachability Games", IJCAI 2026, pp. 45-53, https://doi.org/10.24963/ijcai.2026/6')
B = ['b1', 'b2', 'b3', 'b4', 'b5']
BP = [v + 'p' for v in B]
# Cinderella empties buckets i and i+1 (mod 5)
PAIRS = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]


def cind_caps():
    """(name fragment, capacity as muCLP text, as SMT-LIB text, parametric?)"""
    return [('cap1_5', '1.5', '1.5', False), ('cap1_7', '1.7', '1.7', False), ('cap1_9', '1.9', '1.9', False),
            ('cap2_minus_1e-10', '1.9999999999', '1.9999999999', False),
            ('cap2_minus_eps', '(2.0 - eps)', '(- 2.0 eps)', True)]


def cinderella(variant, frag, cap_h, cap_s, param):
    nonlin = variant == 'l2'
    pour_txt = ('b_i\' >= b_i and sum (b_i\' - b_i)^2 <= 1 (non-linear pour; read as replacing the sum = 1 of the '
                'classical pour)' if nonlin else 'b_i\' >= b_i and sum (b_i\' - b_i) = 1 (classical pour, Fig. 1)')
    cap_txt = 'U = 2 - eps for every eps > 0' if param else 'U = %s' % cap_h.strip('()')
    stem = 'cinderella_%s%s_stepmother_reach' % ('l2pour_' if nonlin else '', frag)
    desc = [
        'Cinderella-Stepmother, %s, from the paper\'s Section 5 / Table 1 (%s variant):' % (
            cap_txt, 'non-linear' if nonlin else 'classical'),
    ] + (CITE + '.').split('\n') + [
        'OUR encoding of the paper\'s prose (it ships no files).  Five real buckets b1..b5 on a circle, all empty;',
        'Stepmother (REACH) moves first: %s;' % pour_txt,
        'Cinderella (SAFE) then empties two neighbouring buckets.  REACH wins once a bucket exceeds U after a pour.',
        'SM(b): Stepmother to move; C(b): Cinderella to move; both least fixpoints (the attractor).',
        'Non-linear: %s.' % ('the sum of squares in the pour' if nonlin else 'nothing (linear real arithmetic)'),
        'Expected: Stepmother wins for every capacity below 2 (paper, Section 5; Bodlaender et al. for the classical',
        'game%s).' % ('; every classical pour is a pour here, so her classical strategy still wins' if nonlin else ''),
    ]
    ex = ['eps'] if param else []

    def over(vals):
        return ' \\/ '.join('%s > %s' % (v, cap_h) for v in vals)

    # muCLP
    dv = ['d%d' % (i + 1) for i in range(5)]
    sums = ['%s + %s' % (b, d) for b, d in zip(B, dv)]
    pour_h = ' /\\ '.join('%s >= 0.0' % d for d in dv) + ' /\\ ' + (
        ' + '.join('%s * %s' % (d, d) for d in dv) + ' <= 1.0' if nonlin else ' + '.join(dv) + ' = 1.0')
    args = lambda vals: ' '.join('(%s)' % v if ' ' in v else v for v in vals + ex)
    sig = ' '.join('(%s: real)' % v for v in B + ex)
    cmoves = []
    for i, j in PAIRS:
        vals = ['0.0' if k in (i, j) else B[k] for k in range(5)]
        cmoves.append('SM %s' % args(vals))
    query = ('forall (eps: real). eps > 0.0 => SM 0.0 0.0 0.0 0.0 0.0 eps' if param else 'SM 0.0 0.0 0.0 0.0 0.0')
    hes = ['/* ' + '\n   '.join(desc) + '\n   expected: valid */', query, 's.t.',
           'SM %s: bool =mu exists %s.\n  %s /\\\n  (%s \\/\n   C %s);' % (
               sig, ' '.join('(%s: real)' % d for d in dv), pour_h, over(sums), args(sums)),
           'C %s: bool =mu\n  %s;' % (sig, ' /\\\n  '.join(cmoves))]
    # UCHC
    srt = ' '.join('Real' for _ in B + ex)
    allv = B + ex
    q = lambda vs: ' '.join('(%s Real)' % v for v in vs)
    overs = '(or %s)' % ' '.join('(> %s %s)' % (v, cap_s) for v in BP)
    pour_s = '(and %s %s)' % (' '.join('(>= %s %s)' % (p, b) for p, b in zip(BP, B)), (
        '(<= (+ %s) 1.0)' % ' '.join('(* (- %s %s) (- %s %s))' % (p, b, p, b) for p, b in zip(BP, B)) if nonlin
        else '(= (+ %s) (+ %s 1.0))' % (' '.join(BP), ' '.join(B))))
    cinds = []
    for i, j in PAIRS:
        cinds.append('(and %s)' % ' '.join('(= %s %s)' % (BP[k], '0.0' if k in (i, j) else B[k]) for k in range(5)))
    side = ' (> eps 0.0)' if param else ''
    exs = ' eps' if param else ''
    smt = [';' + ' ' + '\n; '.join(desc),
           '; As a universally quantified CHC: SM(b) <- pour(b, b\') and (overflow(b\') or C(b\')); C(b) <- (forall b\'.',
           '; cinderella(b, b\') -> SM(b\')); the least solution is the attractor, and the goal SM(0) -> false is',
           '; unsat iff Stepmother wins%s.' % (' for every eps > 0' if param else ''),
           '; expected: unsat',
           '(set-logic HORN)',
           '(declare-fun SM (%s) Bool)' % srt, '(declare-fun C (%s) Bool)' % srt,
           '(assert (forall (%s %s) (=> (and %s %s) (SM %s%s))))' % (q(allv), q(BP), pour_s, overs, ' '.join(B), exs),
           '(assert (forall (%s %s) (=> (and %s (C %s%s)) (SM %s%s))))' % (q(allv), q(BP), pour_s, ' '.join(BP), exs,
                                                                         ' '.join(B), exs),
           '(assert (forall (%s) (=> (forall (%s) (=> (or %s) (SM %s%s))) (C %s%s))))' % (
               q(allv), q(BP), ' '.join(cinds), ' '.join(BP), exs, ' '.join(B), exs),
           ('(assert (forall ((eps Real)) (=> (and%s (SM 0.0 0.0 0.0 0.0 0.0 eps)) false)))' % side) if param else
           '(assert (=> (SM 0.0 0.0 0.0 0.0 0.0) false))',
           '(check-sat)']
    return stem, 'valid', '\n'.join(hes) + '\n', 'unsat', '\n'.join(smt) + '\n'


def robot(reading):
    alt = reading == 'alternating'
    stem = 'leaky_mixing_robot_%s_reach' % ('alternating' if alt else 'leak_every_other_round')
    tgt_h = lambda a, b: '(%s > 9.0 * (%s) /\\ %s + %s > 10.0)' % (a, b, a, b)
    desc = [
        'The faulty mixing robot of the paper\'s Section 5, defined in Appendix F of its extended version',
        '(arXiv:2605.10169v1):',
    ] + (CITE + '.').split('\n') + [
        'OUR encoding (the paper ships no files).  (a, b) >= 0 from (0, 0); the robot (REACH) adds da, db >= 0 with',
        'da + db <= 1; the fault (SAFE) adds ea, eb in [0, 0.2]; REACH wins once a > 9b and a + b > 10 after its move.',
    ]
    if alt:
        desc += ['Turns as Appendix F defines them: Robot -> Fault -> Robot (R(a,b): robot to move, F(a,b): fault).',
                 'Non-linear: nothing (linear real arithmetic).',
                 'Expected: SAFE wins, by hand: the fault adds 0.2 to b at each of its turns, so after the robot\'s k-th',
                 'move a <= k and b = 0.2(k - 1); a > 9b needs k < 2.25, and then a + b <= 2.2.  This contradicts the',
                 'paper\'s report that its method solves the game (a REACH strategy found); see the other reading.']
        verdict = 'invalid'
    else:
        desc += ['Turns as the main text reads ("an adversary that can increase each of a and b by 0.2 in every other',
                 'step"): Robot1 -> Robot2 -> Fault -> Robot1, the target checked after either robot move.',
                 'Non-linear: nothing (linear real arithmetic).',
                 'Expected: REACH wins, by hand: adding 1 to a at every move gives a >= m and b <= 0.1(m - 1) after the',
                 'm-th robot move, so a > 9b always holds and a + b > 10 from m = 11 on.']
        verdict = 'valid'
    rob = lambda nxt: ('exists (da: real) (db: real). da >= 0.0 /\\ db >= 0.0 /\\ da + db <= 1.0 /\\\n  (%s \\/ %s (a + da) (b + db))'
                       % (tgt_h('a + da', 'b + db'), nxt))
    flt = lambda nxt: ('forall (ea: real) (eb: real). 0.0 <= ea /\\ ea <= 0.2 /\\ 0.0 <= eb /\\ eb <= 0.2 =>\n  %s (a + ea) (b + eb)'
                       % nxt)
    if alt:
        eqs = ['R (a: real) (b: real): bool =mu %s;' % rob('F'), 'F (a: real) (b: real): bool =mu %s;' % flt('R')]
        query = 'R 0.0 0.0'
    else:
        eqs = ['R1 (a: real) (b: real): bool =mu %s;' % rob('R2'), 'R2 (a: real) (b: real): bool =mu %s;' % rob('F'),
               'F (a: real) (b: real): bool =mu %s;' % flt('R1')]
        query = 'R1 0.0 0.0'
    hes = ['/* ' + '\n   '.join(desc) + '\n   expected: %s */' % verdict, query, 's.t.'] + eqs
    # UCHC
    rmove = '(and (>= ap a) (>= bp b) (<= (+ (- ap a) (- bp b)) 1.0))'
    fmove = '(and (<= a ap) (<= ap (+ a 0.2)) (<= b bp) (<= bp (+ b 0.2)))'
    tgt_s = '(and (> ap (* 9.0 bp)) (> (+ ap bp) 10.0))'
    V = '(a Real) (b Real) (ap Real) (bp Real)'
    cl = []

    def robot_clauses(p, nxt):
        cl.append('(assert (forall (%s) (=> (and %s %s) (%s a b))))' % (V, rmove, tgt_s, p))
        cl.append('(assert (forall (%s) (=> (and %s (%s ap bp)) (%s a b))))' % (V, rmove, nxt, p))
    if alt:
        preds = ['R', 'F']; robot_clauses('R', 'F'); first = 'R'
        cl.append('(assert (forall ((a Real) (b Real)) (=> (forall ((ap Real) (bp Real)) (=> %s (R ap bp))) (F a b))))' % fmove)
    else:
        preds = ['R1', 'R2', 'F']; robot_clauses('R1', 'R2'); robot_clauses('R2', 'F'); first = 'R1'
        cl.append('(assert (forall ((a Real) (b Real)) (=> (forall ((ap Real) (bp Real)) (=> %s (R1 ap bp))) (F a b))))' % fmove)
    smt = [';' + ' ' + '\n; '.join(desc),
           '; As a universally quantified CHC: the robot\'s move existential (its successor as fresh variables), the',
           '; fault\'s universal in the premise; the least solution is the attractor, and the goal is unsat iff REACH wins.',
           '; expected: %s' % ('sat' if alt else 'unsat'), '(set-logic HORN)'] + \
          ['(declare-fun %s (Real Real) Bool)' % p for p in preds] + cl + \
          ['(assert (=> (%s 0.0 0.0) false))' % first, '(check-sat)']
    return stem, verdict, '\n'.join(hes) + '\n', ('sat' if alt else 'unsat'), '\n'.join(smt) + '\n'


def main():
    # Either both directories, or one form only (a fetch entry owns exactly one directory, so that its manifest and
    # the generation cache, both keyed on that directory, see everything the generation wrote).
    a = sys.argv[1:]
    if len(a) == 2 and a[0] == '--hes':
        oh, ou = a[1], None
    elif len(a) == 2 and a[0] == '--uchc':
        oh, ou = None, a[1]
    elif len(a) == 2 and not a[0].startswith('-') and not a[1].startswith('-'):
        oh, ou = a
    else:
        print(__doc__.split('\n\n')[1], file=sys.stderr)
        sys.exit(2)
    for d in (oh, ou):
        if d is not None:
            os.makedirs(d, exist_ok=True)
    games = [cinderella(v, *c) for v in ('l1', 'l2') for c in cind_caps()] + [robot('alternating'), robot('every_other')]
    for stem, hv, hes, uv, smt in games:
        if oh is not None:
            with open(os.path.join(oh, '%s_%s.hes' % (stem, hv)), 'w') as f:
                f.write(hes)
        if ou is not None:
            with open(os.path.join(ou, '%s_%s.smt2' % (stem, uv)), 'w') as f:
                f.write(smt)
    print('DONE %d games' % len(games))


if __name__ == '__main__':
    main()
