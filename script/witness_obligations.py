# Which files quantify a TERM variable existentially in a way that forces a
# WITNESS PREDICATE -- the obligation that puts a clause outside DQCHC, because
# the skolemised witness is a functional predicate.  Prints one path per file.
#
#   python3 script/witness_obligations.py benchmarks/DQpCSP [...]
#   python3 script/witness_obligations.py --why <file>
#   python3 script/witness_obligations.py --selftest
#
# TWO ARMS, BECAUSE THE OBLIGATION HAS TWO POLARITIES.  `--universals` collects
# the mirror shape -- a term variable quantified UNIVERSALLY at NEGATIVE
# polarity with an unknown in its scope, `(forall z. phi(z)) => H` -- and
# `--both` reports a file that has either.  The two are one mechanism: that
# premise is `(exists z. not phi(z)) or H`, so negation normal form turns it
# into the default arm's shape, and skolemisation discharges both into a
# functional predicate.  The default arm must NOT fire on it (a quantified
# premise is ordinary in the head-existential question the arm answers), which
# is why they are separate flags and not one widened test.  Use `--both` to ask
# whether a file is inside the natural (D)QpCSP class, and the default arm to
# ask whether it belongs in the E-CHC/head-existential corpus.
#
# THE CRITERION IS TWO CONJUNCTS AND BOTH ARE NEEDED.
#
# (1) POSITIVE POLARITY, NOT HEAD POSITION.  The class is *defined* by an
#     existential in the head, and on hand-written files head position and
#     positive polarity coincide.  A generated corpus separates them: a negated
#     postcondition in the ANTECEDENT, `(not (exists x. psi)) => H`, is exactly
#     `(exists x. psi) or H` and is a genuine obligation.  Conversely an
#     existential in a genuinely negative position is universal in effect, and a
#     NEGATIVE UNIVERSAL -- a quantified premise `(forall z. phi) => H`, which
#     strict polarity also counts -- is ordinary here and must not fire.
#
# (2) AN UNKNOWN MUST BE IN SCOPE.  This class admits QUANTIFIED CONSTRAINTS:
#     a first-order quantifier inside a clause whose scope holds only universal
#     symbols and theory atoms is part of the constraint language and needs no
#     witness predicate -- the solver hands the quantified formula to the SMT
#     solver as it stands.  Only an existential with an UNKNOWN under it forces
#     a Skolem function, and only that takes the clause out of the class.  The
#     distinction is invisible in the syntax: in this corpus the same shape,
#     `(not (exists i. P(.., i, ..)))` in an antecedent, is a term existential
#     when P is an unknown and an ordinary quantified constraint when P is a
#     `declare-forall-fun`.  Nine files were moved to the wrong corpus for
#     exactly one day because (2) was missing.
#
#     A `define-fun` macro is followed: its body may mention an unknown, and
#     the taint is propagated to a fixpoint, because the Rust front end names
#     every contract through a macro and the unknown is two levels down.
#
# SEVEN WAYS THIS HAS BEEN WRONG, all of which printed a confident number:
#   1. grep for `exists` matches the keyword declare-dep-EXISTS-fun, and
#      reports a file with three quantifiers as having six.
#   2. An earlier version ignored its argument and scanned one hardcoded
#      directory, so aiming it elsewhere answered about the first -- it printed
#      0 for a corpus whose very first file is an instance.  A selector that
#      cannot be aimed reports the empty set, and the empty set always looks
#      like a clean result.  It now refuses an unaimable path.
#   3. Peeling the binders in a fixed order missed a clause with no implication
#      in it at all.
#   4. Collecting only the PARENTHESISED arguments of a form dropped a bare
#      atom, so `(=> BODY false)` handed back BODY as its own conclusion and
#      inverted the polarity of everything under it.
#   5. Testing polarity alone, without (2) -- the one above.
#   6. Deciding from the HEAD SYMBOL that a form is a quantifier.  `exists` and `forall`
#      are reserved in SMT-LIB and a conforming file cannot declare them -- and six files
#      here do (`(declare-fun exists ((List X) Bool) Bool)`), which z3 reads.  Applied as
#      `(exists l v)` that parses as a quantifier whose binder list is the atom `l`, so
#      SIX FILES WITH NO QUANTIFIER IN THEM were reported as carrying a term existential.
#      It stood for a day, was written into a provenance entry as *"the classification is
#      not in doubt"*, and six plain CHC problems were moved to benchmarks/ECHC/ on the
#      strength of it and moved back.  A quantifier is now recognised by its BINDER
#      LIST -- `((x Int) ...)`, pairs -- and not by its head symbol.
#   7. Counting an existential whose witness THE THEORY ALREADY FIXES.  A front end
#      writes `exists i. v = Some(i) and p(i)` -- a guard on an enum's payload --
#      and `i` is the field of `v`, so the formula is `is-Some(v) and p(Some.0 v)`
#      and no witness predicate is needed.  The reader removes such binders before
#      it skolemises (the one-point rule through constructors), so the solver
#      sees an ordinary unknown, and a file whose only obligations are of this
#      shape is not in the class.  `option_map.smt2` stood in benchmarks/DQpfwCSP/
#      for four weeks on it.  `pinned` below is the same rule; see its comment.
import sys, re, glob, os

ATOM, LIST = 0, 1

def parse(t):
    """t as a list of S-expressions: a string for an atom, a list for a form.
    Bare atoms are tokens like any other -- see trap 4 in the header."""
    toks = re.findall(r'\(|\)|\|[^|]*\||"[^"]*"|[^\s()]+', t)
    stack, out = [], []
    for tk in toks:
        if tk == '(':
            stack.append([])
        elif tk == ')':
            if not stack: continue
            done = stack.pop()
            (stack[-1] if stack else out).append(done)
        else:
            (stack[-1] if stack else out).append(tk)
    return out

def strip_comments(t):
    return "\n".join(l.split(';')[0] for l in t.split("\n"))

def op_of(s):
    return s[0] if isinstance(s, list) and s and isinstance(s[0], str) else None

def tainted_symbols(forms):
    """The unknowns, plus every `define-fun` macro that reaches one.  An
    existential over these forces a witness predicate; one over universal
    symbols and theory atoms alone is a quantified constraint the class
    admits.

    Every `declare-fun` counts as an unknown, which is what the Horn logics
    this tree reads make of one.  In a plain SMT-LIB file with no Horn logic a
    declare-fun is an uninterpreted function, and its universally quantified
    defining equations then look like premises over unknowns: a first-order
    theorem file is classified U-CHC.  Apply the placement to constraint
    problems only."""
    unknown, macro = set(), {}
    for f in forms:
        o = op_of(f)
        if o in ('declare-fun', 'declare-dep-exists-fun') and len(f) > 1: unknown.add(f[1])
        elif o == 'define-fun' and len(f) > 1: macro[f[1]] = f
    bad, changed = set(), True
    while changed:                       # a macro body may reach an unknown via another macro
        changed = False
        for name, d in macro.items():
            if name in bad: continue
            flat = str(d)
            if any("'" + u + "'" in flat for u in unknown | bad):
                bad.add(name); changed = True
    return unknown | bad

def constructors(forms):
    """Constructor name -> arity, for the INDUCTIVE datatypes the file declares
    (`declare-datatypes`, `declare-datatype`, with or without `par`).  A
    codatatype is left out: its equality is bisimilarity, so a constructor
    equation does not decompose field-wise and pins nothing."""
    cons = {}
    def decl(body):
        if op_of(body) == 'par' and len(body) > 2: body = body[2]
        for c in body if isinstance(body, list) else []:
            if isinstance(c, str): cons[c] = 0
            elif isinstance(c, list) and c and isinstance(c[0], str):
                cons[c[0]] = len(c) - 1
    for f in forms:
        o = op_of(f)
        if o == 'declare-datatypes' and len(f) > 2 and isinstance(f[2], list):
            for body in f[2]: decl(body)
        elif o == 'declare-datatype' and len(f) > 2:
            decl(f[2])
    return cons

def mentions(t, x):
    return t == x if isinstance(t, str) else any(mentions(a, x) for a in t)

def head_cons(t, cons):
    """The constructor t is an application of, or None.  `((as C S) a ..)`
    counts as an application of C."""
    if not isinstance(t, list) or not t: return None
    h = t[0]
    if op_of(h) == 'as' and len(h) > 1: h = h[1]
    return h if isinstance(h, str) and h in cons and cons[h] == len(t) - 1 else None

def solve_point(x, lhs, rhs, cons):
    """The reader's `solve_constructor_point`: when rhs reaches x along ONE path
    of constructor applications (x itself, or C(.., t, ..) with x in t alone)
    and lhs does not mention x, `lhs = rhs` is `x = s and guards` with s read
    off lhs by selectors.  Returns the guards -- one equation per other field,
    `(= (sel lhs) t_j)` -- or None.  Testers are left out: they mention no
    bound variable, and only bound variables matter here."""
    if rhs == x: return []
    c = head_cons(rhs, cons)
    if c is None: return None
    at = [i for i, a in enumerate(rhs[1:]) if mentions(a, x)]
    if len(at) != 1: return None
    i = at[0]
    sel = lambda j: ['#sel', c, str(j), lhs]
    inner = solve_point(x, sel(i), rhs[1 + i], cons)
    if inner is None: return None
    return [['=', sel(j), a] for j, a in enumerate(rhs[1:]) if j != i] + inner

def subst(t, x, s):
    if isinstance(t, str): return s if t == x else t
    return [subst(a, x, s) for a in t]

def conjuncts(t, pol):
    """The conjuncts of t read at polarity pol, as positive formulas: the
    conjuncts of the existential in effect a quantifier node turns into once
    the formula is in negation normal form."""
    o = op_of(t)
    if pol:
        if o == 'and': return [c for a in t[1:] for c in conjuncts(a, True)]
        if o == 'not' and len(t) == 2: return conjuncts(t[1], False)
        return [t]
    if o == 'or': return [c for a in t[1:] for c in conjuncts(a, False)]
    if o == '=>' and len(t) > 1:
        return [c for a in t[1:-1] for c in conjuncts(a, True)] + conjuncts(t[-1], False)
    if o == 'not' and len(t) == 2: return conjuncts(t[1], True)
    return [['not', t]]

def pinned(binder, body, pol_body, cons):
    """The names of `binder` the reader removes by the one-point rule through
    constructors before it skolemises (`elim_constructor_points` in the pCSP
    problem module): repeatedly, a conjunct `u = t` (either way round) with u
    free of x and t reaching x along one constructor path fixes x, and the
    equations of the other fields join the conjuncts, where they may fix
    another variable of the block.  An equation inside a define-fun body is not
    seen, so this can only report FEWER pinned variables than the reader finds,
    never more: a miss leaves an obligation counted, it never drops one."""
    xs = [b[0] for b in binder if isinstance(b[0], str)]
    cs = conjuncts(body, pol_body)
    removed, changed = [], True
    while changed:
        changed = False
        for k, c in enumerate(cs):
            if op_of(c) != '=' or len(c) != 3: continue
            for x in xs:
                g = None
                for u, t in ((c[1], c[2]), (c[2], c[1])):
                    if not mentions(u, x):
                        g = solve_point(x, u, t, cons)
                        if g is not None: s = ['#pt', u]; break
                if g is None: continue
                rest = cs[:k] + cs[k + 1:]
                cs = g + [subst(r, x, s) for r in rest]
                xs = [y for y in xs if y != x]; removed.append(x); changed = True
                break
            if changed: break
    return removed, xs

def is_binder(x):
    """Is x an SMT-LIB sorted-variable list -- `((x Int) (y (Array Int Int)))`?

    THIS IS WHAT SEPARATES A QUANTIFIER FROM AN APPLICATION OF A PREDICATE THE INPUT
    HAPPENED TO NAME `exists`.  `exists` and `forall` are reserved words in SMT-LIB and
    a conforming file cannot declare them, but this repository ships six that do
    (`(declare-fun exists ((List X) Bool) Bool)`, applied as `(exists l v)`), and z3
    reads them.  Without this test the head symbol alone decides, `l` is taken for the
    binder list, and a file with NO QUANTIFIER IN IT is reported as carrying a term
    existential -- which is trap 6 in the header and is how six plain CHC problems were
    moved to benchmarks/ECHC/ and moved back."""
    return (isinstance(x, list)
            and all(isinstance(b, list) and len(b) == 2 for b in x))

def wanted(op, pol, mode):
    """Does a quantifier node at this polarity carry a witness obligation?
    A POSITIVE `exists` is the head-existential shape; a NEGATIVE `forall` is
    the quantified-premise shape, which is the same obligation after negation
    normal form.  Each arm must be asked for by name: the default arm answers
    *does this belong in the head-existential corpus*, where a quantified
    premise is ordinary and firing on it was a recorded mistake."""
    if op == 'exists' and pol:     return mode in ('exists', 'both')
    if op == 'forall' and not pol: return mode in ('universals', 'both')
    return False

def obligations(s, taint, pol=True, acc=None, mode='exists', cons=None):
    """The quantifier nodes of s that hold a tainted symbol at a polarity
    `wanted` admits -- the term variables a solution must supply a witness for.
    An existential over a purely universal scope is never collected: that is a
    quantified constraint the class admits.  See the header."""
    if acc is None: acc = []
    if not isinstance(s, list): return acc
    op = op_of(s); args = s[1:]
    if op == 'not':
        for a in args: obligations(a, taint, not pol, acc, mode, cons)
    elif op == '=>':
        for a in args[:-1]: obligations(a, taint, not pol, acc, mode, cons)
        if args: obligations(args[-1], taint, pol, acc, mode, cons)
    elif op in ('exists', 'forall') and args and is_binder(args[0]):
        if wanted(op, pol, mode) and any("'" + u + "'" in str(s) for u in taint):
            # an `exists` met positively and a `forall` met negatively are both
            # existentials in effect; their NNF body is the body at that polarity
            _, left = pinned(args[0], args[-1], op == 'exists', cons or {})
            if left: acc.append((op, [b for b in args[0] if b[0] in left], pol))
        for a in args[1:]: obligations(a, taint, pol, acc, mode, cons)
    elif op in ('=', 'ite', 'xor', 'distinct'):
        for a in args:                       # no fixed polarity: take both ways
            obligations(a, taint, pol, acc, mode, cons); obligations(a, taint, not pol, acc, mode, cons)
    else:
        for a in args: obligations(a, taint, pol, acc, mode, cons)
    return acc

def hits(path, mode='exists'):
    forms = parse(strip_comments(open(path, errors='ignore').read()))
    taint = tainted_symbols(forms)
    cons = constructors(forms)
    out = []
    for s in forms:
        if op_of(s) == 'assert': out += obligations(s, taint, mode=mode, cons=cons)
    return out

# PLACEMENT.  A file lives in the corpus of the SMALLEST class containing it.
# Three syntactic features decide it besides the two
# arms above: D, a quantifier over a sort, a function or a dependency set
# (declare-forall-sort, declare-forall-fun, declare-dep-exists-fun); K, a
# predicate kind (declare-wfp and its siblings).  The classes and the corpus
# each one names:
#     CHC                 nothing                      benchmarks/CHC
#     (D)QpCSP = (D)QCHC  D                            benchmarks/DQpCSP
#     E-CHC               E only                       benchmarks/ECHC
#     U-CHC               U only                       benchmarks/UCHC
#     pfwnCSP             K, or E and U, without D     benchmarks/pfwnCSP
#     DQpfwCSP            D with any of E, U, K        benchmarks/DQpfwCSP
# E-CHC and U-CHC sit inside pfwnCSP because skolemising the witness yields a
# functional predicate; QCHC has no corpus of its own since it nests inside
# DQCHC.  Quantified constraints (no unknown in scope) and Horn-ness are not
# looked at: a quantified constraint is part of every class's constraint
# language, and head disjunction is another axis.
KIND_DECLS = {'declare-wfp', 'declare-nwfp', 'declare-dwfp', 'declare-fnp',
              'declare-nep', 'declare-totp', 'declare-uniqp', 'declare-admp',
              'declare-admcp', 'declare-integp', 'declare-parityp'}
DQ_DECLS = {'declare-forall-sort', 'declare-forall-fun', 'declare-dep-exists-fun'}

def features(path):
    """(D, K, E, U) of one file, the source read and parsed once."""
    forms = parse(strip_comments(open(path, errors='ignore').read()))
    taint = tainted_symbols(forms)
    cons = constructors(forms)
    ops = {op_of(f) for f in forms}
    e = u = False
    for s in forms:
        if op_of(s) == 'assert':
            e = e or bool(obligations(s, taint, mode='exists', cons=cons))
            u = u or bool(obligations(s, taint, mode='universals', cons=cons))
    return bool(ops & DQ_DECLS), bool(ops & KIND_DECLS), e, u

def corpus_of(d, k, e, u):
    if d: return 'DQpfwCSP' if (k or e or u) else 'DQpCSP'
    if k or (e and u): return 'pfwnCSP'
    if e: return 'ECHC'
    if u: return 'UCHC'
    return 'CHC'

SELFTEST = [
    # (source, mode, expected number of witness obligations)
    ("(declare-fun q (Int Int) Bool)"
     "(assert (forall ((x Int)) (=> (p x) (exists ((y Int)) (q x y)))))", 'exists',            1),
    ("(declare-fun q (Int Int) Bool)"
     "(assert (forall ((x Int)) (exists ((y Int)) (q x y))))", 'exists',                       1),  # no =>
    ("(declare-fun q (Int) Bool)"
     "(assert (forall ((x Int)) (=> (and (p x) (not (exists ((y Int)) (q y)))) false)))", 'exists', 1),
    ("(declare-fun p (Int) Bool)(declare-fun q (Int) Bool)"
     "(assert (forall ((x Int)) (=> (forall ((z Int)) (p z)) (q x))))", 'exists',              0),  # premise
    ("(declare-fun q (Int) Bool)(declare-fun p (Int) Bool)"
     "(assert (forall ((x Int)) (=> (exists ((y Int)) (q y)) (p x))))", 'exists',              0),  # negative
    ("(declare-dep-exists-fun f ((x Int)) Bool ())", 'exists',                                 0),  # keyword
    # a quantified CONSTRAINT: the scope holds a universal symbol, not an unknown
    ("(declare-forall-fun u (Int) Bool)(declare-fun p (Int) Bool)"
     "(assert (forall ((x Int)) (=> (and (p x) (not (exists ((y Int)) (u y)))) false)))", 'exists', 0),
    # the same shape through a define-fun macro that reaches an UNKNOWN
    ("(declare-fun w (Int) Bool)(define-fun m ((y Int)) Bool (w y))(declare-fun p (Int) Bool)"
     "(assert (forall ((x Int)) (=> (and (p x) (not (exists ((y Int)) (m y)))) false)))", 'exists', 1),
    # and through a macro that reaches only a universal
    ("(declare-forall-fun u (Int) Bool)(define-fun m ((y Int)) Bool (u y))(declare-fun p (Int) Bool)"
     "(assert (forall ((x Int)) (=> (and (p x) (not (exists ((y Int)) (m y)))) false)))", 'exists', 0),

    # --- trap 6: a DECLARED symbol named `exists`/`forall`, applied.  Not a quantifier:
    # its "binder list" is a bare atom, not a list of (name sort) pairs.  Six shipped
    # files do this and were misclassified for a day because of it. ---
    ("(declare-fun exists ((List Int) Bool) Bool)(declare-fun p (Int) Bool)"
     "(assert (forall ((x Int)) (=> (p x) (exists l true))))",           'exists',     0),
    ("(declare-fun forall ((List Int) Bool) Bool)(declare-fun p (Int) Bool)"
     "(assert (forall ((x Int)) (=> (forall l true) (p x))))",           'universals', 0),
    # a COMPOUND first argument is a list but not a list of pairs -- no file in the tree
    # writes `(exists (tl l) v)` today, and a mutation that tests only `isinstance(list)`
    # passes every other case here, so the pair-ness is pinned on its own
    ("(declare-fun exists ((List Int) Bool) Bool)(declare-fun tl ((List Int)) (List Int))"
     "(declare-fun p (Int) Bool)"
     "(assert (forall ((x Int)) (=> (p x) (exists (tl l) true))))",      'exists',     0),
    # and the genuine binder beside it still fires, so the guard is not a blanket refusal
    ("(declare-fun exists ((List Int) Bool) Bool)(declare-fun q (Int) Bool)"
     "(assert (forall ((x Int)) (=> (exists l true) (exists ((y Int)) (q y)))))",
                                                                         'exists',     1),

    # --- the universals arm: a term variable quantified universally at NEGATIVE
    # polarity with an unknown in scope, which is the same obligation after NNF ---
    ("(declare-fun p (Int) Bool)(declare-fun q (Int) Bool)"
     "(assert (forall ((x Int)) (=> (forall ((z Int)) (q z)) (p x))))", 'universals', 1),
    # the clause's own universal prefix is POSITIVE and must never be collected
    ("(declare-fun p (Int) Bool)"
     "(assert (forall ((x Int)) (p x)))",                               'universals', 0),
    # a quantified premise over a universal symbol is a constraint, not an obligation
    ("(declare-forall-fun u (Int) Bool)(declare-fun p (Int) Bool)"
     "(assert (forall ((x Int)) (=> (forall ((z Int)) (u z)) (p x))))", 'universals', 0),
    # a head `forall` is positive: `body => forall z. q z` hoists and stays Horn
    ("(declare-fun p (Int) Bool)(declare-fun q (Int) Bool)"
     "(assert (forall ((x Int)) (=> (p x) (forall ((z Int)) (q z)))))", 'universals', 0),
    # the default arm must NOT fire on the premise the universals arm collects
    ("(declare-fun p (Int) Bool)(declare-fun q (Int) Bool)"
     "(assert (forall ((x Int)) (=> (forall ((z Int)) (q z)) (p x))))", 'exists',     0),
    # and `both` collects either shape, here the head existential
    ("(declare-fun q (Int Int) Bool)"
     "(assert (forall ((x Int)) (=> (p x) (exists ((y Int)) (q x y)))))", 'both',     1),
    ("(declare-fun p (Int) Bool)(declare-fun q (Int) Bool)"
     "(assert (forall ((x Int)) (=> (forall ((z Int)) (q z)) (p x))))", 'both',       1),

    # --- trap 7: a binder the theory fixes through a constructor equation is
    # removed by the reader before skolemising and forces no witness ---
    ("(declare-datatypes ((O 0)) (((Some (val Int)) (None))))(declare-fun p (Int) Bool)"
     "(declare-fun r (O) Bool)"
     "(assert (forall ((v O)) (=> (and (r v) (not (or (= v None) (exists ((i Int)) "
     "(and (= v (Some i)) (p i)))))) false)))",                       'exists',     0),
    # the same block with a variable NO equation fixes keeps an obligation
    ("(declare-datatypes ((O 0)) (((Some (val Int)) (None))))(declare-fun p (Int Int) Bool)"
     "(declare-fun r (O) Bool)"
     "(assert (forall ((v O)) (=> (and (r v) (not (exists ((i Int) (j Int)) "
     "(and (= (Some i) v) (p i j))))) false)))",                     'exists',     1),
    # two fields of one constructor: the first fixes i, its guard fixes j
    ("(declare-datatypes ((P 0)) (((pair (fst Int) (snd Int)))))(declare-fun q (Int Int) Bool)"
     "(assert (forall ((v P)) (exists ((i Int) (j Int)) (and (= v (pair i j)) (q i j)))))",
                                                                         'exists',     0),
    # x in two fields is not one path: the reader leaves it, so does this
    ("(declare-datatypes ((P 0)) (((pair (fst Int) (snd Int)))))(declare-fun q (Int) Bool)"
     "(assert (forall ((v P)) (exists ((i Int)) (and (= v (pair i i)) (q i)))))",
                                                                         'exists',     1),
    # a codatatype's equality does not decompose: nothing is pinned
    ("(declare-codatatypes ((S 0)) (((cons (hd Int) (tl S)))))(declare-fun q (Int) Bool)"
     "(assert (forall ((v S) (w S)) (exists ((i Int)) (and (= v (cons i w)) (q i)))))",
                                                                         'exists',     1),
    # a negative `forall` whose antecedent fixes the variable is the same thing
    ("(declare-datatypes ((O 0)) (((Some (val Int)) (None))))(declare-fun p (Int) Bool)"
     "(declare-fun r (O) Bool)"
     "(assert (forall ((v O)) (=> (forall ((i Int)) (=> (= v (Some i)) (p i))) (r v))))",
                                                                         'universals', 0),
]

def selftest():
    import tempfile
    bad = 0
    for src, mode, want in SELFTEST:
        with tempfile.NamedTemporaryFile('w', suffix='.smt2', delete=False) as fh:
            fh.write(src); p = fh.name
        got = len(hits(p, mode)); os.unlink(p)
        ok = (got == want)
        bad += not ok
        print("%s %-10s want=%d got=%d  %s"
              % ("ok  " if ok else "FAIL", mode, want, got, src[:56]))
    print("selftest: %d of %d" % (len(SELFTEST) - bad, len(SELFTEST)))
    return 1 if bad else 0

args = sys.argv[1:]
if '--selftest' in args: sys.exit(selftest())
if '--class' in args:
    # one line per file: its corpus by the placement rule, its features, its path
    for root in [a for a in args if not a.startswith('--')]:
        files = ([root] if os.path.isfile(root)
                 else sorted(glob.glob(os.path.join(root, '**', '*.smt2'), recursive=True)))
        if not files: sys.exit("no .smt2 under " + root)
        for f in files:
            d, k, e, u = features(f)
            print("%-8s D=%d K=%d E=%d U=%d %s" % (corpus_of(d, k, e, u), d, k, e, u, f))
    sys.exit(0)
why = '--why' in args
mode = ('both' if '--both' in args else
        'universals' if '--universals' in args else 'exists')
roots = [a for a in args if not a.startswith('--')]
if not roots:
    sys.exit("usage: witness_obligations.py "
             "[--why|--selftest|--universals|--both] <dir|file> ...")
for root in roots:
    if not os.path.exists(root): sys.exit("no such path: " + root)
    files = ([root] if os.path.isfile(root)
             else sorted(glob.glob(os.path.join(root, '**', '*.smt2'), recursive=True)))
    if not files: sys.exit("no .smt2 under " + root)   # an empty set is not a result
    for f in files:
        h = hits(f, mode)
        if h:
            print(f)
            if why:
                for op, binder, _ in h[:6]:
                    print("    %s %s" % (op, re.sub(r'\s+', ' ', str(binder))[:70]))
