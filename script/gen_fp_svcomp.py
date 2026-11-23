#!/usr/bin/env python3
"""Write the floating-point verification conditions of SV-COMP tasks (sv-benchmarks 06ef45a2a18) that this repository
uses as solver regression inputs: eleven as QF_FP scripts (the smt part), tasks whose answer reading floats as exact
reals gets wrong, and five as Horn clauses (the chc part), the degree-4 Taylor polynomial of sqrt(1 + x) of floats-cdfpl/square_4
to square_8.  Each task's statements (its C assignments, assumption and assertion) are transcribed below by hand; this
script compiles them to SMT-LIB with C's usual arithmetic conversions (FLT_EVAL_METHOD 0), conversions on assignment,
round to nearest even, and == as fp.eq.  A QF_FP file is sat iff the task's error is reachable; a CHC file wraps the
same condition as a fact clause into one predicate over every constant and a goal clause (sat iff the property holds).

  script/gen_fp_svcomp.py [ROOT]          write ROOT/SMT/fp-svcomp/*.smt2 and ROOT/CHC/fp-svcomp/*.smt2 (ROOT defaults
                                          to benchmarks; both directories are ignored); script/check_smoke.sh runs it
                                          when either is missing
  script/gen_fp_svcomp.py --part P OUT    write only part P (smt or chc) into OUT/*.smt2; the fetch entries
                                          fp-svcomp-smt and fp-svcomp-chc of script/fetch_benchmarks.sh run it so

Every output is a function of this script alone: no file is read, nothing is random, the Python 3 standard library
suffices.  The pins are script/fetch/fp-svcomp.pinned (<part>/<file name> <TAB> sha256), compared by the fetch entry.
"""
import os, re, sys
from fractions import Fraction

# Each part is written into its format's directory, benchmarks/<format>/<source>/ as for every constraint format.
_args = sys.argv[1:]
PART = None
if _args[:1] == ['--part']:
    if len(_args) != 3 or _args[1] not in ('smt', 'chc'):
        sys.exit('usage: gen_fp_svcomp.py [ROOT] | --part smt|chc OUT')
    PART = _args[1]
    OUTS = {PART: _args[2]}
else:
    _root = _args[0] if _args else 'benchmarks'
    OUTS = {'smt': os.path.join(_root, 'SMT', 'fp-svcomp'), 'chc': os.path.join(_root, 'CHC', 'fp-svcomp')}
FMT = {'F32': (8, 24), 'F64': (11, 53)}

def round_fp(q, ty):
    """Exact IEEE round-to-nearest-even of a rational to ty; returns an SMT-LIB fp literal."""
    eb, sb = FMT[ty]
    bias = 2 ** (eb - 1) - 1
    if q == 0:
        return '(_ +zero %d %d)' % (eb, sb)
    s = 1 if q < 0 else 0
    a = abs(q)
    e = a.numerator.bit_length() - a.denominator.bit_length()
    while Fraction(2) ** e > a: e -= 1
    while Fraction(2) ** (e + 1) <= a: e += 1
    emin = 1 - bias
    if e < emin: e = emin
    scaled = a / Fraction(2) ** (e - (sb - 1))
    m = scaled.numerator // scaled.denominator
    r = scaled - m
    if r > Fraction(1, 2) or (r == Fraction(1, 2) and m % 2 == 1): m += 1
    if m == 2 ** sb: m //= 2; e += 1
    if e > bias:
        return '(_ %sinf %d %d)' % ('-' if s else '+', eb, sb)
    if m < 2 ** (sb - 1):
        be, frac = 0, m
    else:
        be, frac = e + bias, m - 2 ** (sb - 1)
    return '(fp #b%d #b%s #b%s)' % (s, format(be, '0%db' % eb), format(frac, '0%db' % (sb - 1)))

def parse_lit(t):
    """C floating literal -> (Fraction, ty)."""
    ty = 'F32' if t[-1] in 'fF' else 'F64'
    t = t.rstrip('fF')
    if t.lower().startswith('0x'):
        mant, ex = re.match(r'0[xX]([0-9a-fA-F.]+)[pP]([-+]?\d+)$', t).groups()
        if '.' in mant:
            ip, fp_ = mant.split('.')
        else:
            ip, fp_ = mant, ''
        v = Fraction(int(ip or '0', 16)) + (Fraction(int(fp_, 16), 16 ** len(fp_)) if fp_ else 0)
        return v * Fraction(2) ** int(ex), ty
    return Fraction(t), ty

# ---------------- a small C expression parser ----------------
TOK = re.compile(r'\s*(0[xX][0-9a-fA-F.]+[pP][-+]?\d+[fF]?|\d+\.\d*(?:[eE][-+]?\d+)?[fF]?|\d*\.\d+(?:[eE][-+]?\d+)?[fF]?|\d+[eE][-+]?\d+[fF]?|\d+|[A-Za-z_]\w*|&&|\|\||==|!=|<=|>=|[-+*/()<>!])')

def tokens(s):
    s = s.strip(); pos = 0; out = []
    while pos < len(s):
        m = TOK.match(s, pos)
        if not m: raise ValueError('lex at %r' % s[pos:])
        out.append(m.group(1)); pos = m.end()
    return out

class P:
    def __init__(self, s, env): self.t = tokens(s); self.i = 0; self.env = env
    def peek(self): return self.t[self.i] if self.i < len(self.t) else None
    def eat(self, x=None):
        v = self.t[self.i]
        if x is not None and v != x: raise ValueError('expected %s got %s' % (x, v))
        self.i += 1; return v
    def parse(self):
        e = self.lor()
        if self.peek() is not None: raise ValueError('trailing ' + str(self.t[self.i:]))
        return e
    def lor(self):
        e = self.land()
        while self.peek() == '||': self.eat(); e = ('or', e, self.land())
        return e
    def land(self):
        e = self.cmp()
        while self.peek() == '&&': self.eat(); e = ('and', e, self.cmp())
        return e
    def cmp(self):
        e = self.add()
        while self.peek() in ('<', '>', '<=', '>=', '==', '!='):
            op = self.eat(); e = ('cmp', op, e, self.add())
        return e
    def add(self):
        e = self.mul()
        while self.peek() in ('+', '-'):
            op = self.eat(); e = ('bin', op, e, self.mul())
        return e
    def mul(self):
        e = self.un()
        while self.peek() in ('*', '/'):
            op = self.eat(); e = ('bin', op, e, self.un())
        return e
    def un(self):
        if self.peek() == '-': self.eat(); return ('neg', self.un())
        if self.peek() == '!': self.eat(); return ('not', self.un())
        if self.peek() == '(' and self.t[self.i + 1] in ('float', 'double') and self.t[self.i + 2] == ')':
            self.eat(); ty = {'float': 'F32', 'double': 'F64'}[self.eat()]; self.eat(')')
            return ('cast', ty, self.un())
        return self.atom()
    def atom(self):
        t = self.eat()
        if t == '(':
            e = self.lor(); self.eat(')'); return e
        if re.match(r'[A-Za-z_]', t): return ('var', t, self.env[t])
        if re.match(r'^\d+$', t): return ('int', int(t))
        v, ty = parse_lit(t); return ('lit', v, ty)

def ty_of(e):
    k = e[0]
    if k == 'var': return e[2]
    if k == 'lit': return e[2]
    if k == 'int': return 'INT'
    if k == 'cast': return e[1]
    if k == 'neg': return ty_of(e[1])
    if k == 'bin':
        a, b = ty_of(e[2]), ty_of(e[3])
        if 'F64' in (a, b): return 'F64'
        if 'F32' in (a, b): return 'F32'
        return 'INT'
    return 'Bool'

def conv(s, src, dst):
    """SMT of converting a term of type src to dst."""
    if src == dst: return s
    eb, sb = FMT[dst]
    return '((_ to_fp %d %d) RNE %s)' % (eb, sb, s)

def smt(e, want=None):
    k = e[0]
    if k == 'var': return conv(e[1], e[2], want or e[2])
    if k == 'lit': return round_fp(e[1], want or e[2]) if (want or e[2]) == e[2] else conv(round_fp(e[1], e[2]), e[2], want)
    if k == 'int': return round_fp(Fraction(e[1]), want)
    if k == 'cast':
        r = conv(smt(e[2]), ty_of(e[2]), e[1]) if ty_of(e[2]) != 'INT' else round_fp(Fraction(e[2][1]), e[1])
        return conv(r, e[1], want or e[1])
    if k == 'neg':
        t = ty_of(e[1]); return conv('(fp.neg %s)' % smt(e[1]), t, want or t)
    if k == 'bin':
        t = ty_of(e)
        op = {'+': 'fp.add RNE', '-': 'fp.sub RNE', '*': 'fp.mul RNE', '/': 'fp.div RNE'}[e[1]]
        return conv('(%s %s %s)' % (op, smt(e[2], t), smt(e[3], t)), t, want or t)
    if k == 'cmp':
        a, b = ty_of(e[2]), ty_of(e[3])
        t = 'F64' if 'F64' in (a, b) else 'F32'
        x, y = smt(e[2], t), smt(e[3], t)
        op = e[1]
        if op == '!=': return '(not (fp.eq %s %s))' % (x, y)
        return '(%s %s %s)' % ({'<': 'fp.lt', '>': 'fp.gt', '<=': 'fp.leq', '>=': 'fp.geq', '==': 'fp.eq'}[op], x, y)
    if k == 'and': return '(and %s %s)' % (smt(e[1]), smt(e[2]))
    if k == 'or': return '(or %s %s)' % (smt(e[1]), smt(e[2]))
    if k == 'not': return '(not %s)' % smt(e[1])
    raise ValueError(k)

# ---------------- query writing ----------------
# the published name of each query and the comment it starts with
SMT_NAMES = {'rump_double_W': 'fp_rump_double_unsat', 'rump_float_W': 'fp_rump_float_unsat', 'addsub_float_inexact_W': 'fp_addsub_float_inexact_unsat', 'float_double_W': 'fp_double_to_float_differs_unsat', 'float_no_simp6_W': 'fp_subnormal_rounding_three_paths_unsat', 'float_no_simp7_W': 'fp_subnormal_product_rounds_to_least_unsat', 'float20_W': 'fp_subnormal_casting_three_paths_unsat', 'nan_double_W': 'fp_nan_double_not_equal_itself_sat', 'nan_float_W': 'fp_nan_float_not_equal_itself_sat', 'dart_dart_W': 'fp_cube_sign_fails_at_nan_sat', 'inv_square_1_W': 'fp_square_underflows_to_zero_sat'}
SMT_HEADERS = {'rump_double_W': ['; The verification condition of sv-benchmarks c/float-benchs/Rump_double.c read bit-precisely', '; (IEEE binary32/binary64, round to nearest even): unsat. Reading the floats as', '; exact reals gives the opposite answer (rounding). The violation is reachable iff', '; this is sat.'], 'rump_float_W': ['; The verification condition of sv-benchmarks c/float-benchs/Rump_float.c read bit-precisely', '; (IEEE binary32/binary64, round to nearest even): unsat. Reading the floats as', '; exact reals gives the opposite answer (rounding). The violation is reachable iff', '; this is sat.'], 'addsub_float_inexact_W': ['; The verification condition of sv-benchmarks c/float-benchs/addsub_float_inexact.c read bit-precisely', '; (IEEE binary32/binary64, round to nearest even): unsat. Reading the floats as', '; exact reals gives the opposite answer (absorption). The violation is reachable iff', '; this is sat.'], 'float_double_W': ['; The verification condition of sv-benchmarks c/float-benchs/float_double.c read bit-precisely', '; (IEEE binary32/binary64, round to nearest even): unsat. Reading the floats as', '; exact reals gives the opposite answer (fptrunc). The violation is reachable iff', '; this is sat.'], 'float_no_simp6_W': ['; The verification condition of sv-benchmarks c/floats-cbmc-regression/float-no-simp6.c read bit-precisely', '; (IEEE binary32/binary64, round to nearest even): unsat. Reading the floats as', '; exact reals gives the opposite answer (subnormal rounding); three paths disjoined). The violation is reachable iff', '; this is sat.'], 'float_no_simp7_W': ['; The verification condition of sv-benchmarks c/floats-cbmc-regression/float-no-simp7.c read bit-precisely', '; (IEEE binary32/binary64, round to nearest even): unsat. Reading the floats as', '; exact reals gives the opposite answer (subnormal rounding). The violation is reachable iff', '; this is sat.'], 'float20_W': ['; The verification condition of sv-benchmarks c/floats-cbmc-regression/float20.c read bit-precisely', '; (IEEE binary32/binary64, round to nearest even): unsat. Reading the floats as', '; exact reals gives the opposite answer (1<<FULP) folded to 2). The violation is reachable iff', '; this is sat.'], 'nan_double_W': ['; The verification condition of sv-benchmarks c/float-benchs/nan_double.c read bit-precisely', '; (IEEE binary32/binary64, round to nearest even): sat. Reading the floats as', '; exact reals gives the opposite answer (NaN). The violation is reachable iff', '; this is sat.'], 'nan_float_W': ['; The verification condition of sv-benchmarks c/float-benchs/nan_float.c read bit-precisely', '; (IEEE binary32/binary64, round to nearest even): sat. Reading the floats as', '; exact reals gives the opposite answer (NaN). The violation is reachable iff', '; this is sat.'], 'dart_dart_W': ['; The verification condition of sv-benchmarks c/floats-nonlinear/dart-dart.c read bit-precisely', '; (IEEE binary32/binary64, round to nearest even): sat. Reading the floats as', '; exact reals gives the opposite answer (NaN). The violation is reachable iff', '; this is sat.'], 'inv_square_1_W': ['; The verification condition of sv-benchmarks c/float-benchs/inv_square-1.c read bit-precisely', '; (IEEE binary32/binary64, round to nearest even): sat. Reading the floats as', '; exact reals gives the opposite answer (underflow). The violation is reachable iff', '; this is sat.']}
CHC_NAMES = {'square_4_W': 'fp_sqrt_taylor_poly_below_1_39844_sat', 'square_5_W': 'fp_sqrt_taylor_poly_below_1_3985_sat', 'square_6_W': 'fp_sqrt_taylor_poly_below_1_399_sat', 'square_7_W': 'fp_sqrt_taylor_poly_below_1_4_sat', 'square_8_W': 'fp_sqrt_taylor_poly_below_1_5_sat'}
CHC_HEADERS = {'square_4_W': ['; sv-benchmarks c/floats-cdfpl/square_4.c (06ef45a2a18) read bit-precisely: for binary32 x in [0, 1) the', '; degree-4 Taylor polynomial of sqrt(1 + x), evaluated in binary32 with round-to-nearest-even, stays in', '; [0, 1.39844) (TRUE task).  Bit-precise Z3 and cvc5 leave the clause undecided at 120 s; the', '; rounding-error relaxation proves it.  Generated by script/gen_fp_svcomp.py.'], 'square_5_W': ['; sv-benchmarks c/floats-cdfpl/square_5.c (06ef45a2a18) read bit-precisely: for binary32 x in [0, 1) the', '; degree-4 Taylor polynomial of sqrt(1 + x), evaluated in binary32 with round-to-nearest-even, stays in', '; [0, 1.3985) (TRUE task).  Bit-precise Z3 and cvc5 leave the clause undecided at 120 s; the', '; rounding-error relaxation proves it.  Generated by script/gen_fp_svcomp.py.'], 'square_6_W': ['; sv-benchmarks c/floats-cdfpl/square_6.c (06ef45a2a18) read bit-precisely: for binary32 x in [0, 1) the', '; degree-4 Taylor polynomial of sqrt(1 + x), evaluated in binary32 with round-to-nearest-even, stays in', '; [0, 1.399) (TRUE task).  Bit-precise Z3 and cvc5 leave the clause undecided at 120 s; the', '; rounding-error relaxation proves it.  Generated by script/gen_fp_svcomp.py.'], 'square_7_W': ['; sv-benchmarks c/floats-cdfpl/square_7.c (06ef45a2a18) read bit-precisely: for binary32 x in [0, 1) the', '; degree-4 Taylor polynomial of sqrt(1 + x), evaluated in binary32 with round-to-nearest-even, stays in', '; [0, 1.4) (TRUE task).  Bit-precise Z3 and cvc5 leave the clause undecided at 120 s; the', '; rounding-error relaxation proves it.  Generated by script/gen_fp_svcomp.py.'], 'square_8_W': ['; sv-benchmarks c/floats-cdfpl/square_8.c (06ef45a2a18) read bit-precisely: for binary32 x in [0, 1) the', '; degree-4 Taylor polynomial of sqrt(1 + x), evaluated in binary32 with round-to-nearest-even, stays in', '; [0, 1.5) (TRUE task).  Bit-precisely, cvc5 decided the clause in 13 s and Z3 in 67 s (one run each);', "; PCSat's bit-precise level did not within 60 s, and the rounding-error relaxation proves it.", '; Generated by script/gen_fp_svcomp.py.']}
WRITTEN = []  # (pin key "<part>/<file name>", path written)

def write(name, task, kind, logic, status, decls, asserts, note):
    gen = ['; task: %s' % task, '; kind: %s' % kind, '; %s' % note]
    if name in SMT_NAMES:
        lines = SMT_HEADERS[name] + ['(set-logic %s)' % logic, '(set-info :status %s)' % status] + decls
        lines += ['(assert %s)' % a for a in asserts] + ['(check-sat)', '(exit)']
        part, base = 'smt', SMT_NAMES[name] + '.smt2'
    elif name in CHC_NAMES:
        ds = [re.match(r'\(declare-const (\S+) (.*)\)$', d).groups() for d in decls]
        vs = ' '.join('(%s %s)' % d for d in ds)
        args = ' '.join(d[0] for d in ds)
        lines = CHC_HEADERS[name] + gen + [
            '; CHC reading: a fact clause from every assertion but the last into S over all constants,',
            '; and the goal S /\\ (the negated property) => false; sat = the property holds',
            '(set-logic HORN)',
            '(declare-fun S (%s) Bool)' % ' '.join(d[1] for d in ds),
            '(assert (forall (%s) (=> (and %s) (S %s))))' % (vs, ' '.join(asserts[:-1]), args),
            '(assert (forall (%s) (=> (and (S %s) %s) false)))' % (vs, args, asserts[-1]),
            '(check-sat)']
        part, base = 'chc', CHC_NAMES[name] + '.smt2'
    else:
        return
    if part not in OUTS:
        return
    path = os.path.join(OUTS[part], base)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write('\n'.join(lines) + '\n')
    WRITTEN.append((part + '/' + base, path))

def sort(ty): return '(_ FloatingPoint %d %d)' % FMT[ty]

class Prog:
    """A straight-line program: SSA declarations with equalities (a clause body after elimination)."""
    def __init__(self): self.env = {}; self.decls = []; self.asserts = []; self.n = 0
    def var(self, name, ty):
        self.env[name] = ty; self.decls.append('(declare-const %s %s)' % (name, sort(ty)))
    def let(self, name, ty, expr):
        e = P(expr, self.env).parse()
        src = ty_of(e)
        rhs = smt(e, ty) if src != 'INT' else round_fp(Fraction(e[1]), ty)
        # assignment to a variable of type ty converts (fptrunc / fpext) as C does
        if src not in ('INT', ty): rhs = conv(smt(e), src, ty)
        nm = '%s_%d' % (name, self.n); self.n += 1
        self.var(nm, ty); self.asserts.append('(= %s %s)' % (nm, rhs))
        self.env[name] = ty
        self.alias = getattr(self, 'alias', {}); self.alias[name] = nm
        return nm
    def cond(self, expr):
        return smt(P(self.subst(expr), self.env2()).parse())
    def env2(self):
        d = dict(self.env)
        for k, v in getattr(self, 'alias', {}).items(): d[v] = self.env[k]
        return d
    def subst(self, expr):
        al = getattr(self, 'alias', {})
        return re.sub(r'\b[A-Za-z_]\w*\b', lambda m: al.get(m.group(0), m.group(0)), expr)
    def assign(self, name, ty, expr):
        return self.let(name, ty, self.subst(expr))

def straight(name, task, ty_inputs, stmts, assume, prop, status, note, logic='QF_FP'):
    """ty_inputs: [(var, ty)] nondet inputs; stmts: [(var, ty, expr)]; checks assume && !prop."""
    p = Prog()
    for v, t in ty_inputs:
        p.var(v, t); p.alias = getattr(p, 'alias', {}); p.alias[v] = v
    for v, t, ex in stmts: p.assign(v, t, ex)
    asserts = list(p.asserts)
    if assume: asserts.append(p.cond(assume))
    asserts.append('(not %s)' % p.cond(prop))
    write(name, task, 'W', logic, status, p.decls, asserts, note)

def fifteen():
    straight('rump_double_W', 'float-benchs/Rump_double', [], [
        ('x', 'F64', '77617.'), ('y', 'F64', '33096.'),
        ('r', 'F64', '333.75 * y*y*y*y*y*y + x*x * (11.0 * x*x*y*y - y*y*y*y*y*y - 121.0 * y*y*y*y - 2.0) + 5.5 * y*y*y*y*y*y*y*y + x / (2. * y)')],
        None, 'r >= 0', 'unsat', 'TRUE task; R0 answered NO (rounding)')
    straight('rump_float_W', 'float-benchs/Rump_float', [], [
        ('x', 'F32', '77617.f'), ('y', 'F32', '33096.f'),
        ('r', 'F32', '333.75f * y*y*y*y*y*y + x*x * (11.0f * x*x*y*y - y*y*y*y*y*y - 121.0f * y*y*y*y - 2.0f) + 5.5f * y*y*y*y*y*y*y*y + x / (2.f * y)')],
        None, 'r >= 0', 'unsat', 'TRUE task; R0 answered NO (rounding)')
    straight('addsub_float_inexact_W', 'float-benchs/addsub_float_inexact', [], [
        ('x', 'F32', '1e8f'), ('y', 'F32', 'x + 1.f'), ('z', 'F32', 'x - 1.f'), ('r', 'F32', 'y - z')],
        None, 'r == 0.f', 'unsat', 'TRUE task; R0 answered NO (absorption)')
    straight('float_double_W', 'float-benchs/float_double', [], [
        ('x', 'F64', '1e20 + 1.'), ('y', 'F32', 'x')],
        None, 'x != y', 'unsat', 'TRUE task; R0 answered NO (fptrunc)')
    # float-no-simp6: three functions, each a separate path to reach_error; one query per path, disjoined
    p = Prog()
    for v, t, ex in [('a1', 'F32', '0x1.000000p-1f'), ('a2', 'F32', '0x1.fffffep-126f'), ('ra', 'F32', 'a1 * a2'),
                     ('b1', 'F32', '0x1.000000p+1f'), ('b2', 'F32', '0x1.fffffep-126f'), ('rb', 'F32', 'b2 / b1'),
                     ('cd', 'F64', '0x1.fffffep-127'), ('cf', 'F32', 'cd')]:
        p.assign(v, t, ex)
    viol = '(or (not %s) (not %s) (not %s))' % (p.cond('ra == 0x1.0p-126f'), p.cond('rb == 0x1.0p-126f'), p.cond('cf == 0x1.0p-126f'))
    write('float_no_simp6_W', 'floats-cbmc-regression/float-no-simp6', 'W', 'QF_FP', 'unsat', p.decls, p.asserts + [viol],
          'TRUE task; R0 answered NO (subnormal rounding); three paths disjoined')
    straight('float_no_simp7_W', 'floats-cbmc-regression/float-no-simp7', [], [
        ('f', 'F32', '0x1.9e0c22p-101f'), ('g', 'F32', '-0x1.3c9014p-50f'), ('target', 'F32', '-0x1p-149f'), ('result', 'F32', 'f * g')],
        None, 'result == target', 'unsat', 'TRUE task; R0 answered NO (subnormal rounding)')
    p = Prog()
    for v, t in [('fmin', 'F32'), ('gmin', 'F32'), ('d', 'F64')]:
        p.var(v, t); p.alias = getattr(p, 'alias', {}); p.alias[v] = v
    for v, t, ex in [('mod1', 'F32', '0x1.0p-23 * 2'), ('u1', 'F32', 'fmin * mod1'),
                     ('mod2', 'F32', '0x1.0p-23 * 2'), ('du', 'F64', '(double)gmin * (double)mod2'), ('u2', 'F32', 'du'),
                     ('cf', 'F32', 'd')]:
        p.assign(v, t, ex)
    pre = [p.cond('fmin == 0x1.fffffep-105f'), p.cond('gmin == 0x1.fffffep-105f'), p.cond('d == 0x1.fffffep-127')]
    viol = '(or (not %s) (not %s) (not %s))' % (p.cond('u1 == 0x1p-126f'), p.cond('u2 == 0x1p-126f'), p.cond('cf == 0x1p-126f'))
    write('float20_W', 'floats-cbmc-regression/float20', 'W', 'QF_FP', 'unsat', p.decls, p.asserts + pre + [viol],
          'TRUE task; R0 answered NO (subnormal rounding); three paths disjoined, (1<<FULP) folded to 2')
    straight('nan_double_W', 'float-benchs/nan_double', [('x', 'F64')], [], None, 'x == x', 'sat', 'FALSE task; R0 answered YES (NaN)')
    straight('nan_float_W', 'float-benchs/nan_float', [('x', 'F32')], [], None, 'x == x', 'sat', 'FALSE task; R0 answered YES (NaN)')
    straight('dart_dart_W', 'floats-nonlinear/dart-dart', [('x', 'F64')], [('y', 'F64', 'x * x * x')], None,
             '(x >= 0.0 && y >= 0.0) || (x <= 0.0 && y <= 0.0)', 'sat', 'FALSE task; R0 answered YES (NaN)')
    straight('inv_square_1_W', 'float-benchs/inv_square-1', [('x', 'F32')], [('y', 'F32', 'x * x')],
             'x >= -1.f && x <= 1.f && x != 0.f', 'y != 0.f', 'sat', 'FALSE task; R0 answered YES (underflow)')

SQUARE = '1.0f + 0.5f*x - 0.125f*x*x + 0.0625f*x*x*x - 0.0390625f*x*x*x*x'

def squares():
    for k, V in enumerate(['1.39f', '1.398f', '1.39843f', '1.39844f', '1.3985f', '1.399f', '1.4f', '1.5f'], 1):
        truth = k >= 4
        straight('square_%d_W' % k, 'floats-cdfpl/square_%d' % k, [('IN', 'F32')], [('x', 'F32', 'IN'), ('result', 'F32', SQUARE)],
                 'IN >= 0.0f && IN < 1.0f', 'result >= 0.0f && result < %s' % V, 'unsat' if truth else 'sat',
                 '%s task; R0 answered correctly' % ('TRUE' if truth else 'FALSE'))

def compare_with_pin(pin):
    """Exit 3, listing them, when an output differs from the pinned sha256, is missing, or is not pinned.  The pin's
    keys are "<part>/<file name>"; with --part only that part's keys are compared."""
    import hashlib
    got = {k: hashlib.sha256(open(p, 'rb').read()).hexdigest() for k, p in WRITTEN}
    if os.environ.get('PIN_WRITE'):
        with open(os.environ['PIN_WRITE'], 'w') as f:
            f.write('# outputs of script/gen_fp_svcomp.py, pinned: <part>/<file name><TAB>sha256\n')
            for k in sorted(got): f.write('%s\t%s\n' % (k, got[k]))
        print('wrote the pin', os.environ['PIN_WRITE'])
        return
    if not os.path.exists(pin):
        print('no pin at %s: outputs not compared' % pin); return
    want = dict(l.rstrip('\n').split('\t') for l in open(pin) if l.strip() and not l.startswith('#'))
    want = {k: v for k, v in want.items() if k.split('/', 1)[0] in OUTS}
    bad = sorted(k for k in set(got) | set(want) if got.get(k) != want.get(k))
    if bad:
        print('DIFFERS FROM THE PIN %s (%d files):' % (pin, len(bad)))
        for k in bad: print('  %s  %s  %s' % (k, want.get(k, '-'), got.get(k, '-')))
        sys.exit(3)
    print('every output matches the pin %s' % pin)

def stage():
    """Without --part, each output directory appears whole or not at all: the files are written into a fresh staging
    directory beside it, which publish() renames onto it at the end.  script/check_smoke.sh generates when a directory
    is missing, and two smoke runs started together in one tree both did: one run's open(..., 'w') truncated a file
    the other had just written and was hashing, so the other failed its pin comparison, and a run that found the
    directory already created read inputs not yet written.  A rename is atomic, and a run that finds the directory
    published by another discards its own copy, which is byte-identical (the outputs are a function of this script
    alone, and pinned).  Returns the final directories, or None under --part, which writes in place as before."""
    global OUTS
    if PART: return None
    import tempfile
    final, OUTS = dict(OUTS), {}
    for k, d in final.items():
        parent = os.path.dirname(d) or '.'
        os.makedirs(parent, exist_ok=True)
        OUTS[k] = tempfile.mkdtemp(prefix='.%s.tmp.' % os.path.basename(d), dir=parent)
    return final

def publish(final):
    """Rename each staging directory onto its final name; a name another run published first keeps its files."""
    import shutil
    for k, d in sorted(final.items()):
        if not os.path.isdir(d):
            try:
                os.rename(OUTS[k], d)
                continue
            except OSError:
                if not os.path.isdir(d): raise
        shutil.rmtree(OUTS[k], ignore_errors=True)

if __name__ == '__main__':
    FINAL = stage()
    try:
        fifteen(); squares()
        print('wrote %d files under %s' % (len(WRITTEN), ' and '.join((FINAL or OUTS)[k] for k in sorted(OUTS))))
        compare_with_pin(os.environ.get('PINNED', 'script/fetch/fp-svcomp.pinned'))
    except BaseException:
        if FINAL:
            import shutil
            for d in OUTS.values(): shutil.rmtree(d, ignore_errors=True)
        raise
    if FINAL: publish(FINAL)
