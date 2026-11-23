#!/usr/bin/env python3
"""Generate the muCLP (`.hes`) inputs of the JKind Lustre realizability contracts (Katis et al., TACAS 2018).

The sources are every `.lus` of github.com/andreaskatis/synthesis-benchmarks at 5d8a62418a0f (no licence:
fetched, never tracked), placed by `script/fetch_benchmarks.sh lustre-contracts` in
benchmarks/upstream/lustre-contracts/.  This script translates each contract's realizability question to a
muCLP validity query, one file per contract, and writes nothing outside the output directory.  Run from the
repository root:

  script/gen_lustre_hes.py --fetch                    place the sources (checked against the sha256 manifest)
  script/gen_lustre_hes.py [--out DIR] [--jobs N] [--timeout S] [--only REL ...]
                                                      translate every source of script/fetch/lustre-contracts.manifest
  script/gen_lustre_hes.py --convert IN.lus OUT.hes [--source-label TEXT] [--assert-mode jkind|guarantee]
                                                      translate one file (exit 0 written, 3 refused, with one
                                                      line `REFUSED <construct>: <detail>` on stdout)

Output (default benchmarks/muCLP/lustre-contracts/): `<dir>__<name>_<valid|invalid|unknown>.hes`, the source's
path with `/` written `__` and the suffix its expected answer from script/fetch/lustre-contracts.expected (REAL is
`valid`, UNREAL `invalid`, no label `unknown`), and STATUS.tsv in the shape of script/gen_issy_hes.py's record: a
`# tools:` line (the generator's sha256), then one line per source

  source  family  generator  gen_status  outcome  expected  seconds  bytes  detail

with family the source's top directory, outcome `generated` or `refused-<construct>` (or `gen-timeout`), and
detail the translation's report (sizes, assumption form) or its refusal; and SHA256SUMS, a checksum per output.  Exit status 0 when every source has a
record, 1 when a source is missing (run --fetch), 2 on a usage error.

Semantics (JKind's realizability check, Gacek et al. NFM 2015; Katis et al. TACAS 2018 eq. (1)):
the main node's inputs listed in `--%REALIZABLE` are the environment's; every other variable of the
main node (the remaining inputs, the outputs, the locals, and every variable of an inlined node
instance) is the system's.  At each step the environment picks its inputs first, then the system
picks its variables.  The transition T is the conjunction of all equations and all assertions (as
in JKind's Lustre2Sexp), the guarantee P the conjunction of the `--%PROPERTY` expressions.  The
assumption is JKind's: the environment's input is admissible iff some choice of the system's
variables satisfies T; then the system must satisfy T /\ P and stay viable:

  Viable(s) =nu forall x. (exists y. T(s,x,y)) => exists y. T(s,x,y) /\ P(s,x,y) /\ Viable(s')

When every assertion depends (through definitions) only on x and s, `exists y. T` reduces to the
assertions themselves, and the file says so.  Realizable iff the query holds: muCLP `valid` means
realizable, `invalid` unrealizable.  Each output's header comment states the modelling choices.

Two translations that look natural are wrong, and the known-answer contracts of
test/corpus_converters/lustre/ pin both: `pre e` of a compound `e` must read e over the previous values of
its variables (a fresh variable for `pre e` makes the pre-initial values of e's variables independent, and a
contract whose guarantees read `pre (x > y)` and `pre (x <= y)` together becomes unrealizable), and a negation
is printed parenthesised after constant folding (`not true /\ ...` is a syntax error to the muCLP reader).
"""

import argparse
import concurrent.futures
import hashlib
import os
import re
import subprocess
import sys
import time
from fractions import Fraction

class Refuse(Exception):
    def __init__(self, construct, detail=''):
        super().__init__(construct)
        self.construct = construct
        self.detail = detail

# ---------------------------------------------------------------- lexer
KEYWORDS = {'node', 'returns', 'var', 'let', 'tel', 'type', 'const', 'assert', 'pre', 'not',
            'and', 'or', 'xor', 'if', 'then', 'else', 'true', 'false', 'int', 'real', 'bool',
            'struct', 'enum', 'div', 'mod', 'function', 'when', 'current', 'merge', 'fby',
            'subrange', 'of', 'condact', 'contract', 'imported', 'include', 'floor'}
TOK_RE = re.compile(r'''
   (?P<ws>\s+)
 | (?P<annot>--%[A-Za-z_]+)
 | (?P<lcom>--[^\n]*)
 | (?P<bcom>\(\*.*?\*\))
 | (?P<ccom>/\*.*?\*/)
 | (?P<real>[0-9]+\.[0-9]*([eE][-+]?[0-9]+)?|[0-9]+[eE][-+]?[0-9]+)
 | (?P<int>[0-9]+)
 | (?P<id>[A-Za-z_~][A-Za-z_0-9~]*)
 | (?P<op>->|=>|<>|<=|>=|:=|[-+*/<>=(),;:{}\[\].^\#|])
''', re.S | re.X)

def lex(text):
    toks = []
    pos = 0
    while pos < len(text):
        m = TOK_RE.match(text, pos)
        if not m:
            raise Refuse('lexical error', 'at %r' % text[pos:pos + 20])
        pos = m.end()
        k = m.lastgroup
        v = m.group(k)
        if k in ('ws', 'lcom', 'bcom', 'ccom'):
            continue
        if k == 'annot':
            toks.append(('annot', v[3:]))
        elif k == 'id':
            toks.append(('kw', v) if v in KEYWORDS else ('id', v))
        elif k == 'real':
            toks.append(('real', Fraction(v)))
        elif k == 'int':
            toks.append(('int', int(v)))
        else:
            toks.append(('op', v))
    toks.append(('eof', None))
    return toks

# ---------------------------------------------------------------- parser
class Parser:
    def __init__(self, toks):
        self.t = toks
        self.i = 0

    def peek(self, k=0):
        return self.t[self.i + k]

    def next(self):
        tok = self.t[self.i]
        self.i += 1
        return tok

    def accept(self, kind, val=None):
        tok = self.peek()
        if tok[0] == kind and (val is None or tok[1] == val):
            self.i += 1
            return tok
        return None

    def expect(self, kind, val=None):
        tok = self.accept(kind, val)
        if tok is None:
            raise Refuse('parse error', 'expected %s %s, got %r at token %d' % (kind, val or '', self.peek(), self.i))
        return tok

    def ident(self):
        return self.expect('id')[1]

    def program(self):
        types, consts, nodes = {}, {}, []
        while self.peek()[0] != 'eof':
            if self.accept('kw', 'type'):
                name = self.ident()
                self.expect('op', '=')
                types[name] = self.typeexpr()
                self.expect('op', ';')
            elif self.accept('kw', 'const'):
                name = self.ident()
                if self.accept('op', ':'):
                    self.typeexpr()
                self.expect('op', '=')
                consts[name] = self.expr()
                self.expect('op', ';')
            elif self.accept('kw', 'node'):
                nodes.append(self.node())
            elif self.peek() == ('kw', 'function'):
                raise Refuse('function declaration')
            elif self.peek()[0] == 'kw' and self.peek()[1] in ('contract', 'imported', 'include'):
                raise Refuse(self.peek()[1])
            else:
                raise Refuse('parse error', 'top level %r' % (self.peek(),))
        return types, consts, nodes

    def typeexpr(self):
        tok = self.next()
        if tok[0] == 'kw' and tok[1] in ('int', 'real', 'bool'):
            ty = tok[1]
        elif tok == ('kw', 'subrange'):
            raise Refuse('subrange type')
        elif tok == ('kw', 'struct'):
            self.expect('op', '{')
            fields = []
            while not self.accept('op', '}'):
                f = self.ident()
                self.expect('op', ':')
                fields.append((f, self.typeexpr()))
                self.accept('op', ';')
                self.accept('op', ',')
            ty = ('struct', fields)
        elif tok == ('kw', 'enum'):
            self.expect('op', '{')
            vals = [self.ident()]
            while self.accept('op', ','):
                vals.append(self.ident())
            self.expect('op', '}')
            ty = ('enum', vals)
        elif tok[0] == 'id':
            ty = ('named', tok[1])
        else:
            raise Refuse('parse error', 'type %r' % (tok,))
        if self.peek() == ('op', '^'):
            raise Refuse('array type')
        return ty

    def params(self, closer):
        out = []
        while not self.accept('op', closer):
            names = [self.ident()]
            while self.accept('op', ','):
                names.append(self.ident())
            self.expect('op', ':')
            ty = self.typeexpr()
            if self.peek() == ('kw', 'when'):
                raise Refuse('clock (when) on a declaration')
            out += [(n, ty) for n in names]
            self.accept('op', ';')
        return out

    def node(self):
        name = self.ident()
        self.expect('op', '(')
        ins = self.params(')')
        self.expect('kw', 'returns')
        self.expect('op', '(')
        outs = self.params(')')
        self.accept('op', ';')
        locs = []
        if self.accept('kw', 'var'):
            while self.peek() != ('kw', 'let'):
                names = [self.ident()]
                while self.accept('op', ','):
                    names.append(self.ident())
                self.expect('op', ':')
                ty = self.typeexpr()
                if self.peek() == ('kw', 'when'):
                    raise Refuse('clock (when) on a declaration')
                locs += [(n, ty) for n in names]
                self.expect('op', ';')
        self.expect('kw', 'let')
        eqs, asserts, props, real_in, is_main = [], [], [], None, False
        while not self.accept('kw', 'tel'):
            tok = self.peek()
            if tok[0] == 'annot':
                self.next()
                a = tok[1]
                if a == 'MAIN':
                    is_main = True
                    self.accept('op', ';')
                elif a == 'PROPERTY':
                    props.append(self.expr())
                    self.expect('op', ';')
                elif a == 'REALIZABLE':
                    real_in = []
                    if self.peek() != ('op', ';'):
                        real_in.append(self.ident())
                        while self.accept('op', ','):
                            real_in.append(self.ident())
                    self.expect('op', ';')
                else:
                    raise Refuse('annotation --%' + a)
            elif self.accept('kw', 'assert'):
                asserts.append(self.expr())
                self.expect('op', ';')
            else:
                lhs = []
                if self.accept('op', '('):
                    lhs.append(self.ident())
                    while self.accept('op', ','):
                        lhs.append(self.ident())
                    self.expect('op', ')')
                else:
                    lhs.append(self.ident())
                    while self.accept('op', ','):
                        lhs.append(self.ident())
                self.expect('op', '=')
                eqs.append((lhs, self.expr()))
                self.expect('op', ';')
        self.accept('op', ';')
        return dict(name=name, ins=ins, outs=outs, locs=locs, eqs=eqs, asserts=asserts,
                    props=props, real_in=real_in, is_main=is_main)

    # precedence: if < -> < => < or,xor < and < rel < +,- < *,/,div,mod < unary < postfix
    def expr(self):
        return self.arrow()

    def arrow(self):
        a = self.implies()
        if self.accept('op', '->'):
            return ('arrow', a, self.arrow())
        return a

    def implies(self):
        a = self.orx()
        if self.accept('op', '=>'):
            return ('bin', '=>', a, self.implies())
        return a

    def orx(self):
        a = self.andx()
        while True:
            if self.accept('kw', 'or'):
                a = ('bin', 'or', a, self.andx())
            elif self.accept('kw', 'xor'):
                a = ('bin', 'xor', a, self.andx())
            else:
                return a

    def andx(self):
        a = self.rel()
        while self.accept('kw', 'and'):
            a = ('bin', 'and', a, self.rel())
        return a

    def rel(self):
        a = self.add()
        while True:
            tok = self.peek()
            if tok[0] == 'op' and tok[1] in ('<', '<=', '>', '>=', '=', '<>'):
                self.next()
                a = ('bin', tok[1], a, self.add())
            else:
                return a

    def add(self):
        a = self.mul()
        while True:
            tok = self.peek()
            if tok[0] == 'op' and tok[1] in ('+', '-'):
                self.next()
                a = ('bin', tok[1], a, self.mul())
            else:
                return a

    def mul(self):
        a = self.unary()
        while True:
            tok = self.peek()
            if tok in (('op', '*'), ('op', '/'), ('kw', 'div'), ('kw', 'mod')):
                self.next()
                a = ('bin', tok[1], a, self.unary())
            else:
                return a

    def unary(self):
        if self.accept('op', '-'):
            return ('neg', self.unary())
        if self.accept('kw', 'not'):
            return ('not', self.unary())
        if self.accept('kw', 'pre'):
            return ('pre', self.unary())
        if self.peek() == ('kw', 'if'):
            self.next()
            c = self.expr()
            self.expect('kw', 'then')
            a = self.expr()
            self.expect('kw', 'else')
            b = self.expr()
            return ('ite', c, a, b)
        for kw, what in (('when', 'clock (when)'), ('current', 'clock (current)'),
                         ('merge', 'clock (merge)'), ('fby', 'fby'), ('condact', 'condact')):
            if self.peek() == ('kw', kw):
                raise Refuse(what)
        return self.postfix()

    def postfix(self):
        e = self.primary()
        while True:
            if self.accept('op', '.'):
                e = ('field', e, self.ident())
            elif self.peek() == ('op', '['):
                raise Refuse('array access')
            elif self.peek() == ('kw', 'when'):
                raise Refuse('clock (when)')
            elif self.peek() == ('op', '{') and e[0] != 'var':
                raise Refuse('record update')
            else:
                return e

    def primary(self):
        tok = self.next()
        if tok[0] == 'int':
            return ('int', tok[1])
        if tok[0] == 'real':
            return ('real', tok[1])
        if tok == ('kw', 'true'):
            return ('bool', True)
        if tok == ('kw', 'false'):
            return ('bool', False)
        if tok[0] == 'kw' and tok[1] in ('real', 'int', 'floor'):
            raise Refuse('type cast %s(...)' % tok[1])
        if tok == ('op', '#'):
            raise Refuse('# (at most one) operator')
        if tok == ('op', '['):
            raise Refuse('array literal')
        if tok == ('op', '('):
            es = [self.expr()]
            while self.accept('op', ','):
                es.append(self.expr())
            self.expect('op', ')')
            return es[0] if len(es) == 1 else ('tuple', es)
        if tok[0] == 'id':
            name = tok[1]
            if self.accept('op', '('):
                args = []
                if not self.accept('op', ')'):
                    args.append(self.expr())
                    while self.accept('op', ','):
                        args.append(self.expr())
                    self.expect('op', ')')
                return ('call', name, args)
            if self.peek() == ('op', '{'):
                self.next()
                fields = {}
                while not self.accept('op', '}'):
                    f = self.ident()
                    if self.peek() == ('op', ':='):
                        raise Refuse('record update')
                    self.expect('op', '=')
                    fields[f] = self.expr()
                    self.accept('op', ';')
                return ('rec', name, fields)
            return ('var', name)
        raise Refuse('parse error', 'primary %r' % (tok,))

# ---------------------------------------------------------------- elaboration
# scalar AST: ('var',n) ('int',i) ('real',F) ('bool',b) ('neg',e) ('not',e) ('bin',op,a,b)
# ('ite',c,a,b) ('pre',e) ('arrow',a,b); scalar types 'int' 'real' 'bool' ('enum',n)

class Elab:
    def __init__(self, types, consts, nodes):
        self.types = types
        self.nodes = {n['name']: n for n in nodes}
        self.consts = consts
        self.enumconst = {}
        for tname, ty in types.items():
            if isinstance(ty, tuple) and ty[0] == 'enum':
                for i, v in enumerate(ty[1]):
                    self.enumconst[v] = (i, len(ty[1]))
        self.vtype = {}     # scalar var -> 'int'|'real'|'bool'
        self.vrange = {}    # scalar var -> (lo, hi) for enums
        self.eqs = []       # (var, scalar expr)
        self.asserts = []
        self.ninst = 0
        self.ntmp = 0
        self.depth = 0
        self.notes = set()

    def resolve(self, ty):
        seen = 0
        while isinstance(ty, tuple) and ty[0] == 'named':
            if ty[1] not in self.types:
                raise Refuse('unknown type', ty[1])
            ty = self.types[ty[1]]
            seen += 1
            if seen > 50:
                raise Refuse('cyclic type')
        return ty

    def declare(self, name, ty):
        """Return the value tree of a variable of type ty named name (flattened)."""
        ty = self.resolve(ty)
        if ty in ('int', 'real', 'bool'):
            self.vtype[name] = ty
            return ('var', name)
        if ty[0] == 'enum':
            self.vtype[name] = 'int'
            self.vrange[name] = (0, len(ty[1]) - 1)
            self.notes.add('enum')
            return ('var', name)
        if ty[0] == 'struct':
            self.notes.add('record')
            return {f: self.declare(name + '__' + f, fty) for f, fty in ty[1]}
        raise Refuse('type', repr(ty))

    def stype(self, e):
        k = e[0]
        if k == 'var':
            return self.vtype[e[1]]
        if k in ('int', 'real', 'bool'):
            return k
        if k == 'not':
            return 'bool'
        if k in ('neg', 'pre'):
            return self.stype(e[1])
        if k == 'arrow':
            return self.stype(e[1])
        if k == 'ite':
            return self.stype(e[2])
        if k == 'bin':
            if e[1] in ('and', 'or', 'xor', '=>', '<', '<=', '>', '>=', '=', '<>'):
                return 'bool'
            ta = self.stype(e[2])
            return ta
        raise Refuse('internal', 'stype %r' % (k,))

    def fresh(self, base, ty):
        self.ntmp += 1
        n = '%s__t%d' % (base, self.ntmp)
        self.vtype[n] = ty
        return n

    def instantiate(self, node, prefix, is_main):
        self.depth += 1
        if self.depth > 40:
            raise Refuse('recursive node call')
        env = {}
        for n, ty in node['ins'] + node['outs'] + node['locs']:
            env[n] = self.declare(prefix + n, ty)
        for lhs, rhs in node['eqs']:
            val = self.value(rhs, env, prefix)
            if len(lhs) == 1:
                if lhs[0] not in env:
                    raise Refuse('undeclared variable', lhs[0])
                self.assign(env[lhs[0]], val)
            else:
                if not isinstance(val, list) or len(val) != len(lhs):
                    raise Refuse('tuple arity mismatch')
                for l, v in zip(lhs, val):
                    self.assign(env[l], v)
        for a in node['asserts']:
            v = self.value(a, env, prefix)
            self.asserts.append(v)
        props = []
        if is_main:
            props = [self.value(p, env, prefix) for p in node['props']]
        self.depth -= 1
        return env, props

    def assign(self, target, val):
        if isinstance(target, dict):
            if not isinstance(val, dict) or set(val) != set(target):
                raise Refuse('record shape mismatch')
            for f in target:
                self.assign(target[f], val[f])
        else:
            if isinstance(val, (dict, list)):
                raise Refuse('record/tuple assigned to scalar')
            self.eqs.append((target[1], val))

    def leaves_eq(self, a, b):
        if isinstance(a, dict):
            if not isinstance(b, dict) or set(a) != set(b):
                raise Refuse('record shape mismatch')
            out = None
            for f in sorted(a):
                c = self.leaves_eq(a[f], b[f])
                out = c if out is None else ('bin', 'and', out, c)
            return out if out is not None else ('bool', True)
        return ('bin', '=', a, b)

    def lift(self, f, *vals):
        """Apply a scalar constructor fieldwise over record values."""
        if any(isinstance(v, dict) for v in vals):
            keys = None
            for v in vals:
                if isinstance(v, dict):
                    keys = set(v) if keys is None else keys
                    if set(v) != keys:
                        raise Refuse('record shape mismatch')
            return {k: self.lift(f, *[v[k] if isinstance(v, dict) else v for v in vals]) for k in keys}
        if any(isinstance(v, list) for v in vals):
            raise Refuse('tuple in expression')
        return f(*vals)

    def value(self, e, env, prefix):
        k = e[0]
        if k == 'var':
            n = e[1]
            if n in env:
                return env[n]
            if n in self.consts:
                return self.value(self.consts[n], {}, prefix)
            if n in self.enumconst:
                return ('int', self.enumconst[n][0])
            raise Refuse('undeclared variable', n)
        if k in ('int', 'real', 'bool'):
            return e
        if k == 'field':
            v = self.value(e[1], env, prefix)
            if not isinstance(v, dict) or e[2] not in v:
                raise Refuse('field access on non-record', e[2])
            return v[e[2]]
        if k == 'rec':
            return {f: self.value(x, env, prefix) for f, x in e[2].items()}
        if k == 'tuple':
            return [self.value(x, env, prefix) for x in e[1]]
        if k in ('neg', 'not', 'pre'):
            v = self.value(e[1], env, prefix)
            return self.lift(lambda x: (k, x), v)
        if k == 'arrow':
            a = self.value(e[1], env, prefix)
            b = self.value(e[2], env, prefix)
            if isinstance(a, list):
                return [self.lift(lambda x, y: ('arrow', x, y), x, y) for x, y in zip(a, b)]
            return self.lift(lambda x, y: ('arrow', x, y), a, b)
        if k == 'ite':
            c = self.value(e[1], env, prefix)
            a = self.value(e[2], env, prefix)
            b = self.value(e[3], env, prefix)
            if isinstance(a, list):
                return [self.lift(lambda x, y: ('ite', c, x, y), x, y) for x, y in zip(a, b)]
            return self.lift(lambda x, y: ('ite', c, x, y), a, b)
        if k == 'bin':
            op = e[1]
            a = self.value(e[2], env, prefix)
            b = self.value(e[3], env, prefix)
            if op in ('=', '<>') and (isinstance(a, dict) or isinstance(b, dict)):
                r = self.leaves_eq(a, b)
                return r if op == '=' else ('not', r)
            if isinstance(a, (dict, list)) or isinstance(b, (dict, list)):
                raise Refuse('operator on record/tuple', op)
            return ('bin', op, a, b)
        if k == 'call':
            f = e[1]
            if f not in self.nodes:
                raise Refuse('call of undeclared node or function', f)
            callee = self.nodes[f]
            args = [self.value(a, env, prefix) for a in e[2]]
            if len(args) != len(callee['ins']):
                raise Refuse('call arity', f)
            self.ninst += 1
            p = '%s__%d__' % (f, self.ninst)
            cenv, _ = self.instantiate(callee, p, False)
            for (n, _), a in zip(callee['ins'], args):
                self.assign(cenv[n], a)
            outs = [cenv[n] for n, _ in callee['outs']]
            self.notes.add('node call inlined')
            return outs[0] if len(outs) == 1 else outs
        raise Refuse('internal', 'value %r' % (k,))

# ---------------------------------------------------------------- normalisation and checks

def subexprs(e):
    k = e[0]
    if k in ('var', 'int', 'real', 'bool', 'prev'):
        return []
    if k == 'bin':
        return [e[2], e[3]]
    return list(e[1:])

def mapsub(e, f):
    k = e[0]
    if k in ('var', 'int', 'real', 'bool', 'prev'):
        return e
    if k == 'bin':
        return ('bin', e[1], f(e[2]), f(e[3]))
    return (k,) + tuple(f(x) for x in e[1:])

def const_val(e):
    """Exact value of a variable-free numeric/bool expression without pre/->, else None."""
    k = e[0]
    if k == 'int':
        return Fraction(e[1])
    if k == 'real':
        return e[1]
    if k == 'neg':
        v = const_val(e[1])
        return None if v is None else -v
    if k == 'bin' and e[1] in ('+', '-', '*'):
        a, b = const_val(e[2]), const_val(e[3])
        if a is None or b is None:
            return None
        return a + b if e[1] == '+' else a - b if e[1] == '-' else a * b
    if k == 'bin' and e[1] == '/':
        a, b = const_val(e[2]), const_val(e[3])
        if a is None or b is None or b == 0:
            return None
        return a / b
    return None


class Gen:
    def __init__(self, el):
        self.el = el

    def normalise_pre(self, e):
        """Bring every pre down to a variable.  pre e, where e has no pre or -> inside, is e with
        every variable v replaced by pre v: exact at every step, the first included, where all of
        e's pre-initial values are the same free values (JKind's translation indexes the whole of e
        at the previous step).  Only a pre whose argument itself contains pre or -> gets a fresh
        local defined by the argument; its pre-initial value is then a free value of its own."""
        k = e[0]
        if k == 'pre':
            a = self.normalise_pre(e[1])
            if a[0] == 'var':
                return ('pre', a)
            if not has_temporal(a):
                return distribute_pre(a)
            ty = self.el.stype(a)
            n = self.el.fresh('pre', ty)
            self.new_eqs.append((n, a))
            self.notes.add('pre of a temporal expression named by a fresh variable')
            return ('pre', ('var', n))
        return mapsub(e, self.normalise_pre)

    def check_linear(self, e):
        if e[0] == 'bin' and e[1] in ('*', '/', 'div', 'mod'):
            ty = self.el.stype(e)
            if e[1] == '*':
                if const_val(e[2]) is None and const_val(e[3]) is None:
                    raise Refuse('nonlinear multiplication')
            else:
                if const_val(e[3]) is None:
                    raise Refuse('nonlinear division' if e[1] == '/' else 'nonlinear ' + e[1])
                if const_val(e[3]) == 0:
                    raise Refuse('division by zero')
                if e[1] == '/' and ty == 'int':
                    raise Refuse('integer division with /')
        for s in subexprs(e):
            self.check_linear(s)

    def run(self, env, props, real_in):
        el = self.el
        self.notes = el.notes
        self.new_eqs = []
        eqs = [(v, self.normalise_pre(x)) for v, x in el.eqs]
        asserts = [self.normalise_pre(x) for x in el.asserts]
        props = [self.normalise_pre(x) for x in props]
        while self.new_eqs:
            more, self.new_eqs = self.new_eqs, []
            eqs += more
        for _, x in eqs:
            self.check_linear(x)
        for x in asserts + props:
            self.check_linear(x)
        # environment variables
        envvars = []
        for n in real_in:
            if n not in env:
                raise Refuse('REALIZABLE names no input', n)
            envvars += flatten(env[n])
        self.envvars = envvars
        self.eqs, self.asserts, self.props = eqs, asserts, props
        return self.emit()

    # -- per-step specialisation: arrow resolved by the init flag, pre v -> ('prev', v)
    def spec(self, e, init):
        k = e[0]
        if k == 'arrow':
            return self.spec(e[1] if init else e[2], init)
        if k == 'pre':
            return ('prev', e[1][1])
        return mapsub(e, lambda x: self.spec(x, init))

    def emit(self):
        el = self.el
        steps = {}
        for init in (True, False):
            eqs = [(v, simp(self.spec(x, init))) for v, x in self.eqs]
            asserts = [simp(self.spec(x, init)) for x in self.asserts]
            props = [simp(self.spec(x, init)) for x in self.props]
            steps[init] = (eqs, asserts, props)
        # state variables: those read by pre in the non-initial step (the recursive one)
        state = sorted(set().union(*[prevs(x) for _, x in steps[False][0]],
                                   *[prevs(x) for x in steps[False][1] + steps[False][2]]))
        init_prevs = sorted(set().union(*[prevs(x) for _, x in steps[True][0]],
                                        *[prevs(x) for x in steps[True][1] + steps[True][2]]))
        self.state = state
        self.init_prevs = init_prevs
        bodies = {}
        for init in (True, False):
            bodies[init] = self.step_body(*steps[init], next_state=state)
        return bodies

    def step_body(self, eqs, asserts, props, next_state):
        el = self.el
        envset = set(self.envvars)
        defs = {}
        multi = set()
        for v, x in eqs:
            if v in envset:
                raise Refuse('equation defines an environment input', v)
            if v in defs:
                multi.add(v)
            defs.setdefault(v, x)
        extra_eqs = [(v, x) for v, x in eqs if v in multi]
        # inlining candidates: defined once, not a state variable
        stateset = set(next_state)
        uses = {}
        def count(x):
            for v in vars_of(x):
                uses[v] = uses.get(v, 0) + 1
        for v, x in defs.items():
            count(x)
        for x in asserts + props:
            count(x)
        for v in next_state:
            uses[v] = uses.get(v, 0) + 1
        inl = {v for v, x in defs.items()
               if v not in stateset and v not in multi
               and (uses.get(v, 0) <= 1 or x[0] in ('var', 'int', 'real', 'bool', 'prev'))}
        memo = {}
        def expand(x):
            if x[0] == 'var' and x[1] in inl:
                n = x[1]
                if n not in memo:
                    memo[n] = None
                    memo[n] = simp(expand(defs[n]))
                if memo[n] is None:
                    raise Refuse('cyclic definition', n)
                return memo[n]
            return mapsub(x, expand)
        kept = [(v, simp(expand(x))) for v, x in defs.items() if v not in inl] + [(v, simp(expand(x))) for v, x in extra_eqs]
        asserts = [simp(expand(x)) for x in asserts]
        props = [simp(expand(x)) for x in props]
        # liveness from properties, assertions and the next state
        kdefs = {}
        for v, x in kept:
            kdefs.setdefault(v, []).append(x)
        def live_from(roots_exprs, roots_vars):
            live = set()
            work = list(roots_vars)
            for x in roots_exprs:
                work += list(vars_of(x))
            while work:
                v = work.pop()
                if v in live:
                    continue
                live.add(v)
                for x in kdefs.get(v, []):
                    work += list(vars_of(x))
            return live
        live = live_from(asserts + props, next_state)
        live_a = live_from(asserts, [])
        return dict(kept=kept, asserts=asserts, props=props, live=live, live_a=live_a, defs=defs, inl=inl, expand=expand)


ASSERT_MODE = 'jkind'

def has_temporal(e):
    if e[0] in ('pre', 'arrow'):
        return True
    return any(has_temporal(x) for x in subexprs(e))

def distribute_pre(e):
    if e[0] == 'var':
        return ('pre', e)
    return mapsub(e, distribute_pre)

def has_ite(e):
    if e[0] == 'ite':
        return True
    return any(has_ite(x) for x in subexprs(e))

def flatten(v):
    if isinstance(v, dict):
        out = []
        for f in sorted(v):
            out += flatten(v[f])
        return out
    return [v[1]]

def vars_of(e):
    out = set()
    def go(x):
        if x[0] == 'var':
            out.add(x[1])
        for s in subexprs(x):
            go(s)
    go(e)
    return out

def prevs(e):
    out = set()
    def go(x):
        if x[0] == 'prev':
            out.add(x[1])
        for s in subexprs(x):
            go(s)
    go(e)
    return out

def simp(e):
    """Boolean constant folding and ite with a constant condition."""
    e = mapsub(e, simp)
    k = e[0]
    if k == 'not' and e[1][0] == 'bool':
        return ('bool', not e[1][1])
    if k == 'ite' and e[1][0] == 'bool':
        return e[2] if e[1][1] else e[3]
    if k == 'bin':
        op, a, b = e[1], e[2], e[3]
        if op == 'and':
            if a == ('bool', False) or b == ('bool', False):
                return ('bool', False)
            if a == ('bool', True):
                return b
            if b == ('bool', True):
                return a
        if op == 'or':
            if a == ('bool', True) or b == ('bool', True):
                return ('bool', True)
            if a == ('bool', False):
                return b
            if b == ('bool', False):
                return a
        if op == '=>':
            if a == ('bool', False) or b == ('bool', True):
                return ('bool', True)
            if a == ('bool', True):
                return b
    return e

# ---------------------------------------------------------------- printing

def lit(q, ty):
    """Print an exact constant of sort ty."""
    q = Fraction(q)
    neg = q < 0
    q = abs(q)
    if ty == 'int':
        if q.denominator != 1:
            raise Refuse('internal', 'non-integral int constant')
        s = str(q.numerator)
    else:
        d = q.denominator
        d2 = d
        for p in (2, 5):
            while d2 % p == 0:
                d2 //= p
        if d2 == 1:
            # finite decimal
            k = 0
            while (q * 10 ** k).denominator != 1:
                k += 1
            n = q * 10 ** k
            digits = str(n.numerator).rjust(k + 1, '0')
            s = digits[:len(digits) - k] + '.' + (digits[len(digits) - k:] or '0')
        else:
            s = '(%d.0 /. %d.0)' % (q.numerator, q.denominator)
    if neg:
        return '(%s - %s)' % ('0' if ty == 'int' else '0.0', s)
    return s


class Printer:
    def __init__(self, el, names, prevname):
        self.el = el
        self.names = names        # scalar var -> muCLP name
        self.prevname = prevname  # state var -> param name
        self.temps = []           # (name, sort)
        self.sides = []           # formulas defining the temps
        self.nt = 0

    def ty(self, e):
        if e[0] == 'prev':
            return self.el.vtype[e[1]]
        if e[0] == 'var':
            return self.el.vtype[e[1]]
        k = e[0]
        if k in ('int', 'real', 'bool'):
            return k
        if k == 'not':
            return 'bool'
        if k == 'neg':
            return self.ty(e[1])
        if k == 'ite':
            return self.ty(e[2])
        if k == 'bin':
            if e[1] in ('and', 'or', 'xor', '=>', '<', '<=', '>', '>=', '=', '<>'):
                return 'bool'
            return self.ty(e[2])
        raise Refuse('internal', 'ty %r' % (k,))

    def boolterm(self, e):
        """An int 0/1 term for a bool expression (needed only as a predicate argument)."""
        if e[0] == 'var':
            return self.names[e[1]]
        if e[0] == 'prev':
            return self.prevname[e[1]]
        if e[0] == 'bool':
            return '1' if e[1] else '0'
        t = self.newtemp('int')
        f = self.fml(e)
        self.sides.append('(0 <= %s /\\ %s <= 1 /\\ ((%s = 1) <=> %s))' % (t, t, t, f))
        return t

    def newtemp(self, sort):
        self.nt += 1
        n = 'k__%d' % self.nt
        self.temps.append((n, sort))
        return n

    def tm(self, e):
        k = e[0]
        ty = self.ty(e)
        if ty == 'bool':
            return self.boolterm(e)
        if k == 'int':
            return lit(e[1], 'int')
        if k == 'real':
            return lit(e[1], 'real')
        if k == 'var':
            return self.names[e[1]]
        if k == 'prev':
            return self.prevname[e[1]]
        cv = const_val(e)
        if cv is not None:
            return lit(cv, ty)
        if k == 'neg':
            return '(%s - %s)' % ('0' if ty == 'int' else '0.0', self.tm(e[1]))
        if k == 'bin':
            op = e[1]
            if op in ('+', '-'):
                return '(%s %s %s)' % (self.tm(e[2]), op, self.tm(e[3]))
            if op == '*':
                ca, cb = const_val(e[2]), const_val(e[3])
                if ca is not None:
                    return '(%s * %s)' % (lit(ca, ty), self.tm(e[3]))
                return '(%s * %s)' % (self.tm(e[2]), lit(cb, ty))
            if op == '/':
                cb = const_val(e[3])
                return '(%s * %s)' % (lit(1 / cb, 'real'), self.tm(e[2]))
            if op in ('div', 'mod'):
                cb = const_val(e[3])
                return '(%s %s %s)' % (self.tm(e[2]), op, lit(cb, 'int'))
        if k == 'ite':
            t = self.newtemp(ty)
            c = self.fml(e[1])
            a = self.tm(e[2])
            b = self.tm(e[3])
            self.sides.append('((%s /\\ %s = %s) \\/ ((not (%s)) /\\ %s = %s))' % (c, t, a, c, t, b))
            return t
        raise Refuse('internal', 'tm %r' % (k,))

    def fml(self, e):
        k = e[0]
        if k == 'bool':
            return 'true' if e[1] else 'false'
        if k == 'var':
            return '(%s = 1)' % self.names[e[1]]
        if k == 'prev':
            return '(%s = 1)' % self.prevname[e[1]]
        if k == 'not':
            return '(not (%s))' % self.fml(e[1])
        if k == 'ite':
            c = self.fml(e[1])
            return '((%s /\\ %s) \\/ ((not (%s)) /\\ %s))' % (c, self.fml(e[2]), c, self.fml(e[3]))
        if k == 'bin':
            op, a, b = e[1], e[2], e[3]
            if op == 'and':
                return '(%s /\\ %s)' % (self.fml(a), self.fml(b))
            if op == 'or':
                return '(%s \\/ %s)' % (self.fml(a), self.fml(b))
            if op == '=>':
                return '(%s => %s)' % (self.fml(a), self.fml(b))
            if op in ('=', '<>', 'xor') and self.ty(a) == 'bool':
                f = '(%s <=> %s)' % (self.fml(a), self.fml(b))
                return f if op == '=' else '(not %s)' % f
            if op in ('<', '<=', '>', '>=', '='):
                return '(%s %s %s)' % (self.tm(a), op, self.tm(b))
            if op == '<>':
                return '(not (%s = %s))' % (self.tm(a), self.tm(b))
        raise Refuse('internal', 'fml %r' % (k,))


def sortname(el, v):
    t = el.vtype[v]
    return 'real' if t == 'real' else 'int'

def rangef(el, v, name):
    t = el.vtype[v]
    if t == 'bool':
        return '(0 <= %s /\\ %s <= 1)' % (name, name)
    if v in el.vrange:
        lo, hi = el.vrange[v]
        return '(%d <= %s /\\ %s <= %d)' % (lo, name, name, hi)
    return None

def binder(q, pairs):
    if not pairs:
        return None
    return '%s %s.' % (q, ' '.join('(%s: %s)' % p for p in pairs))

def conj(fs):
    fs = [f for f in fs if f and f != 'true']
    if not fs:
        return 'true'
    return '(' + ' /\\ '.join(fs) + ')'


def build(path, label):
    text = open(path, encoding='utf-8', errors='replace').read()
    types, consts, nodes = Parser(lex(text)).program()
    if not nodes:
        raise Refuse('no node')
    mains = [n for n in nodes if n['is_main']]
    main = mains[-1] if mains else nodes[-1]
    if main['real_in'] is None:
        raise Refuse('main node has no --%REALIZABLE')
    if not main['props']:
        raise Refuse('main node has no --%PROPERTY')
    el = Elab(types, consts, nodes)
    env, props = el.instantiate(main, '', True)
    g = Gen(el)
    bodies = g.run(env, props, main['real_in'])
    # names
    allvars = set(el.vtype)
    names = {}
    used = set()
    def mk(base):
        s = re.sub(r'[^A-Za-z0-9_]', '_', base)
        cand = 'v_' + s
        i = 0
        while cand in used:
            i += 1
            cand = 'v_%s_%d' % (s, i)
        used.add(cand)
        return cand
    for v in sorted(allvars):
        names[v] = mk(v)
    prevname = {v: 'p' + names[v][1:] for v in allvars}
    state = g.state
    envvars = g.envvars

    def step_text(init):
        b = bodies[init]
        pr = Printer(el, names, prevname)
        live, live_a = b['live'], b['live_a']
        envlive = [v for v in envvars if v in live or v in live_a]
        sysv = sorted(v for v in live if v not in set(envvars))
        cons = []
        for v, x in b['kept']:
            if v not in live:
                continue
            cons.append(defcons(pr, el, names[v], v, x))
        afs = [pr.fml(x) for x in b['asserts']]
        pfs = [pr.fml(x) for x in b['props']]
        nxt = ' '.join('(%s)' % (names[v]) for v in state)
        call = 'Viable' + ((' ' + nxt) if state else '')
        temps = list(pr.temps)
        sides = list(pr.sides)
        exvars = [(names[v], sortname(el, v)) for v in sysv] + temps
        ranges = [rangef(el, v, names[v]) for v in sysv]
        main_part = conj(ranges + cons + sides + afs + pfs + [call])
        ex = binder('exists', exvars)
        guarantee = '(%s %s)' % (ex, main_part) if ex else main_part
        # assumption
        assume_kind = 'none'
        if b['asserts']:
            sysv_a = set(v for v in live_a if v not in set(envvars))
            if ASSERT_MODE == 'guarantee' and (sysv_a or temps_in(afs, temps)):
                # strict reading: an assertion that depends on a system variable is a guarantee
                # only; the assumption is the assertions over inputs and the previous state
                envs = set(envvars)
                direct = []
                for x in b['asserts']:
                    vs = set()
                    work = list(vars_of(x))
                    while work:
                        u = work.pop()
                        if u in vs:
                            continue
                        vs.add(u)
                        for y in [d for w, d in b['kept'] if w == u]:
                            work += list(vars_of(y))
                    if vs <= envs and not has_ite(x):
                        direct.append(x)
                pd = Printer(el, names, prevname)
                dfs = [pd.fml(x) for x in direct]
                assume_kind = 'guarantee'
                if dfs:
                    guarantee = '(%s => %s)' % (conj(dfs), guarantee)
            elif direct_assumption(el, b, envvars, names, prevname) is not None:
                # assertions over environment inputs and the previous state only, once every
                # variable defined from those alone is replaced by its definition
                assume_kind = 'direct'
                guarantee = '(%s => %s)' % (direct_assumption(el, b, envvars, names, prevname), guarantee)
            else:
                assume_kind = 'projected'
                pa = Printer(el, names, prevname)
                cons_a = []
                for v, x in b['kept']:
                    if v not in live_a:
                        continue
                    cons_a.append(defcons(pa, el, names[v], v, x))
                afs_a = [pa.fml(x) for x in b['asserts']]
                sv = sorted(sysv_a)
                uvars = [(names[v], sortname(el, v)) for v in sv] + pa.temps
                body_a = conj([rangef(el, v, names[v]) for v in sv] + cons_a + pa.sides + afs_a)
                fa = binder('forall', uvars)
                noadm = '(not (%s))' % body_a
                if fa:
                    noadm = '(%s %s)' % (fa, noadm)
                guarantee = '(%s \\/ %s)' % (noadm, guarantee)
        envpairs = [(names[v], sortname(el, v)) for v in envlive]
        envr = [rangef(el, v, names[v]) for v in envlive]
        envr = [r for r in envr if r]
        body = guarantee
        if envr:
            body = '(%s => %s)' % (conj(envr), body)
        fa = binder('forall', envpairs)
        if fa:
            body = '%s %s' % (fa, body)
        return body, assume_kind, len(exvars), len(envpairs)

    body0, ak0, nex0, nenv0 = step_text(True)
    body1, ak1, nex1, nenv1 = step_text(False)
    # query: the initial step, with the pre-initial values the environment's (JKind: unconstrained)
    ip = [v for v in g.init_prevs]
    qpairs = [(prevname[v], sortname(el, v)) for v in ip]
    qr = [rangef(el, v, prevname[v]) for v in ip]
    qr = [r for r in qr if r]
    query = body0
    if qr:
        query = '(%s => (%s))' % (conj(qr), query)
    if qpairs:
        query = '%s (%s)' % (binder('forall', qpairs), query)
    params = ' '.join('(%s: %s)' % (prevname[v], sortname(el, v)) for v in state)
    header = make_header(path, label, main, el, g, state, ip, ak0, ak1, nex1, nenv1, consts)
    out = '%s\n%s\ns.t.\nViable%s: bool =nu %s;\n' % (header, query, (' ' + params) if params else '', body1)
    return out, dict(state=len(state), env=len(envvars), exists=nex1, assume=ak1 if ak1 != 'none' else ak0,
                     unguarded_pre=len(ip), notes=sorted(el.notes))

def defcons(pr, el, name, v, x):
    """The defining constraint of a kept variable; a numeric if-then-else at the top defines the
    variable directly by cases instead of through a fresh variable."""
    if el.vtype[v] == 'bool':
        return '((%s = 1) <=> %s)' % (name, pr.fml(x))
    if x[0] == 'ite':
        c = pr.fml(x[1])
        a = defcons(pr, el, name, v, x[2]) if x[2][0] == 'ite' else '%s = %s' % (name, pr.tm(x[2]))
        b = defcons(pr, el, name, v, x[3]) if x[3][0] == 'ite' else '%s = %s' % (name, pr.tm(x[3]))
        return '((%s /\\ %s) \\/ ((not (%s)) /\\ %s))' % (c, a, c, b)
    return '(%s = %s)' % (name, pr.tm(x))

def direct_assumption(el, b, envvars, names, prevname):
    """The assertions as a formula over the environment's inputs and the previous state, when they
    are one: every system variable they reach is defined (once, without a numeric if-then-else)
    from environment inputs, previous values and constants only, and is replaced by its
    definition.  None otherwise."""
    envs = set(envvars)
    defs = {}
    for v, x in b['kept']:
        defs.setdefault(v, []).append(x)
    memo = {}
    def sub(x):
        if x[0] == 'var' and x[1] not in envs:
            v = x[1]
            if v in memo:
                if memo[v] is None:
                    raise Refuse('cyclic definition', v)
                return memo[v]
            ds = defs.get(v, [])
            if len(ds) != 1:
                raise KeyError(v)
            memo[v] = None
            memo[v] = sub(ds[0])
            return memo[v]
        return mapsub(x, sub)
    try:
        xs = [sub(x) for x in b['asserts']]
    except KeyError:
        return None
    pd = Printer(el, names, prevname)
    fs = [pd.fml(x) for x in xs]
    if pd.temps:
        return None
    return conj(fs)

def temps_in(fs, temps):
    names = [n for n, _ in temps]
    return [n for n in names if any(re.search(r'\b%s\b' % re.escape(n), f) for f in fs)]

def make_header(path, label, main, el, g, state, ip, ak0, ak1, nex, nenv, consts):
    ak = ak1 if ak1 != 'none' else ak0
    lines = [
        'Realizability of a JKind Lustre assume-guarantee contract, generated by script/gen_lustre_hes.py.',
        'Source: %s' % label,
        'Main node: %s.  Environment inputs (--%%REALIZABLE): %s.' % (main['name'], ', '.join(main['real_in']) or '(none)'),
        'Semantics (JKind realizability; Gacek et al. NFM 2015, Katis et al. TACAS 2018 eq. (1)): at each',
        'step the environment chooses the REALIZABLE inputs first, then the system chooses every other',
        'variable (other inputs, outputs, locals, inlined node instances).  T = all equations and all',
        'assertions (as in JKind), P = the conjunction of the --%PROPERTY expressions.  Viable is the',
        'greatest fixpoint  Viable(s) = forall x. (exists y. T) => exists y. T /\\ P /\\ Viable(s\').',
        'valid = realizable, invalid = unrealizable.',
        'Modelling choices:',
        '- state s = the previous values of the variables read by pre (%d here); a -> b is a at the' % len(state),
        '  first step and b afterwards, so the first step is the query body and later steps are Viable;',
        '- pre x at the first step reads an unconstrained value chosen by the environment (JKind leaves',
        '  the pre-initial values free in its base check); %d such value(s) are read here;' % len(ip),
        '- pre e, e without pre or ->, is e over the previous values of its variables (exact, first',
        '  step included: one pre-initial value per variable); pre of an expression with pre or ->',
        '  inside is pre of a fresh variable defined by it;',
        '- bool variables are int variables restricted to {0,1} (1 = true); enum values are 0..n-1 in',
        '  declaration order, with that range imposed on every enum-typed variable;',
        '- int stays int and real stays real (Lustre has no implicit cast); a real division is by a',
        '  constant only (multiplication by its exact reciprocal);',
        '- records are flattened field by field; node calls are inlined, one instance per call',
        '  (every instance runs at every step: Lustre without clocks), with the callee\'s assertions',
        '  kept and its properties dropped (JKind checks the main node\'s properties only);',
        '- a variable defined once and used once (or defined by a variable or constant) is substituted;',
        '  a variable no property, assertion or state depends on is dropped (its equation is total);',
        '  an environment input nothing depends on is dropped (its domain is non-empty);',
        '- an if-then-else of numeric sort becomes a fresh existential variable with its defining',
        '  constraint, quantified with the system\'s variables (it is functionally determined);',
        '- assumption form: %s.' % {
            'none': 'no assertions',
            'direct': 'the assertions mention only environment inputs and the previous state, so the admissibility test is the assertions themselves',
            'guarantee': 'STRICT reading (--assert-mode guarantee, not JKind\'s): an assertion that depends on a system variable binds the system only; the assumption is the conjunction of the assertions over environment inputs and the previous state',
            'projected': 'some assertion depends on a system variable, so admissibility is exists y. T (written as not forall y. not T)'}[ak],
        'Sizes: %d environment input(s) quantified per step, %d existential variable(s) per step.' % (nenv, nex),
    ]
    return '/*\n' + '\n'.join(lines) + '\n*/'


MANIFEST = 'script/fetch/lustre-contracts.manifest'
EXPECTED = 'script/fetch/lustre-contracts.expected'
UPSTREAM = 'benchmarks/upstream/lustre-contracts/'
SOURCE_LABEL = 'github.com/andreaskatis/synthesis-benchmarks@5d8a6241 '
SUFFIX = {'REAL': 'valid', 'UNREAL': 'invalid'}


def convert_one(src, dst, label, assert_mode):
    """Translate src to dst; returns (exit status, one-line report)."""
    global ASSERT_MODE
    ASSERT_MODE = assert_mode
    try:
        out, info = build(src, label)
    except Refuse as r:
        return 3, 'REFUSED %s: %s' % (r.construct, r.detail)
    except RecursionError:
        return 3, 'REFUSED recursion depth: expression too deep'
    with open(dst + '.tmp', 'w') as f:
        f.write(out)
    os.replace(dst + '.tmp', dst)
    return 0, 'OK state=%d env=%d exists=%d assume=%s unguarded_pre=%d notes=%s' % (
        info['state'], info['env'], info['exists'], info['assume'], info['unguarded_pre'], ','.join(info['notes']))


def sources():
    """(path relative to the upstream root, placed path) of every manifest line."""
    with open(MANIFEST, encoding='utf-8') as f:
        for line in f:
            if line.startswith('#') or not line.strip():
                continue
            rel, dst, _ = line.rstrip('\n').split('\t')
            yield rel, dst


def read_expected(path):
    table = {}
    with open(path, encoding='utf-8') as f:
        for line in f:
            if line.startswith('#') or not line.strip():
                continue
            cols = line.rstrip('\n').split('\t')
            table[cols[0]] = cols[1]
    return table


def out_name(rel, expected):
    return rel[:-len('.lus')].replace('/', '__') + '_' + SUFFIX.get(expected, 'unknown') + '.hes'


def generate(rel, path, out_dir, expected, timeout):
    """Translate one source in a child process (a runaway translation is killed at the timeout)."""
    dst = os.path.join(out_dir, out_name(rel, expected))
    if os.path.exists(dst):
        os.unlink(dst)
    t0 = time.monotonic()
    cmd = [sys.executable, '-I', os.path.abspath(__file__), '--convert', path, dst,
           '--source-label', SOURCE_LABEL + rel]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        status, report = r.returncode, (r.stdout.strip().splitlines() or [r.stderr.strip()])[-1:]
        report = report[0] if report else ''
    except subprocess.TimeoutExpired:
        status, report = 124, 'killed after %g s' % timeout
    secs = time.monotonic() - t0
    if status == 0:
        outcome = 'generated'
    elif status == 124:
        outcome = 'gen-timeout'
    elif report.startswith('REFUSED '):
        outcome = 'refused-' + re.sub(r'[^a-z0-9]+', '-', report[len('REFUSED '):].split(':')[0].lower()).strip('-')
    else:
        outcome = 'gen-failed'
    size = os.path.getsize(dst) if status == 0 else 0
    return (rel, rel.split('/')[0], 'gen_lustre_hes', str(status), outcome, expected, '%.1f' % secs, str(size),
            ' '.join(report.split()))


def write_sums(out_dir):
    """OUT/SHA256SUMS: `sha256sum` lines for every .hes of the directory, the per-file checksum of the record."""
    lines = []
    for name in sorted(os.listdir(out_dir)):
        if name.endswith('.hes'):
            with open(os.path.join(out_dir, name), 'rb') as f:
                lines.append('%s  %s\n' % (hashlib.sha256(f.read()).hexdigest(), name))
    with open(os.path.join(out_dir, 'SHA256SUMS'), 'w', encoding='utf-8') as f:
        f.writelines(lines)


def main(argv):
    if argv[:1] == ['--convert']:
        ap = argparse.ArgumentParser(prog='gen_lustre_hes.py --convert')
        ap.add_argument('src')
        ap.add_argument('dst')
        ap.add_argument('--source-label')
        ap.add_argument('--assert-mode', choices=('jkind', 'guarantee'), default='jkind')
        a = ap.parse_args(argv[1:])
        status, report = convert_one(a.src, a.dst, a.source_label or a.src, a.assert_mode)
        print(report)
        return status
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--fetch', action='store_true', help='place the sources and stop')
    ap.add_argument('--out', default='benchmarks/muCLP/lustre-contracts')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--timeout', type=float, default=600.0, help='seconds per translation')
    ap.add_argument('--only', nargs='*', help='sources (paths below the upstream root) to translate')
    a = ap.parse_args(argv)
    if a.fetch:
        return subprocess.run(['bash', 'script/fetch_benchmarks.sh', 'lustre-contracts']).returncode
    srcs = list(sources())
    if a.only:
        bad = sorted(set(a.only) - {r for r, _ in srcs})
        if bad:
            print('gen_lustre_hes: not sources: %s' % ' '.join(bad), file=sys.stderr)
            return 2
        srcs = [(r, p) for r, p in srcs if r in a.only]
    missing = [p for _, p in srcs if not os.path.exists(p)]
    if missing:
        print('gen_lustre_hes: %d sources missing (first %s): run script/gen_lustre_hes.py --fetch'
              % (len(missing), missing[0]), file=sys.stderr)
        return 1
    expected = read_expected(EXPECTED)
    os.makedirs(a.out, exist_ok=True)
    with open(os.path.abspath(__file__), 'rb') as f:
        me = hashlib.sha256(f.read()).hexdigest()[:16]
    rows = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futs = [ex.submit(generate, rel, path, a.out, expected.get(rel, '-'), a.timeout) for rel, path in srcs]
        for fut in concurrent.futures.as_completed(futs):
            row = fut.result()
            rows[row[0]] = row
    status_path = os.path.join(a.out, 'STATUS.tsv')
    if a.only and os.path.exists(status_path):
        with open(status_path, encoding='utf-8') as f:
            for line in f:
                if not line.startswith('#'):
                    cols = tuple(line.rstrip('\n').split('\t'))
                    rows.setdefault(cols[0], cols)
    with open(status_path + '.tmp', 'w', encoding='utf-8') as f:
        f.write('# tools: gen_lustre_hes=%s sha256:%s python=%s\n' % (os.path.abspath(__file__), me,
                                                                   sys.version.split()[0]))
        f.write('# source\tfamily\tgenerator\tgen_status\toutcome\texpected\tseconds\tbytes\tdetail\n')
        for rel in sorted(rows):
            f.write('\t'.join(rows[rel]) + '\n')
    os.replace(status_path + '.tmp', status_path)
    write_sums(a.out)
    counts = {}
    for r in rows.values():
        counts[r[4]] = counts.get(r[4], 0) + 1
    print('gen_lustre_hes: ' + ', '.join('%s %d' % kv for kv in sorted(counts.items())) + ', total %d' % len(rows))
    print('DONE')
    return 0


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    sys.exit(main(sys.argv[1:]))
