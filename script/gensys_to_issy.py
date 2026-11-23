#!/usr/bin/env python3
"""gensys_to_issy.py: convert a GenSys (ESEC/FSE 2021) or GenSys-LTL (ASE 2023) game to the issy format.

Usage:
  gensys_to_issy.py --flavour ltl  SRC.py OUT.issy            # a gensys-ltl benchmarks/<n>_<name>.py
  gensys_to_issy.py --flavour fse  SRC.py OUT.issy [--param C=3.0] [--param mode=0]   # a gensys main-branch game

The source is never executed: it is parsed with `ast` and the z3-API subset the games use (And, Or, Not,
Implies, comparisons, +, -, *, numerals, Decimal('...'), module constants, lists of move functions) is
evaluated symbolically.  Anything else is refused with the construct named (exit 3).  Exit 0 = written.

The game GenSys solves (gensys/fixpoints.py, mode 0 = "EA", the only mode the ASE 2023 benchmarks use):
a round is a controller move s -> s' (some move function holds of (s, s')) followed by an environment move
s' -> s'' (environment(s', s'') holds).  Both positions are observed: the simple safety fixpoint checks the
guarantee at s and at s', and the product fixpoints step the property automaton at every position.  The
controller loses where it has no move (an empty Exists); the environment's having no move is a controller
win (a vacuous ForAll).  Realizability (GenSys-LTL) is: every state satisfying init is in the controller's
winning region, and the region is non-empty; with init = False this is "the winning region is non-empty".
GenSys (FSE 2021) has no init: it answers REALIZABLE iff the winning region is non-empty, over Real variables.

The issy game written here (issy's cpreSys: dom(l) and, for every input admitting a system move, some
system move into the target -- an input that admits no system move is not the environment's to play):
  locations start (the first position), cturn (controller to move), eturn (environment to move), lose (a
  sink, colour 0 of a Safety game) and, with an initial region, ok (a winning sink);
  cturn -> eturn : one of the controller moves, over (x, x'); the inputs are unused;
  cturn -> lose  : keep(x), always enabled, so a controller with no move is forced into lose (loses);
  eturn -> cturn : environment(x, i) && x' = i, one input i_v per state variable v: the environment
                   chooses i among its successors; an i outside them admits no system move and so is not
                   playable.  Where the environment has no successor at all GenSys counts a controller win
                   (a vacuous ForAll); issy instead refuses a game whose location may block ("eturn might be
                   blocking"), so such a game is refused at encoding, never encoded with another meaning;
  start -> cturn : true (the system chooses the first state), or, with an initial region, start -> cturn on
                   init and start -> ok (winning sink) on !init, both keeping the state.  issy quantifies
                   the first state universally and reads the formula and the game conjunctively, so an
                   initial region stated only as `assume init` would still make every non-initial first
                   state play the game, and a game whose controller is stuck outside init would come out
                   unrealizable although GenSys answers REALIZABLE.
The objective is a `formula` over the state variables, evaluated at every position (cturn and eturn
alike, as GenSys does): `assume init` + `assert phi`, or `assert X phi` from start.  Variables keep GenSys's domain
(game_type Int or Real; FSE 2021 GenSys declares every variable Real).
"""
import argparse
import ast
import os
import sys
from fractions import Fraction


class Refuse(Exception):
    pass


ISSY_KEYWORDS = {'ok', 'cturn', 'eturn', 'lose', 'start', 'assume', 'assert', 'input', 'state', 'loc', 'from', 'with', 'game', 'formula', 'int',
                 'bool', 'real', 'def', 'F', 'X', 'G', 'U', 'W', 'R', 'Safety', 'Reachability', 'Buechi',
                 'CoBuechi', 'ParityMaxOdd', 'keep', 'havoc', 'to', 'true', 'false', 'mod', 'abs'}

# --------------------------------------------------------------------------------------------------
# Terms: ('num', Fraction) ('var', name, kind) kind in {'cur','next','in'}  ('arith', op, a, b)
# ('neg', a) ('cmp', op, a, b)  ('and', [..]) ('or', [..]) ('not', a) ('bool', b)
# --------------------------------------------------------------------------------------------------


def is_term(v):
    return isinstance(v, tuple) and v and isinstance(v[0], str)


def num(v):
    if isinstance(v, bool):
        return ('bool', v)
    if isinstance(v, (int, Fraction)):
        return ('num', Fraction(v))
    if is_term(v):
        return v
    raise Refuse(f'value {v!r} used as a term')


def as_bool(v):
    if isinstance(v, bool):
        return ('bool', v)
    if is_term(v) and v[0] in ('cmp', 'and', 'or', 'not', 'bool'):
        return v
    raise Refuse(f'non-Boolean {v!r} used as a formula')


class FuncRef:
    def __init__(self, node, env):
        self.node, self.env = node, env


class Evaluator:
    def __init__(self, src_text, tree, params):
        self.src = src_text
        self.params = params            # overrides for `X = sys.argv[k]`
        self.env = {}                   # module-level names
        self.uses = set()               # constructs met, for the header
        for st in tree.body:
            if isinstance(st, ast.FunctionDef):
                self.env[st.name] = FuncRef(st, None)
            elif isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                name = st.targets[0].id
                try:
                    self.env[name] = self.eval(st.value, {})
                except Refuse:
                    self.env[name] = Refuse(f'module constant {name} = {ast.unparse(st.value)}')

    def literal(self, node):
        text = ast.get_source_segment(self.src, node)
        if isinstance(node.value, bool):
            return node.value
        if isinstance(node.value, int):
            return Fraction(node.value)
        if isinstance(node.value, float):
            return Fraction(text)       # the decimal as written, not the binary float
        if isinstance(node.value, str):
            return node.value
        raise Refuse(f'literal {text}')

    def eval(self, node, local):
        if isinstance(node, ast.Constant):
            return self.literal(node)
        if isinstance(node, ast.Name):
            if node.id in local:
                return local[node.id]
            if node.id in self.env:
                v = self.env[node.id]
                if isinstance(v, Refuse):
                    raise v
                return v
            if node.id in ('True', 'False'):
                return node.id == 'True'
            raise Refuse(f'unbound name {node.id}')
        if isinstance(node, ast.List):
            return [self.eval(e, local) for e in node.elts]
        if isinstance(node, ast.Subscript):
            if ast.unparse(node.value) == 'sys.argv':
                key = ast.unparse(node)
                raise Refuse(f'command-line parameter {key} (give --param)')
            raise Refuse(f'subscript {ast.unparse(node)}')
        if isinstance(node, ast.UnaryOp):
            v = self.eval(node.operand, local)
            if isinstance(node.op, ast.USub):
                if isinstance(v, Fraction):
                    return -v
                return ('neg', num(v))
            if isinstance(node.op, ast.Not):
                raise Refuse('Python `not`')
            raise Refuse(f'unary {ast.unparse(node)}')
        if isinstance(node, ast.BinOp):
            a, b = self.eval(node.left, local), self.eval(node.right, local)
            ops = {ast.Add: '+', ast.Sub: '-', ast.Mult: '*'}
            op = ops.get(type(node.op))
            if op is None:
                raise Refuse(f'operator {ast.unparse(node)}')
            if isinstance(a, Fraction) and isinstance(b, Fraction):
                self.uses.add('constant arithmetic folded exactly')
                return {'+': a + b, '-': a - b, '*': a * b}[op]
            if op == '*' and not (isinstance(a, Fraction) or isinstance(b, Fraction)):
                raise Refuse(f'non-linear product {ast.unparse(node)}')
            return ('arith', op, num(a), num(b))
        if isinstance(node, ast.Compare):
            parts = []
            left = self.eval(node.left, local)
            for op, comp in zip(node.ops, node.comparators):
                right = self.eval(comp, local)
                o = {ast.Eq: '=', ast.NotEq: '!=', ast.Lt: '<', ast.LtE: '<=', ast.Gt: '>',
                     ast.GtE: '>='}.get(type(op))
                if o is None:
                    raise Refuse(f'comparison {ast.unparse(node)}')
                parts.append(('cmp', o, num(left), num(right)))
                left = right
            return parts[0] if len(parts) == 1 else ('and', parts)
        if isinstance(node, ast.Call):
            return self.call(node, local)
        raise Refuse(f'expression {ast.unparse(node)}')

    def call(self, node, local):
        fname = ast.unparse(node.func)
        if node.keywords:
            raise Refuse(f'keyword arguments in {ast.unparse(node)}')
        args = []
        for a in node.args:
            if isinstance(a, ast.Starred):
                v = self.eval(a.value, local)
                if not isinstance(v, list):
                    raise Refuse(f'starred non-list in {ast.unparse(node)}')
                args += v
            else:
                args.append(self.eval(a, local))
        if fname in ('And', 'Or'):
            flat = []
            for a in args:
                flat += a if isinstance(a, list) else [a]
            return ('and' if fname == 'And' else 'or', [as_bool(a) for a in flat])
        if fname == 'Not':
            return ('not', as_bool(args[0]))
        if fname == 'Implies':
            self.uses.add('Implies(a, b) written as !a || b')
            return ('or', [('not', as_bool(args[0])), as_bool(args[1])])
        if fname == 'Decimal' and len(args) == 1 and isinstance(args[0], str):
            self.uses.add('Decimal constant taken as the exact decimal written')
            return Fraction(args[0])
        if fname == 'int' and len(args) == 1:
            v = args[0]
            if isinstance(v, str):
                return Fraction(int(v))
            if isinstance(v, Fraction) and v.denominator == 1:
                return v
            raise Refuse(f'int() of {v!r}')
        f = self.env.get(fname) if fname not in local else local[fname]
        if isinstance(f, FuncRef):
            return self.apply(f, args)
        raise Refuse(f'call of {fname}')

    def apply(self, f, args):
        params = [a.arg for a in f.node.args.args]
        if len(params) != len(args):
            raise Refuse(f'{f.node.name} takes {len(params)} arguments, given {len(args)}')
        body = [s for s in f.node.body if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant))]
        if len(body) != 1 or not isinstance(body[0], ast.Return):
            raise Refuse(f'function {f.node.name} is not a single return')
        local = dict(f.env or {})
        local.update(zip(params, args))
        return self.eval(body[0].value, local)


# --------------------------------------------------------------------------------------------------
# Printing in issy syntax
# --------------------------------------------------------------------------------------------------


class Printer:
    def __init__(self, sort, names):
        self.sort = sort        # 'int' | 'real'
        self.names = names      # GenSys variable name -> issy identifier

    def const(self, q):
        if self.sort == 'int':
            if q.denominator != 1:
                raise Refuse(f'non-integer constant {q} in an Int game')
            s = str(abs(q.numerator))
        else:
            d = q.denominator
            n2 = n5 = 0
            while d % 2 == 0:
                d //= 2; n2 += 1
            while d % 5 == 0:
                d //= 5; n5 += 1
            if d == 1:
                k = max(n2, n5)
                digits = abs(q.numerator) * (10 ** k) // q.denominator
                s = str(digits)
                if k == 0:
                    s += '.0'
                else:
                    s = s.rjust(k + 1, '0')
                    s = s[:-k] + '.' + s[-k:]
            else:
                s = f'({abs(q.numerator)}.0 / {q.denominator}.0)'
        return f'(- {s})' if q < 0 else s

    def var(self, t):
        _, name, kind = t
        n = self.names[name]
        return {'cur': n, 'next': n + "'", 'in': 'i_' + n}[kind]

    def g(self, t):
        """A ground term (inside [ ])."""
        k = t[0]
        if k == 'num':
            return self.const(t[1])
        if k == 'var':
            return self.var(t)
        if k == 'arith':
            return f'({self.g(t[2])} {t[1]} {self.g(t[3])})'
        if k == 'neg':
            return f'(- {self.g(t[1])})'
        if k == 'cmp':
            if t[1] == '!=':
                return f'(!({self.g(t[2])} = {self.g(t[3])}))'
            return f'({self.g(t[2])} {t[1]} {self.g(t[3])})'
        if k == 'and':
            return '(' + ' && '.join(self.g(x) for x in t[1]) + ')' if t[1] else 'true'
        if k == 'or':
            return '(' + ' || '.join(self.g(x) for x in t[1]) + ')' if t[1] else 'false'
        if k == 'not':
            return f'(!{self.g(t[1])})'
        if k == 'bool':
            return 'true' if t[1] else 'false'
        raise Refuse(f'term {t!r}')

    def atom(self, t):
        return f'[{self.g(t)}]'


def subst_kind(t, kind_of):
    """Rename the variable kinds of a term: kind_of maps (name, kind) -> kind."""
    if not is_term(t):
        return t
    if t[0] == 'var':
        return ('var', t[1], kind_of(t[1], t[2]))
    if t[0] in ('and', 'or'):
        return (t[0], [subst_kind(x, kind_of) for x in t[1]])
    return tuple(subst_kind(x, kind_of) if is_term(x) else x for x in t)


# --------------------------------------------------------------------------------------------------
# Objectives of the GenSys-LTL games whose `simple` variant is not applicable (exit 5): the LTL of the
# paper's Table II and of the file's header comment, with predicates in the files' own z3 syntax.
# A discrepancy between the two is resolved for the code's constants and recorded in the header.
# --------------------------------------------------------------------------------------------------

def elevator(n):
    preds = {'dom': f'And(x >= 1, x <= {n})'}
    for k in range(1, n + 1):
        preds[f'f{k}'] = f'x == {k}'
    ltl = 'G {dom} && G (' + ' && '.join(f'F {{f{k}}}' for k in range(1, n + 1)) + ')'
    note = (f'G(1 <= x <= {n}) && G(F x = 1 && ... && F x = {n}) (paper Table II, Simple-{n}).')
    return ltl, preds, note


SAFE5 = 'And(b1 <= C, b2 <= C, b3 <= C, b4 <= C, b5 <= C, b1 >= 0.0, b2 >= 0.0, b3 >= 0.0, b4 >= 0.0, b5 >= 0.0)'
GEN_LTL = {
    '8_cinderella-genltl.py': (
        'G F {p0} || (G F {p2} && !(G F {p0}) && !(G F {p1}))',
        {'p0': SAFE5, 'p1': 'b1 > C', 'p2': 'And(b1 <= C, b2 > C)'},
        "'GF p0 | (GF p2 & !GF p0 & !GF p1)' with p0 = safe, p1 = b1 > C, p2 = b1 <= C && b2 > C "
        '(header comment; paper Table II agrees).'),
    '10_repair-critical-genltl.py': (
        'G ({a3} -> F {a4}) && G ({a7} -> F {a8}) && G ({b3} -> F {b4}) && G ({b6} -> F {b7})',
        {'a3': 'pc1 == 3', 'a4': 'pc1 == 4', 'a7': 'pc1 == 7', 'a8': 'pc1 == 8',
         'b3': 'pc2 == 3', 'b4': 'pc2 == 4', 'b6': 'pc2 == 6', 'b7': 'pc2 == 7'},
        'G(pc1 = 3 -> F pc1 = 4) && G(pc1 = 7 -> F pc1 = 8) && G(pc2 = 3 -> F pc2 = 4) && '
        'G(pc2 = 6 -> F pc2 = 7) (header comment; paper Table II agrees).'),
    '11_elevator3.py': elevator(3),
    '12_elevator4.py': elevator(4),
    '13_elevator5.py': elevator(5),
    '14_elevator8.py': elevator(8),
    '15_elevator10.py': elevator(10),
    '17_watertank-liveness.py': (
        'G {dom} && G ({low} -> F {high})',
        {'dom': 'And(x >= 0.0, x < 0.7)', 'low': 'x < 0.1', 'high': 'x >= 0.4'},
        'G(0.0 <= x < 0.7) && G(x < 0.1 -> F x >= 0.4) (header comment; paper Table II agrees).'),
}
GEN_NOTES = {
    '12_elevator4.py': 'The header comment says G(1<=x<=3); Table II, init (1<=x<=4) and all but one '
                       'atom of the hand-made automaton say 4: 4 is used.',
    '13_elevator5.py': 'The header comment says G(1<=x<=3) and lists F up to 4; Table II, init (1<=x<=5) '
                       'and the hand-made automaton say 5: 5 is used.',
    '11_elevator3.py': 'Table II gives init x == 0 (unrealizable at once under G(1<=x<=3)); the code\'s '
                       'init 1 <= x <= 3 is used, since it is what GenSys-LTL solves.',
    '15_elevator10.py': 'Table II gives init 0 <= x <= 8; the code\'s init 1 <= x <= 10 is used.',
}

FIX_KIND = {'safety': ('G', 'Safety'), 'reachability': ('F', 'Reachability'),
            'buchi': ('G F', 'Buechi'), 'cobuchi': ('F G', 'CoBuechi')}


def spec_branches(tree):
    """Map each `spec_type == "<name>"` branch to its statement list."""
    out = {}

    def walk(stmts):
        for st in stmts:
            if isinstance(st, ast.If):
                t = st.test
                if (isinstance(t, ast.Compare) and isinstance(t.left, ast.Name) and t.left.id == 'spec_type'
                        and isinstance(t.comparators[0], ast.Constant)):
                    out.setdefault(t.comparators[0].value, st.body)
                walk(st.body)
                walk(st.orelse)
    walk(tree.body)
    return out


def calls_in(stmts):
    found = []
    for st in stmts:
        for n in ast.walk(st):
            if isinstance(n, ast.Call):
                found.append(n)
    return found


def fixpoint_call(stmts):
    for c in calls_in(stmts):
        name = ast.unparse(c.func)
        if name.endswith('fixedpoint') or name.endswith('fixedpoint_gensys') or name.endswith('fixedpoint_nonsigma'):
            return c
    return None


def convert(src_path, flavour, params, origin=None):
    text = open(src_path, encoding='utf-8').read()
    tree = ast.parse(text)
    base = os.path.basename(src_path)
    ev = Evaluator(text, tree, params)
    for k, v in params.items():
        ev.env[k] = v
    notes = []
    if flavour == 'ltl':
        game_type = ev.env.get('game_type')
        if game_type not in ('Int', 'Real'):
            raise Refuse(f'game_type {game_type!r}')
        br = spec_branches(tree)
        simple = br.get('simple')
        if simple is None:
            raise Refuse('no `simple` branch')
        call = fixpoint_call(simple)   # None where the branch only exits 5 (not applicable)
        if call is not None:
            kind = ast.unparse(call.func).replace('_fixedpoint_gensys', '')
            if kind not in FIX_KIND:
                raise Refuse(f'fixpoint {ast.unparse(call.func)}')
            # the simple branch's own local defs (guarantee) shadow module ones
            local = {st.name: FuncRef(st, None) for st in simple if isinstance(st, ast.FunctionDef)}
            mode = ev.eval(call.args[3], {})
            objective = ('simple', kind, call.args[2], local)
        else:
            if base not in GEN_LTL:
                raise Refuse('`simple` not applicable and no LTL objective recorded for this game')
            call = None
            for name in ('product-buchi', 'product-co-buchi', 'otf'):
                if name in br:
                    call = fixpoint_call(br[name])
                    if call is not None:
                        break
            if call is None:
                raise Refuse('no fixpoint call found')
            mode = ev.eval(call.args[3], {})
            objective = ('gen', base)
        moves_node, env_node, init_node = call.args[0], call.args[1], call.args[-1]
        sort = game_type.lower()
    else:
        call = fixpoint_call(tree.body)
        if call is None or ast.unparse(call.func) != 'safety_fixedpoint':
            raise Refuse('no safety_fixedpoint call')
        mode = ev.eval(call.args[3], {})
        moves_node, env_node, init_node = call.args[0], call.args[1], None
        objective = ('simple', 'safety', call.args[2], {})
        sort = 'real'
        notes.append('GenSys (FSE 2021) declares every variable Real (fixpoints.py: `Real(var)`), whatever '
                     'the game; kept.')
    if mode != 0:
        raise Refuse(f'mode {mode} (environment first) is not the EA mode the converter implements')

    moves = ev.eval(moves_node, {})
    if not isinstance(moves, list) or not all(isinstance(m, FuncRef) for m in moves):
        raise Refuse(f'controller moves {ast.unparse(moves_node)} are not a list of functions')
    env = ev.eval(env_node, {})
    if not isinstance(env, FuncRef):
        raise Refuse(f'environment {ast.unparse(env_node)} is not a function')
    params_env = [a.arg for a in env.node.args.args]
    svars = [p for p in params_env if '_' not in p]   # GenSys's own rule (co_varnames without '_')
    if len(params_env) != 2 * len(svars):
        raise Refuse(f'environment parameters {params_env} are not (s, s_)')
    names = {}
    for v in svars:
        n = v if v not in ISSY_KEYWORDS else v + '_v'
        names[v] = n
        if n != v:
            notes.append(f'variable {v} renamed {n} (an issy keyword)')
    cur = [('var', v, 'cur') for v in svars]
    nxt = [('var', v, 'next') for v in svars]
    inp = [('var', v, 'in') for v in svars]

    ctrl = ('or', [as_bool(ev.apply(m, cur + nxt)) for m in moves])
    envr = as_bool(ev.apply(env, cur + inp))
    if init_node is None:
        init = False
    else:
        iv = ev.eval(init_node, {})
        init = as_bool(ev.apply(iv, cur)) if isinstance(iv, FuncRef) else iv
        if init == ('bool', False):
            init = False
    pr = Printer(sort, names)

    if objective[0] == 'simple':
        _, kind, gnode, local = objective
        gf = local.get(ast.unparse(gnode)) or ev.eval(gnode, {})
        if not isinstance(gf, FuncRef):
            raise Refuse('guarantee is not a function')
        g = as_bool(ev.apply(gf, cur))
        op, _ = FIX_KIND[kind]
        ltl = f'{op} {pr.atom(g)}'
        obj_note = f'{kind} fixpoint of the `simple` variant: {op} guarantee.'
        oclass = {'safety': 'G', 'reachability': 'F', 'buchi': 'GF', 'cobuchi': 'FG'}[kind]
    else:
        ltl_t, preds, obj_note = GEN_LTL[objective[1]]
        atoms = {}
        for k, e in preds.items():
            node = ast.parse(e, mode='eval').body
            saved, ev.src = ev.src, e      # literals are read from the snippet's own text
            atoms[k] = pr.atom(as_bool(ev.eval(node, dict(zip(svars, cur)))))
            ev.src = saved
        ltl = ltl_t.format(**atoms)
        oclass = 'Gen'
        if objective[1] in GEN_NOTES:
            notes.append(GEN_NOTES[objective[1]])

    lines = []
    if origin is None:
        origin_lines = [
            f'Generated by gensys_to_issy.py from {base} ({"gensys-ltl @ 1c80c45f34a8" if flavour == "ltl" else "gensys main @ 4fbb2c1a1719"}),',
            'github.com/stanlysamuel/gensys (MIT licence, Copyright Stanly Samuel). Do not edit; regenerate.']
    else:
        origin_lines = [f'Generated by gensys_to_issy.py from {base} ({origin}). Do not edit; regenerate.']
    hdr = origin_lines + [
        'Modelling choices:',
        '- Turn order as GenSys mode 0 ("EA"): the controller (issy system) moves first, then the environment;',
        '  locations cturn (controller to move) and eturn (environment to move) alternate, and the objective is read',
        '  at every position, cturn and eturn alike, as GenSys reads its guarantee and its property automaton.',
        '- Controller deadlock loses: cturn -> lose (keep, colour 0) is always enabled, so a state with no',
        '  controller move can only go to the losing sink (GenSys: Exists over no move is false).',
        '- Environment moves: the environment picks inputs i_v with environment(x, i) and the system copies',
        "  them (x' = i).  issy refuses a game whose eturn may block, so a game whose environment can have no",
        '  move (a controller win in GenSys) is refused by issy rather than encoded.',
        f'- Domain: every variable {sort} (GenSys game_type{"" if flavour == "ltl" else " is always Real in FSE 2021 GenSys"}).',
    ]
    if init is False:
        hdr += ['- No initial region (init False in the code / no init in FSE 2021 GenSys): GenSys answers',
                '  REALIZABLE iff the winning region is non-empty, so the system picks the first state from start',
                '  (start -> cturn with true) and the objective is asserted from the next position (X phi).']
    else:
        hdr += ['- Initial region: GenSys checks init => winning region.  issy quantifies the first state of the game',
                '  universally and reads formula and game conjunctively, so init is put into the game: start -> cturn',
                '  on init and start -> ok (a winning sink) on !init, both keeping the state; init is also assumed',
                '  in the formula, which holds vacuously on the !init branch.  (An assume alone does not discharge',
                '  the game: a non-initial first state with no controller move would lose in lose.)']
    hdr += [f'- Objective ({oclass}): {obj_note}']
    for u in sorted(ev.uses):
        hdr.append(f'- {u}.')
    for n in notes:
        hdr.append(f'- {n}')
    lines += ['// ' + h for h in hdr]
    lines.append('')
    for v in svars:
        lines.append(f'state {sort} {names[v]}')
    for v in svars:
        lines.append(f'input {sort} i_{names[v]}')
    lines.append('')
    lines.append('formula {')
    if init is not False:
        lines.append(f'  assume {pr.atom(init)}')
        lines.append(f'  assert {ltl}')
    else:
        lines.append(f'  assert X ({ltl})')
    lines.append('}')
    lines.append('')
    keep = 'keep(' + ' '.join(names[v] for v in svars) + ')'
    copy = ('and', [envr] + [('cmp', '=', ('var', v, 'next'), ('var', v, 'in')) for v in svars])
    lines.append('game Safety from start {')
    lines.append('  loc start 1')
    if init is not False:
        lines.append('  loc ok 1')
    lines += ['  loc cturn 1', '  loc eturn 1', '  loc lose 0']
    if init is False:
        lines.append('  from start to cturn with true')
    else:
        lines.append(f'  from start to cturn with {pr.atom(init)} && {keep}')
        lines.append(f'  from start to ok with {pr.atom(("not", init))} && {keep}')
        lines.append(f'  from ok to ok with {keep}')
    lines.append(f'  from cturn to eturn with {pr.atom(ctrl)}')
    lines.append(f'  from cturn to lose with {keep}')
    lines.append(f'  from eturn to cturn with {pr.atom(copy)}')
    lines.append(f'  from lose to lose with {keep}')
    lines.append('}')
    return '\n'.join(lines) + '\n', {'class': oclass, 'sort': sort, 'init': 'exists' if init is False else 'given',
                                     'nvars': len(svars), 'nmoves': len(moves)}


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument('--flavour', choices=('ltl', 'fse'), required=True)
    ap.add_argument('--param', action='append', default=[], help='NAME=VALUE for a `NAME = sys.argv[k]`')
    ap.add_argument('--info', action='store_true', help='print class/sort/init to stdout')
    ap.add_argument('--origin', help='where the source comes from, for the header (default: the pinned gensys '
                                     'commit of the flavour)')
    ap.add_argument('src')
    ap.add_argument('out')
    a = ap.parse_args(argv)
    params = {}
    for p in a.param:
        k, v = p.split('=', 1)
        params[k] = v if k == 'mode' else Fraction(v)
    try:
        text, info = convert(a.src, a.flavour, params, a.origin)
    except Refuse as e:
        print(f'gensys_to_issy: {os.path.basename(a.src)}: refused: {e}', file=sys.stderr)
        return 3
    with open(a.out + '.tmp', 'w', encoding='utf-8') as f:
        f.write(text)
    os.replace(a.out + '.tmp', a.out)
    if a.info:
        print('\t'.join(f'{k}={v}' for k, v in info.items()))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
