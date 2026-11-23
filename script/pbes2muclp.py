#!/usr/bin/env python3
"""Translate a parameterised Boolean equation system in mCRL2's textual format into muCLP (.hes).

Input: the format mCRL2's txt2pbes reads and pbespp prints (sections sort, map, var, eqn, pbes, init; `%` comments).
Output: the same equation system in the muCLP syntax CoAR reads with `-p muclp`.

    python3 -I script/pbes2muclp.py IN.txt [-o OUT.hes] [--header FILE] [--int-reals]

What is preserved, and how (the contract the generated files are judged against):
  * the equations, in the input's order, each with its fixpoint sign (in both formats the first equation is the
    outermost), and the initial instance;
  * the data sorts: Real stays real; Int, Nat and Pos are int, and a quantifier over Nat or Pos gets the guard of its
    range (`n >= 0`, `n >= 1`) under the binder (in `forall` as a disjunct `n < 0 \\/ ...`, in `exists` as a conjunct);
    a struct sort becomes an SMT-LIB datatype declared at the head of the file, its constructors, projections and
    recognisers (`is_c`) the datatype's;
  * Bool is encoded as int 0/1, since muCLP has no Boolean parameter usable in formula position: a Bool parameter or
    a Bool quantified variable is an int ranging over {0, 1} (quantifiers are guarded to that range), a Bool term in a
    formula position is `t = 1`, and a Bool term in an argument position is written as an int when it is a variable,
    a constant or a negation of one (`1 - b`); any other Bool term there is case-split at the enclosing atom:
    `phi[e]` becomes `(e /\\ phi[1]) \\/ (!e /\\ phi[0])`, which is equivalent since exactly one case holds;
  * `if(c, a, b)`, `max`, `min` and `abs` are case-split the same way; a user-defined map with equations is inlined
    when it is a constant (`a = 4`), and case-split over its equations when every left-hand side is the map applied
    to distinct constructor patterns or variables and the patterns are disjoint (a map given otherwise is refused);
  * mCRL2's conversions between Pos, Nat and Int (`Int2Nat`, `Nat2Pos`, `Pos2Nat`, ...) and `succ` (`@succ_nat`)/`pred` are the
    identity and +1/-1 on int; `Int2Nat(e)` and `Int2Pos(e)` are read as `e`, which agrees with mCRL2 wherever they
    are defined (mCRL2 leaves them unspecified on a negative argument).
  * List(E) is the recursive datatype nil | cons(hd: E, tl: List(E)) (both are the finite lists over E): [..] and |>
    are its constructors, and #, ., ++, <|, head, tail, rhead, rtail and `in` are auxiliary least-fixpoint predicates
    defining their graphs, used as `phi[f(a)]` = `exists r. F(a, r) /\\ phi[r]`; each graph is total and functional on
    finite lists, so exactly one r exists and the same shape translates the negation (phi negated), which keeps every
    predicate positive.  Where mCRL2 leaves a value unspecified (head([]), l . i past the end) the graph gives the
    representative of the result sort, as for global variables;
  * Set(E) and FSet(E) over an enumerated E (Bool or a struct of constants c1..ck) are the datatype of k membership
    flags in {0, 1}, which is every subset of a finite E: literals, complement (!), union (+), intersection (*),
    difference (-), `in`, inclusion (<=, <) and equality are exact;
  * a user map whose equations are not a case table is its graph, an auxiliary least fixpoint with one disjunct per
    equation (patterns as equations, the condition, r = right-hand side), exact wherever the equations, read as
    rewrite rules, define a value (mCRL2's rewriter needs the same);
  * a quantifier over a sort whose muCLP values include ones no mCRL2 term denotes (Nat, Pos, Bool, and structs,
    lists and sets containing them) is guarded by the range of mCRL2's values (for datatypes an auxiliary
    predicate wf and its complement nwf, so the guard is positive in both quantifiers).
  * a constructor name a struct overloads (1394: sig(Nat) | sig(HEADER, CHECK) | ...), or two structs share, is one
    SMT-LIB constructor per variant, named by the constructor and its field sorts (sig_Nat, sig_HEADER_CHECK), and
    each application is resolved to the one variant its arity and argument sorts fit, as mCRL2's type checker does;
  * a set comprehension {x: E | phi} over an enumerated E is the set of flags (phi[c1], ..., phi[ck]), introduced like
    a set function's result; a map defined by comprehensions is used through its graph (one auxiliary predicate per
    map, so nested applications do not copy the comprehension's body);
  * a map with no equations is any function (mCRL2's data semantics is loose: every algebra satisfying the equations
    whose carriers the constructors generate): over a domain of enumerations (at most 64 argument tuples, nullary maps
    included) it is a table whose entries are parameters of every equation, the initial instance universally
    quantified over them, so the output holds iff the PBES holds for every interpretation of the map (over an infinite
    domain, see the arrays below);
  * a constant map whose definition must itself be case-split or introduced is replaced by its definition in the
    atom first (otherwise the split acts on the definition and leaves the atom unchanged);
  * an atom whose case splits take more than SPLIT_BUDGET steps or nest deeper than 64 is translated again with each
    split as a fresh value (`exists r. (\\/ c_i /\\ r = t_i) /\\ phi[r]`), which is linear in the splits.
  * a function as a value (a function-sorted parameter or variable, an update f[i -> v], an application of a
    function-valued term, a map named as a value) is an array of the .hes reader: D1 # .. # Dn -> E is the curried
    D1 ->> .. ->> Dn ->> E (Bool cells 0/1), f(a) is f[a], f[i -> v] is `store f i v`, a map named as a value is the
    array its catch-all equation defines, and f == g is pointwise at mCRL2's indices only (never array equality, which
    would also compare the cells at junk indices such as a negative Nat); a quantifier over a function sort is guarded
    on those cells.
  * Set(E) and FSet(E) over an E that is not an enumeration are the characteristic function E -> Bool, and Bag(E) and
    FBag(E) (any E) the multiplicity function E -> Nat, arrays like every function value (mCRL2's sets are all the
    subsets of E and its bags all the functions E -> Nat, both compared extensionally): `x in S` is S[x] = 1,
    count(x, B) is B[x], `x in B` is B[x] > 0; a literal is a `store` chain over `const 0` (a bag of several elements,
    which may be equal and then add, is defined pointwise instead); union, intersection, difference and complement
    of sets, sum (+), minimum (*) and truncated difference (-) of bags, Set2Bag, Bag2Set and comprehensions
    {x: E | t} are a fresh array r defined pointwise, `exists r. (forall x. r[x] = t) /\\ phi[r]` (the quantifier
    guarded by E's range, so r is unique at mCRL2's indices and nothing reads the others), the same shape in both
    polarities; S <= T and S < T are pointwise at mCRL2's indices.  A quantifier over FSet(E) or FBag(E) for an
    infinite E is refused (the array also holds the infinite sets); over a finite E it is exact;
  * lambda x1: D1, .., xn: Dn. t is the fresh array r with forall x. r[x1]..[xn] = t, as a map named as a value;
  * a map applied in the PBES that has no equations, or only equations on function-valued terms (VSSs_config(29,
    1)(0) = vss_info(..), which no other reading uses), and whose domain is infinite is a universally quantified
    array (D1 ->> .. ->> Dn ->> E, E itself an array when the map returns a function), a parameter of every equation
    like the table of a finite-domain map, its equations on function-valued terms premises of the initial instance
    (also for a table): the PBES holds iff it holds for every function satisfying them, mCRL2's loose reading.  A map
    an equation of which could not be read is not read as unconstrained;
  * `[] . i` (an element of the empty list, which mCRL2 leaves unspecified, printed after rewriting) is 0 at the
    integer or real sort its context wants, the representative as for `l . i` past the end;
  * an auxiliary predicate that a guard or an Intro puts under a negation or in the premise of `=>` is kept positive
    by translating that negation in negation normal form.
What is refused, with exit status 2 and a message naming it: a quantifier over FSet(E) or FBag(E) with E infinite,
functions over functions or containers (other than a map read as a quantified array), an update of a function of
several arguments, `whr`, a global variable of a sort with no representative, a conversion from an integer sort to
Real applied to anything but a literal, rounding (`floor`, `ceil`, `round`), a map whose equations this translator
cannot use and which is not unconstrained, a constant overloaded across sorts, and ordering (<) on lists.
--int-reals reads Real as int (as the 2019 hand translations of this directory did); off by default.
"""
import argparse
import re
import sys

KEYWORDS = {"sort", "cons", "map", "var", "eqn", "glob", "pbes", "init"}
MUCLP_RESERVED = {"int", "bool", "real", "tt", "ff", "true", "false", "and", "or", "not", "forall", "exists", "div",
                  "mod", "rem", "trem", "tdiv", "fdiv", "frem", "cdiv", "crem", "ediv", "erem", "where"}


class Refused(Exception):
    pass


CONTAINERS = ("List", "Set", "Bag", "FSet", "FBag")


# ---------------------------------------------------------------- lexer
TOKEN_RE = re.compile(r"""
    (?P<ws>\s+) | (?P<comment>%[^\n]*) |
    (?P<num>\d+) |
    (?P<id>@?[A-Za-z_][A-Za-z0-9_'@]*) |
    (?P<sym>->|=>|==|!=|<=|>=|&&|\|\||\|>|<\||\+\+|[<>+\-*/!(),:;=.#|\[\]{}?])
""", re.X)


def lex(text):
    toks, pos = [], 0
    while pos < len(text):
        m = TOKEN_RE.match(text, pos)
        if not m:
            raise Refused("cannot read the input at %r" % text[pos:pos + 30])
        pos = m.end()
        kind = m.lastgroup
        if kind in ("ws", "comment"):
            continue
        toks.append((kind, m.group(kind)))
    toks.append(("eof", ""))
    return toks


# ---------------------------------------------------------------- AST
# ('num', n) ('var', name) ('app', name, [args]) ('un', op, e) ('bin', op, a, b) ('q', 'forall'|'exists', [(x, sort)], e)


class Parser:
    def __init__(self, toks):
        self.toks, self.i = toks, 0
        self.saw_container = False   # a container sort or literal was read (the translator's cheap pre-checks)
        self.saw_set = False
        self.anon = {}

    def peek(self, k=0):
        return self.toks[self.i + k]

    def next(self):
        t = self.toks[self.i]
        self.i += 1
        return t

    def expect(self, v):
        t = self.next()
        if t[1] != v:
            raise Refused("expected %r, read %r (token %d)" % (v, t[1], self.i))
        return t

    def at(self, v):
        return self.peek()[1] == v and self.peek()[0] != "eof"

    def ident(self):
        t = self.next()
        if t[0] != "id":
            raise Refused("expected an identifier, read %r" % (t[1],))
        return t[1]

    # sorts: S | S1 # S2 -> S | struct ...
    def sort_expr(self):
        if self.at("struct"):
            # an anonymous structured sort (1394: List(struct pair(Nat, getbool: Bool))) is mCRL2's same sort
            # wherever the same structure is written, so it is named by its structure
            conss = self.struct()
            key = repr(conss)
            if key not in self.anon:
                self.anon[key] = ("@Struct%d" % (len(self.anon) + 1), conss)
            return self.anon[key][0]
        dom = [self.sort_atom()]
        while self.at("#"):
            self.next()
            dom.append(self.sort_atom())
        if self.at("->"):
            self.next()
            cod = self.sort_expr()
            return ("fun", dom, cod)
        if len(dom) != 1:
            raise Refused("a product sort outside a function sort")
        return dom[0]

    def sort_atom(self):
        # a container sort is read, and refused only where the translation needs it (Translator.norm): mCRL2
        # declares maps and variables over lists and sets that a PBES often never applies
        if self.peek()[1] in CONTAINERS and self.peek(1)[1] == "(":
            self.saw_container = True
            c = self.next()[1]
            self.saw_set = self.saw_set or c != "List"
            self.expect("(")
            inner = self.sort_expr()
            self.expect(")")
            return ("container", c, inner)
        if self.at("("):
            self.next()
            s = self.sort_expr()
            self.expect(")")
            return s
        return self.ident()

    def struct(self):
        self.expect("struct")
        conss = []
        while True:
            c = self.ident()
            fields = []
            if self.at("("):
                self.next()
                k = 0
                while True:
                    if self.peek(1)[1] == ":":
                        f = self.ident()
                        self.expect(":")
                    else:
                        f = None
                    fields.append((f, self.sort_expr()))
                    k += 1
                    if self.at(","):
                        self.next()
                        continue
                    break
                self.expect(")")
            rec = None
            if self.at("?"):
                self.next()
                rec = self.ident()
            conss.append((c, fields, rec))
            if self.at("|"):
                self.next()
                continue
            return conss

    def binders(self):
        out = []
        while True:
            names = [self.ident()]
            while self.at(","):
                self.next()
                names.append(self.ident())
            self.expect(":")
            s = self.sort_expr()
            out += [(n, s) for n in names]
            if self.at(","):
                self.next()
                continue
            return out

    # expressions (data and predicate formulae share one grammar)
    def expr(self):
        if self.at("forall") or self.at("exists"):
            q = self.next()[1]
            bs = self.binders()
            self.expect(".")
            return ("q", q, bs, self.expr())
        if self.at("lambda"):
            # lambda x1: D1, .., xn: Dn. t, a function value; it binds as far to the right as a quantifier does
            self.next()
            bs = self.binders()
            self.expect(".")
            return ("lambda", bs, self.expr())
        a = self.imp()
        if self.at("whr"):
            raise Refused("whr")
        return a

    def imp(self):
        a = self.disj()
        if self.at("=>"):
            self.next()
            return ("bin", "=>", a, self.imp_or_q())
        return a

    def imp_or_q(self):
        if self.at("forall") or self.at("exists"):
            return self.expr()
        return self.imp()

    def disj(self):
        a = self.conj()
        if self.at("||"):
            self.next()
            return ("bin", "||", a, self.disj_or_q())
        return a

    def disj_or_q(self):
        if self.at("forall") or self.at("exists"):
            return self.expr()
        return self.disj()

    def conj(self):
        a = self.eq()
        if self.at("&&"):
            self.next()
            nxt = self.expr() if (self.at("forall") or self.at("exists")) else self.conj()
            return ("bin", "&&", a, nxt)
        return a

    def eq(self):
        a = self.rel()
        while self.at("==") or self.at("!="):
            op = self.next()[1]
            a = ("bin", op, a, self.rel())
        return a

    def rel(self):
        a = self.cons_l()
        while self.peek()[1] in ("<", "<=", ">", ">=") or self.at("in"):
            op = self.next()[1]
            a = ("bin", op, a, self.cons_l())
        return a

    # mCRL2's precedences below the relations: |> (right), <| (left), ++ (left), + - (left), * / div mod (left),
    # . (left), then the prefix operators ! - #
    def cons_l(self):
        a = self.snoc_l()
        if self.at("|>"):
            self.next()
            return ("bin", "|>", a, self.cons_l())
        return a

    def snoc_l(self):
        a = self.concat_l()
        while self.at("<|"):
            self.next()
            a = ("bin", "<|", a, self.concat_l())
        return a

    def concat_l(self):
        a = self.add()
        while self.at("++"):
            self.next()
            a = ("bin", "++", a, self.add())
        return a

    def add(self):
        a = self.mul()
        while self.peek()[1] in ("+", "-"):
            op = self.next()[1]
            a = ("bin", op, a, self.mul())
        return a

    def mul(self):
        a = self.elem()
        while self.peek()[1] in ("*", "/", "div", "mod"):
            op = self.next()[1]
            a = ("bin", op, a, self.elem())
        return a

    def elem(self):
        a = self.unary()
        while self.at("."):
            self.next()
            a = ("bin", ".", a, self.unary())
        return a

    def unary(self):
        if self.at("!"):
            self.next()
            return ("un", "!", self.unary())
        if self.at("-"):
            self.next()
            return ("un", "-", self.unary())
        if self.at("#"):
            self.next()
            return ("un", "#", self.unary())
        if self.at("forall") or self.at("exists") or self.at("lambda"):
            return self.expr()
        return self.app()

    def app(self):
        t = self.next()
        if t[0] == "num":
            return ("num", int(t[1]))
        if t[1] == "(":
            e = self.expr()
            self.expect(")")
            if not (self.at("[") or self.at("(")):
                return e
            # a parenthesised function-valued term updated or applied ((lambda x: D. t)[i -> v], (f[i -> v])(j))
            return self.postfix(e)
        if t[1] == "[" or t[1] == "{":
            self.saw_container = True
            self.saw_set = self.saw_set or t[1] == "{"
            close = "]" if t[1] == "[" else "}"
            elems = []
            if close == "}" and self.peek()[0] == "id" and self.peek(1)[1] == ":":
                # a set comprehension { x: S | phi }, or a bag literal { e: n, ... }
                start = self.i
                x = self.next()[1]
                self.next()
                try:
                    srt = self.sort_expr()
                except Refused:
                    srt = None
                if srt is not None and self.at("|"):
                    self.next()
                    body = self.expr()
                    self.expect("}")
                    return ("setcomp", x, srt, body)
                self.i = start
            if close == "}" and self.at(":") and self.peek(1)[1] == "}":
                # {:}, the empty bag
                self.next()
                self.next()
                return ("bag", [])
            bag = False
            if not self.at(close):
                while True:
                    elems.append(self.expr())
                    if close == "}" and self.at(":") and (len(elems) == 1 or bag):
                        # a bag literal {e1: n1, .., ek: nk}: elements and their counts, kept as one flat list
                        bag = True
                        self.next()
                        elems.append(self.expr())
                        if self.at(","):
                            self.next()
                            continue
                        self.expect("}")
                        return ("bag", elems)
                    if self.at(":") or self.at("|"):
                        raise Refused("a bag literal or a set comprehension")
                    if self.at(","):
                        self.next()
                        continue
                    break
            self.expect(close)
            return ("list" if close == "]" else "set", elems)
        if t[0] != "id":
            raise Refused("unexpected %r" % (t[1],))
        name = t[1]
        if self.at("("):
            self.next()
            args = [self.expr()]
            while self.at(","):
                self.next()
                args.append(self.expr())
            self.expect(")")
            if name == "val":
                return args[0]
            e = ("app", name, args)
        else:
            e = ("var", name)
        return self.postfix(e)

    def postfix(self, e):
        # a function-valued term: update f[i -> v], and application of an update or an application (f(a)(b))
        while self.at("[") or self.at("("):
            if self.at("["):
                self.next()
                i = self.expr()
                self.expect("->")
                v = self.expr()
                self.expect("]")
                e = ("upd", e, i, v)
            else:
                self.next()
                args = [self.expr()]
                while self.at(","):
                    self.next()
                    args.append(self.expr())
                self.expect(")")
                e = ("apply", e, args)
        return e


def parse_spec(text):
    p = Parser(lex(text))
    spec = {"sorts": {}, "structs": {}, "maps": {}, "eqns": [], "vars": {}, "eqs": [], "init": None, "opaque": [],
            "cons": {}, "glob": {}, "skipped_eqns": 0, "skipped_heads": set()}
    sec = None
    # a `var` section declares the variables of the `eqn` section after it; pbespp prints one per equation group and
    # reuses names with other sorts in the next (commprot: d1 is List(CFsp) in one group and UDPsp in the next), so
    # every equation keeps the declarations in force where it stands
    scope = {}
    while p.peek()[0] != "eof":
        if p.peek()[0] == "id" and p.peek()[1] in KEYWORDS:
            sec = p.next()[1]
            if sec == "var":
                scope = {}
            continue
        if sec == "sort":
            names = [p.ident()]
            while p.at(","):
                p.next()
                names.append(p.ident())
            if p.at("="):
                p.next()
                if p.at("struct"):
                    conss = p.struct()
                    for n in names:
                        spec["structs"][n] = conss
                else:
                    s = p.sort_expr()
                    for n in names:
                        spec["sorts"][n] = s
            else:
                spec["opaque"] += names
            p.expect(";")
        elif sec in ("map", "var", "glob"):
            names = [p.ident()]
            while p.at(","):
                p.next()
                names.append(p.ident())
            p.expect(":")
            s = p.sort_expr()
            p.expect(";")
            for n in names:
                if sec == "var":
                    spec["vars"][n] = s
                    scope[n] = s
                elif sec == "glob":
                    spec["glob"][n] = s
                else:
                    spec["maps"].setdefault(n, []).append(s)
        elif sec == "cons":
            # a constructor of a sort declared without a definition (lpsparunfold writes these): only constants,
            # which make the sort an enumeration
            names = [p.ident()]
            while p.at(","):
                p.next()
                names.append(p.ident())
            p.expect(":")
            s = p.sort_expr()
            p.expect(";")
            if not isinstance(s, str):
                raise Refused("a constructor with arguments in a 'cons' section")
            for n in names:
                spec["cons"].setdefault(s, []).append(n)
        elif sec == "eqn":
            # An equation this reader cannot parse (lists, sets, lambdas) is skipped, not refused: mCRL2's equations
            # are equalities that hold, so the translation may use any subset of them, and a map whose usable
            # equations do not determine it is refused where it is applied (map_cases).
            start = p.i
            try:
                lhs = p.expr()
                cond = None
                if p.at("->"):
                    p.next()
                    cond, lhs = lhs, p.expr()
                p.expect("=")
                rhs = p.expr()
                p.expect(";")
                spec["eqns"].append((cond, lhs, rhs, dict(scope)))
            except Refused:
                p.i = start
                lhs_side = True
                while p.peek()[0] != "eof" and p.peek()[1] != ";":
                    t = p.next()
                    if t[1] == "=":
                        lhs_side = False
                    elif lhs_side and t[0] == "id":
                        # every name before the equation's `=` may be the map it defines: a map named here is not
                        # read as having no equations (Translator.tabulate_uninterpreted)
                        spec["skipped_heads"].add(t[1])
                p.expect(";")
                spec["skipped_eqns"] += 1
        elif sec == "pbes":
            fix = p.ident()
            if fix not in ("mu", "nu"):
                raise Refused("expected mu or nu, read %r" % fix)
            name = p.ident()
            params = []
            if p.at("("):
                p.next()
                params = p.binders()
                p.expect(")")
            p.expect("=")
            body = p.expr()
            p.expect(";")
            spec["eqs"].append((fix, name, params, body))
        elif sec == "init":
            e = p.expr()
            p.expect(";")
            spec["init"] = e
        else:
            raise Refused("text outside a section: %r" % (p.peek()[1],))
    if spec["init"] is None or not spec["eqs"]:
        raise Refused("no pbes or no init section")
    for (name, conss) in p.anon.values():
        spec["structs"][name] = conss
    spec["has_containers"] = p.saw_container
    spec["has_sets"] = p.saw_set
    for srt, cs in spec["cons"].items():
        if srt not in spec["opaque"] or srt in spec["structs"]:
            raise Refused("constructors of %s outside a declared sort" % srt)
        spec["structs"][srt] = [(c, [], None) for c in cs]
    for srt in spec["opaque"]:
        if srt not in spec["structs"]:
            raise Refused("sort %s declared without a definition or constructors" % srt)
    return spec


# ---------------------------------------------------------------- translation
NUMERIC = ("Pos", "Nat", "Int", "Real")
CONV = {"Pos2Nat": "Nat", "Pos2Int": "Int", "Nat2Int": "Int", "Int2Nat": "Nat", "Int2Pos": "Pos", "Nat2Pos": "Pos"}
TOREAL = ("Pos2Real", "Nat2Real", "Int2Real")
# mCRL2 202607.0's pbespp prints the successor on Nat it uses internally as `@succ_nat`; it is n + 1, as `succ` is
SUCC = ("succ", "@succ_nat")
LISTFUNS = ("head", "tail", "rhead", "rtail")
# mCRL2's functions on bags (bag.spec): count(e, B), and the conversions between sets and bags
BAGFUNS = ("count", "Set2Bag", "Bag2Set")
BUILTINS = ("if", "max", "min", "abs", "succ", "pred") + LISTFUNS + tuple(CONV) + TOREAL


class Lift(Exception):
    """A subterm a muCLP term cannot spell: the enclosing atom is case-split over `cases`, a list of
    (condition AST, replacement AST) whose conditions are exhaustive and pairwise exclusive."""

    def __init__(self, node, cases):
        self.node, self.cases = node, cases


class DepthExceeded(Exception):
    pass


# The case splits of one atom multiply: othello's atoms apply case functions whose splits nest into 2^17 branches and
# 70-115 MB outputs.  An atom whose splits take more than SPLIT_BUDGET steps is translated linearly instead
# (Translator.atom), like one nested deeper than 64.  The largest atom any earlier accepted PBES needs takes 65,535
# steps (Lann's ring, 2^16 leaves), so every such atom is still translated as before.
SPLIT_BUDGET = 100000

# In the linear translation a case split on an enumeration variable (map_cases' "subst" cases: the variable is replaced
# by each constructor throughout the atom, which keeps other applications on the same variable resolved) still
# copies the rest of the atom once per constructor.  flexray's predicate applications apply 36-way case functions to
# three such variables some 60 times, so the copies multiply to 36^3 and each copy lifts the remaining applications:
# one atom took over 900,000 linear steps without finishing (measured, one run of 1,400 s).  An atom whose linear
# translation takes more than LINEAR_BUDGET steps is translated again with those splits as fresh values as well
# (`exists r. (\\/ x = c_i /\\ r = f(c_i, ..)) /\\ phi[r]`), which is linear in the number of applications.
LINEAR_BUDGET = 50000
# An atom whose copies (the product of the constructor counts of its split enumeration variables) times its
# applications on those variables exceeds SUBST_PREDICT takes the third translation at once, without the first two
# attempts.  flexray's atoms that need it reach 264,000 to 221,184,000, while MERC's 1394, which the first
# translation handles within its budget, reaches 60,333; no atom of a text the earlier translations handle reaches
# this value (measured on the six sets: their outputs are unchanged).
SUBST_PREDICT = 200000


class LinearExceeded(Exception):
    pass


class Intro(Exception):
    """A subterm a muCLP term cannot spell but a total, functional relation defines: the enclosing atom phi[e] becomes
    `exists r. C(r) /\\ phi[r]`, where `constraint` C holds of exactly one r (the value of e).  Since exactly one r
    satisfies C, the same shape is also the negation's translation with phi negated, so C always occurs positively."""

    def __init__(self, node, var, sort, constraint):
        self.node, self.var, self.sort, self.constraint = node, var, sort, constraint


class ConstExpand(Exception):
    """A constant map (`FD = normalise(...)`) whose definition has a subterm the enclosing atom must lift: the atom
    is translated again with the constant replaced by its definition, so that the lifted subterm is one the atom
    contains (lifting it from the definition alone would leave the atom unchanged and repeat forever)."""

    def __init__(self, name):
        self.name = name


class Translator:
    def __init__(self, spec, int_reals=False):
        self.spec, self.int_reals = spec, int_reals
        self.has_containers = spec.get("has_containers", False)
        self.has_sets = spec.get("has_sets", False)
        self.funsorts = {}    # function sort name ("D->E") -> (domain sorts, codomain sort), as arrays (funsort)
        self.containers = {}  # normalised container sort name ("List(D)") -> (kind, element sort)
        # the function sorts that stand for a set (D -> Bool) or a bag (D -> Nat) over a sort that is not an
        # enumeration (container), so that the set and bag operations apply to their values
        self.arrsets, self.arrbags = set(), set()
        self.aux = {}         # auxiliary predicate -> (parameter list text, body text); an entry is reserved first
        self.aux_sig = {}     # auxiliary predicate -> parameter sorts, for its applications
        self.guard_memo = {}
        self.intros = 0
        self.case_plans = {}  # (map, declared sort) -> how map_cases uses its equations (case_plan)
        self.splits = 0     # atom_split steps of the atom being translated (SPLIT_BUDGET)
        self.lin_splits = 0  # its steps in the linear translation (LINEAR_BUDGET)
        self.sort_memo, self.term_memo, self.atom_nest = {}, {}, 0   # see sort_of
        self.fresh = 0
        self.preds = {name: params for (_, name, params, _) in spec["eqs"]}
        self.cons = {}      # constructor -> (struct, fields)
        self.sels = {}      # projection -> (struct, field sort)
        self.recs = {}      # recogniser -> (struct, constructor)
        # mCRL2 lets one struct overload a constructor name over different fields (1394: sig(Nat) | sig(HEADER,
        # CHECK) | ...), and two structs share one; an SMT-LIB datatype cannot, so each variant gets its own name
        # (the constructor's name followed by its field sorts) and every application is resolved to its variant by
        # its arity and argument sorts, as mCRL2's type checker resolves it (resolve_overloads)
        self.glob_bad = {}
        self.ovl = self.rename_overloads()
        self.sel_ovl = self.rename_shared_projections()
        for s, conss in spec["structs"].items():
            for (c, fields, rec) in conss:
                self.cons[c] = (s, fields)
                for (f, fs) in fields:
                    if f:
                        self.sels[f] = (s, fs)
                if rec:
                    self.recs[rec] = (s, c)
        # Equations are kept per map name and checked only when the PBES applies the map: mCRL2 writes the
        # equations of every map it generates, also of maps the PBES no longer mentions.
        self.consts, self.funs = {}, {}
        self.fv_eqns = {}     # map -> its equations on function-valued terms f(a)(b) = t (tabulate_uninterpreted)
        self.foralls = {}     # map -> the parameter that holds it as a universally quantified array
        self.builtin_eqns = 0
        for (cond, lhs, rhs, evars) in spec["eqns"]:
            if lhs[0] == "var" and lhs[1] in spec["maps"] and cond is None:
                self.consts[lhs[1]] = rhs
            elif lhs[0] == "app" and lhs[1] in spec["maps"]:
                self.funs.setdefault(lhs[1], []).append((cond, lhs[2], rhs, evars))
            elif lhs[0] in ("apply", "upd"):
                # an equation on a function-valued term (empty_board(i)(j) = .., a curried map) states a fact of a
                # map's value; it was unparsable before function application was read and is skipped as it was then,
                # but kept for a map that is otherwise read as unconstrained (tabulate_uninterpreted), whose
                # equations become premises
                spec["skipped_eqns"] += 1
                h = lhs
                while h[0] == "apply":
                    h = h[1]
                if h[0] == "app" and h[1] in spec["maps"] and lhs[0] == "apply":
                    self.fv_eqns.setdefault(h[1], []).append((cond, lhs, rhs, evars))
                else:
                    spec["skipped_heads"].add(h[1] if h[0] in ("app", "var") else "")
            elif lhs[0] == "app" and lhs[1] in BUILTINS or lhs[0] in ("un", "bin"):
                # an equation on a built-in function (flexray: if(a, false, true) = !a) is one more rewrite rule for
                # mCRL2; the translation reads the built-in by its standard meaning, which these equations state
                # facts of, so they are not needed
                self.builtin_eqns += 1
            else:
                raise Refused("an equation whose left-hand side is not a declared map: %s" % show(lhs))
        for n in spec["maps"]:
            if n not in self.consts and n not in self.funs:
                self.funs[n] = []
        if self.ovl or self.sel_ovl:
            self.resolve_overloads()
        self.tables = {}
        self.tabulate_uninterpreted()
        self.names = {}
        self.used = set()
        self.used_structs = set()   # the struct sorts the output mentions; only these are declared
        self.glob_bad = {}
        if spec["glob"]:
            self.subst_globals()

    # -- overloaded constructors
    def rename_overloads(self):
        """Give every variant of an overloaded constructor name its own name in spec["structs"]; return the map from
        the overloaded name to its variants [(variant name, struct, fields)].  A name that is not overloaded keeps its
        name, so a PBES without overloading is translated exactly as before."""
        where = {}
        for s, conss in self.spec["structs"].items():
            for (c, fields, _) in conss:
                where.setdefault(c, []).append((s, fields))
        over = {c for c, ws in where.items() if len(ws) > 1}
        if not over:
            return {}
        ovl = {}
        for s, conss in list(self.spec["structs"].items()):
            new = []
            for (c, fields, rec) in conss:
                if c in over:
                    key = "@".join([c] + [show_sort(fs) for (_, fs) in fields])
                    if sum(1 for (_, f2) in where[c] if [x for (_, x) in f2] == [x for (_, x) in fields]) > 1:
                        key = "@".join([c, s] + [show_sort(fs) for (_, fs) in fields])
                    ovl.setdefault(c, []).append((key, s, fields))
                    c = key
                new.append((c, fields, rec))
            self.spec["structs"][s] = new
        return ovl

    def rename_shared_projections(self):
        """A projection or recognizer name several structs declare (bke: value of SymmetricKey and of AsymmetricKey's
        hash, and of Nonce; flexray: the recognizer isHeader of Signal and of Symbol) gets one name per struct, since a datatype's selector names are global in SMT-LIB and in the .hes
        reader: the first struct to declare it keeps it, each later one gets `value@AsymmetricKey`; each
        application is resolved by its argument's sort (resolve_ovl).  Returns the map from the shared name to
        [(name, struct)].  The first struct keeping the name leaves a PBES that uses only that struct's projection
        (quoridor: Position's col and row, which FPosition declares as well) translated as before."""
        where = {}
        for s, conss in self.spec["structs"].items():
            for (c, fields, rec) in conss:
                for (f, _) in fields:
                    if f and s not in where.setdefault(f, []):
                        where[f].append(s)
                # a recognizer too (flexray: isHeader of Signal's FIRST_HEADER_BIT and of Symbol's FRAME_HEADER)
                if rec and s not in where.setdefault(rec, []):
                    where[rec].append(s)
        shared = {f for f, ss in where.items() if len(ss) > 1}
        if not shared:
            return {}
        out = {}
        for s, conss in list(self.spec["structs"].items()):
            new = []
            for (c, fields, rec) in conss:
                if rec in shared:
                    nr = rec if s == where[rec][0] else "%s@%s" % (rec, s)
                    if (nr, s) not in out.setdefault(rec, []):
                        out[rec].append((nr, s))
                    rec = nr
                fl = []
                for (f, fs) in fields:
                    if f in shared:
                        nf = f if s == where[f][0] else "%s@%s" % (f, s)
                        if (nf, s) not in out.setdefault(f, []):
                            out[f].append((nf, s))
                        f = nf
                    fl.append((f, fs))
                new.append((c, fl, rec))
            self.spec["structs"][s] = new
        return out

    def resolve_ovl(self, e, env):
        """e with every application of an overloaded constructor replaced by its variant: the one variant whose arity
        and field sorts fit the arguments (mCRL2 accepts a specification only where this is unique).  A constant
        overloaded across sorts has no arguments to decide by and is refused."""
        k = e[0]
        if k == "var":
            if e[1] in self.ovl and e[1] not in env:
                cs = [v for v in self.ovl[e[1]] if not v[2]]
                if len(cs) != 1:
                    raise Refused("the overloaded constant %s" % e[1])
                return ("var", cs[0][0])
            return e
        if k == "num":
            return e
        if k == "un":
            return ("un", e[1], self.resolve_ovl(e[2], env))
        if k == "bin":
            return ("bin", e[1], self.resolve_ovl(e[2], env), self.resolve_ovl(e[3], env))
        if k in ("list", "set", "bag"):
            return (k, [self.resolve_ovl(a, env) for a in e[1]])
        if k == "lambda":
            return ("lambda", e[1], self.resolve_ovl(e[2], dict(env, **{x: srt for (x, srt) in e[1]})))
        if k == "q":
            env2 = dict(env)
            env2.update({x: srt for (x, srt) in e[2]})
            return ("q", e[1], e[2], self.resolve_ovl(e[3], env2))
        if k == "app":
            args = [self.resolve_ovl(a, env) for a in e[2]]
            f = e[1]
            if f in self.sel_ovl and len(args) == 1 and f not in env:
                sa = self.sort_of(args[0], env)
                fits = [nf for (nf, st) in self.sel_ovl[f] if st == sa]
                if len(fits) != 1:
                    raise Refused("projection %s: %d of its structs fit %s" % (f, len(fits), show(e)))
                return ("app", fits[0], args)
            if f in self.ovl:
                fits = []
                for (key, _, fields) in self.ovl[f]:
                    if len(fields) != len(args):
                        continue
                    ok = True
                    for a, (_, fs) in zip(args, fields):
                        sa, nd = self.sort_of(a, env), self.norm(fs)
                        if not (sa == nd or (sa == "Num" and nd in NUMERIC) or self.fits_unknown(sa, nd) or
                                (sa in NUMERIC and nd in NUMERIC and sa != "Real" and nd != "Real")):
                            ok = False
                    if ok:
                        fits.append(key)
                if len(fits) != 1:
                    raise Refused("constructor %s: %d of its variants fit %s" % (f, len(fits), show(e)))
                f = fits[0]
            return ("app", f, args)
        if k == "setcomp":
            return ("setcomp", e[1], e[2], self.resolve_ovl(e[3], dict(env, **{e[1]: e[2]})))
        if k == "upd":
            return ("upd", self.resolve_ovl(e[1], env), self.resolve_ovl(e[2], env), self.resolve_ovl(e[3], env))
        if k == "apply":
            return ("apply", self.resolve_ovl(e[1], env), [self.resolve_ovl(a, env) for a in e[2]])
        raise Refused("expression %r" % (e,))

    def resolve_overloads(self):
        sp = self.spec
        g = dict(sp["glob"])    # global variables are variables of their declared sorts here
        sp["eqs"] = [(fx, nm, ps, self.resolve_ovl(b, dict(g, **{x: srt for (x, srt) in ps})))
                     for (fx, nm, ps, b) in sp["eqs"]]
        sp["init"] = self.resolve_ovl(sp["init"], g)
        self.consts = {n: self.resolve_ovl(r, {}) for n, r in self.consts.items()}
        self.funs = {n: [(None if c is None else self.resolve_ovl(c, vs), [self.resolve_ovl(p, vs) for p in ps],
                          self.resolve_ovl(r, vs), vs) for (c, ps, r, vs) in eqs] for n, eqs in self.funs.items()}

    # -- maps without equations
    def tabulate_uninterpreted(self):
        """A map with no equations is unconstrained: mCRL2's data semantics is loose (a data specification denotes
        every algebra that satisfies its equations and whose carriers are generated by the constructors), so such a
        map is any function, and the PBES holds when it holds for every choice.  Over a domain of enumerations (Bool,
        structs of constants; nullary included) a function is a finite table: each entry becomes a parameter of every
        equation, passed on unchanged by every predicate application, each application f(a) the case split
        if(a == c1, T1, if(a == c2, T2, ...)), and the initial instance is universally quantified over the entries
        (guarded to the codomain's values like any quantifier).  A PBES whose answer differs between tables is
        answered `false` here (not true for every table), which is mCRL2's reading of truth as holding in every
        model.  Maps over an infinite or larger domain stay refused where applied."""
        used = set()
        for (_, _, ps, b) in self.spec["eqs"]:
            used.update(free_vars(b, frozenset(x for x, _ in ps)))
        used.update(free_vars(self.spec["init"]))
        for (_, _, ps, b) in self.spec["eqs"]:
            for e in app_names(b):
                used.add(e)
        used.update(app_names(self.spec["init"]))
        cand = [f for f in self.spec["maps"] if f in used and f not in self.consts and not self.funs.get(f)]
        if not cand:
            return
        entries = []
        for f in cand:
            if len(self.spec["maps"][f]) != 1:
                continue
            sg = self.spec["maps"][f][0]
            dom, cod = (sg[1], sg[2]) if isinstance(sg, tuple) and sg[0] == "fun" else ([], sg)
            try:
                doms = [self.norm(d) for d in dom]
                cod = self.norm(cod)
            except Refused:
                continue
            if cod in self.containers or any(self.ctors_of(d) is None for d in doms):
                continue
            if f in self.spec["skipped_heads"] or self.finite_only(sg[2] if dom else sg):
                continue
            tuples = [()]
            for d in doms:
                tuples = [t + (c,) for t in tuples for c in self.ctors_of(d)]
            if len(tuples) > 64:
                continue
            names = ["tbl@%s@%d" % (f, i) for i in range(len(tuples))]
            self.tables[f] = (doms, tuples, names, cod)
            entries += [(n, cod) for n in names]
        # A map over an infinite or larger domain is a universally quantified array (the curried D1 ->> .. ->> Dn
        # ->> E, E itself an array when the map returns a function), a parameter of every equation like a table's
        # entries; its equations on function-valued terms (VSSs_config(29, 1)(0) = vss_info(..)), which no other
        # reading uses, are premises of the initial instance.  That is the loose reading exactly: the PBES holds iff
        # it holds for every function satisfying the map's equations.  A map some of whose equations could not be
        # read is not taken (a dropped equation would make it less constrained than it is), nor one whose values or
        # arguments are finite sets or bags over an infinite sort (the array would range over the infinite ones too).
        for f in cand:
            if f in self.tables or len(self.spec["maps"][f]) != 1 or f in self.spec["skipped_heads"]:
                continue
            sg = self.spec["maps"][f][0]
            if not (isinstance(sg, tuple) and sg[0] == "fun"):
                continue
            try:
                doms = [self.norm(d) for d in sg[1]]
                cod = self.norm(sg[2])
            except Refused:
                continue
            if any(d in self.funsorts or d in self.containers for d in doms) or cod in self.containers:
                continue
            if any(self.finite_only(x) for x in list(sg[1]) + [sg[2]]):
                continue
            name = "%s->%s" % ("#".join(doms), cod)
            self.funsorts[name] = (doms, cod)
            self.foralls[f] = "fun@" + f
            entries.append(("fun@" + f, name))
        if not entries:
            return
        extra = [("var", n) for n, _ in entries]

        def rw(e):
            k = e[0]
            if k == "var" and e[1] in self.preds:
                return ("app", e[1], extra) if extra else e
            if k == "var" and e[1] in self.tables and not self.tables[e[1]][0]:
                return ("var", self.tables[e[1]][2][0])
            if k == "app":
                args = [rw(a) for a in e[2]]
                if e[1] in self.preds:
                    return ("app", e[1], args + extra)
                if e[1] in self.foralls:
                    return ("app", self.foralls[e[1]], args)
                if e[1] in self.tables:
                    doms, tuples, names, _ = self.tables[e[1]]
                    out = ("var", names[-1])
                    for t, n in reversed(list(zip(tuples[:-1], names[:-1]))):
                        c = None
                        for a, ci in zip(args, t):
                            eq_ = ("bin", "==", a, ("var", ci))
                            c = eq_ if c is None else ("bin", "&&", c, eq_)
                        out = ("app", "if", [c, ("var", n), out])
                    return out
                return ("app", e[1], args)
            if k == "un":
                return ("un", e[1], rw(e[2]))
            if k == "bin":
                return ("bin", e[1], rw(e[2]), rw(e[3]))
            if k in ("list", "set", "bag"):
                return (k, [rw(a) for a in e[1]])
            if k == "q":
                return ("q", e[1], e[2], rw(e[3]))
            if k == "lambda":
                return ("lambda", e[1], rw(e[2]))
            if k == "setcomp":
                return ("setcomp", e[1], e[2], rw(e[3]))
            if k == "upd":
                return ("upd", rw(e[1]), rw(e[2]), rw(e[3]))
            if k == "apply":
                return ("apply", rw(e[1]), [rw(a) for a in e[2]])
            return e
        self.spec["eqs"] = [(fx, nm, ps + entries, rw(b)) for (fx, nm, ps, b) in self.spec["eqs"]]
        self.preds = {name: params for (_, name, params, _) in self.spec["eqs"]}
        init = rw(self.spec["init"])
        prem = None
        for f in list(self.tables) + list(self.foralls):
            for (cond, lhs, rhs, evars) in self.fv_eqns.get(f, []):
                p = ("bin", "==", rw(lhs), rw(rhs))
                if cond is not None:
                    p = ("bin", "||", ("un", "!", rw(cond)), p)
                fv = []
                for x in free_vars(("app", "_", [lhs, rhs] + ([cond] if cond else []))):
                    if x in evars and x not in fv:
                        fv.append(x)
                if fv:
                    p = ("q", "forall", [(x, evars[x]) for x in fv], p)
                prem = p if prem is None else ("bin", "&&", prem, p)
        if prem is not None:
            init = ("bin", "||", ("un", "!", prem), init)
        self.spec["init"] = ("q", "forall", entries, init)
        for f in list(self.tables) + list(self.foralls):
            del self.funs[f]

    # -- global variables
    def representative(self, s, depth=0):
        """A closed term of sort s, or None.  A global variable (`glob`) of a PBES stands for a value the
        equations' meaning does not depend on (mCRL2 writes them for the don't-care arguments lps2pbes produces);
        mCRL2's own solvers replace each by a representative term of its sort before instantiating, and so does this
        translation: false, 0, 1 for Pos, and for a struct its first constructor whose arguments have
        representatives (a constant first).  The answer is therefore the one mCRL2's solvers compute; if a PBES's
        answer did depend on the choice, the two would agree with each other and not necessarily with every
        instantiation."""
        if depth > 20:
            return None
        try:
            n = self.norm(s)
        except Refused:
            return None
        if n == "Bool":
            return ("var", "false")
        if n == "Pos":
            return ("num", 1)
        if n in ("Nat", "Int", "Real"):
            return ("num", 0)
        if n in self.containers:
            return ("list" if self.containers[n][0] == "List" else "set", [])
        if n in self.arrsets or n in self.arrbags:
            return ("set" if n in self.arrsets else "bag", [])
        conss = self.spec["structs"].get(n, [])
        for (c, fields, _) in sorted(conss, key=lambda cf: len(cf[1])):
            if not fields:
                return ("var", c)
            args = [self.representative(fs, depth + 1) for (_, fs) in fields]
            if all(a is not None for a in args):
                return ("app", c, args)
        return None

    def subst_globals(self):
        sub = {}
        for x, s in self.spec["glob"].items():
            r = self.representative(s)
            if r is None:
                self.glob_bad[x] = s
            else:
                sub[x] = r
        self.spec["eqs"] = [(fx, nm, ps, subst(b, {x: v for x, v in sub.items() if x not in {p for p, _ in ps}}))
                            for (fx, nm, ps, b) in self.spec["eqs"]]
        self.spec["init"] = subst(self.spec["init"], sub)

    # -- sorts
    def norm(self, s):
        seen = 0
        while isinstance(s, str) and s in self.spec["sorts"]:
            s = self.spec["sorts"][s]
            seen += 1
            if seen > 50:
                raise Refused("cyclic sort alias")
        if isinstance(s, tuple) and s[0] == "container":
            return self.container(s[1], self.norm(s[2]))
        if isinstance(s, tuple) and s[0] == "fun":
            return self.funsort([self.norm(d) for d in s[1]], self.norm(s[2]))
        if isinstance(s, tuple):
            raise Refused("a function sort as a value")
        if s in ("Bool",) + NUMERIC or s in self.spec["structs"] or s in self.containers or s in self.funsorts:
            return s
        raise Refused("sort %s" % s)

    def container(self, kind, elem):
        """List(E) is the recursive datatype nil | cons(hd: E, tl: List(E)), which is mCRL2's List exactly (both are
        the finite lists over E).  Set(E) and FSet(E) for an enumerated E (Bool, or a struct of constants c1..ck) are
        the datatype mk(m_1: Int, ..., m_k: Int) of membership flags in {0, 1}: every subset of a finite E is finite,
        so both are exactly the k-bit vectors.  A set over a sort that is not an enumeration is its characteristic
        function E -> Bool and a bag (over any E) its multiplicity function E -> Nat, both arrays like every function
        value (funsort): mCRL2's Set(E) is @set(f, s) for any f: E -> Bool and finite s, so its values are all the
        subsets of E, compared extensionally (set.spec: @set(f, s) == @set(g, t) = forall c: E. ..), and Bag(E) is
        @bag(f, b) for any f: E -> Nat, compared by count at every element (bag.spec).  FSet(E) and FBag(E) are the
        finite ones: the same array is exact for every value, but a quantifier over them would also range over the
        infinite ones and is refused (fml) unless E is finite."""
        name = "%s(%s)" % (kind, elem)
        if name in self.containers:
            return name
        if kind != "List" and (elem == "Num" or self.unknown(elem)):
            raise Refused("a %s over no known sort" % kind)
        if kind in ("Set", "FSet"):
            if self.ctors_of(elem) is None:
                s = self.funsort([elem], "Bool")
                self.arrsets.add(s)
                return s
        elif kind in ("Bag", "FBag"):
            s = self.funsort([elem], "Nat")
            self.arrbags.add(s)
            return s
        elif kind != "List":
            raise Refused("container sort %s" % kind)
        self.containers[name] = (kind, elem)
        return name

    def check_finite_quant(self, srt):
        """Refuse a quantifier over FSet(E) or FBag(E) held as an array when E is infinite: the array sort's values
        are all the sets (bags) over E, the infinite ones too, which mCRL2's quantifier does not range over.  Over a
        finite E every set and bag is finite, and the quantifier is exact."""
        s, seen = srt, 0
        while isinstance(s, str) and s in self.spec["sorts"] and seen < 50:
            s, seen = self.spec["sorts"][s], seen + 1
        if self.finite_only(srt):
            raise Refused("a quantifier over %s(%s), whose values are the finite ones only" % (s[1], show_sort(s[2])))

    def finite_only(self, srt):
        """Whether the declared sort srt is FSet(E) or FBag(E) over an infinite E held as an array."""
        s, seen = srt, 0
        while isinstance(s, str) and s in self.spec["sorts"] and seen < 50:
            s, seen = self.spec["sorts"][s], seen + 1
        return isinstance(s, tuple) and s[0] == "container" and s[1] in ("FSet", "FBag") and \
            self.norm(srt) in self.funsorts and not self.finite(self.norm(s[2]))

    def finite(self, s, stack=()):
        """Whether the normalised sort s has finitely many values (Bool, and structs, sets and functions built from
        finite sorts without recursion)."""
        if s == "Bool":
            return True
        if s in NUMERIC or s in stack:
            return False
        if s in self.funsorts:
            doms, cod = self.funsorts[s]
            return all(self.finite(x, stack + (s,)) for x in doms + [cod])
        if s in self.containers:
            kind, el = self.containers[s]
            return kind != "List" and self.finite(el, stack + (s,))
        if s in self.spec["structs"]:
            return all(self.finite(self.norm(fs), stack + (s,)) for (_, fl, _) in self.spec["structs"][s]
                       for (_, fs) in fl)
        return False

    def elem_of(self, s):
        if s not in self.containers:
            raise Refused("not a container sort: %s" % s)
        return self.containers[s][1]

    # the names of a container sort's datatype: constructors, selectors
    def lnames(self, L):
        return (self.ident("nil@" + L, "cons"), self.ident("cons@" + L, "cons"), self.ident("hd@" + L, "sel"),
                self.ident("tl@" + L, "sel"))

    def snames(self, S):
        cs = self.ctors_of(self.elem_of(S))
        return self.ident("mk@" + S, "cons"), [self.ident("m@%s@%s" % (S, c), "sel") for c in cs], cs

    def ctor_term(self, c, srt):
        """The muCLP term of a constant constructor c of the enumerated sort srt (Bool: 1/0)."""
        if srt == "Bool":
            return "1" if c == "true" else "0"
        self.used_structs.add(srt)
        return self.ident(c, "cons")

    def funsort(self, doms, cod):
        """A function sort D1 # .. # Dn -> E as a value is the curried array sort D1 ->> .. ->> Dn ->> E of the .hes
        reader (an array is a total function, compared extensionally).  A function of mCRL2 is defined on mCRL2's
        values of D only, while an array of int also has cells at junk indices (a negative Nat, a Bool 7): equality of
        functions is therefore translated pointwise under the domain's guard (fun_eq), never as array equality, and a
        quantifier over a function sort is guarded on the cells of mCRL2's indices (guard).  A function-valued
        codomain or a container in the domain or codomain is refused."""
        for x in doms + [cod]:
            if x in self.funsorts or x in self.containers:
                raise Refused("a function sort over a function or container sort")
        name = "%s->%s" % ("#".join(doms), cod)
        self.funsorts[name] = (doms, cod)
        return name

    def muclp_sort(self, s):
        s = self.norm(s)
        if s in self.funsorts:
            doms, cod = self.funsorts[s]
            return "(" + " ->> ".join([self.muclp_sort(d) for d in doms] + [self.muclp_sort(cod)]) + ")"
        if s == "Real":
            return "int" if self.int_reals else "real"
        if s in ("Pos", "Nat", "Int", "Bool"):
            return "int"
        self.used_structs.add(s)
        return self.ident(s, "sort")

    @staticmethod
    def unknown(s):
        return isinstance(s, str) and s.endswith("(?)")

    def pick(self, a, b, env):
        """The sort of two operands that must have one sort: a literal ([], {a}) takes the other's."""
        if a[0] in ("list", "set"):
            a, b = b, a
        sa = self.sort_of(a, env)
        if self.unknown(sa) or sa == "Num":
            sb = self.sort_of(b, env)
            if not self.unknown(sb):
                return sb
        return sa

    def ident(self, n, kind):
        key = (kind, n)
        if key in self.names:
            return self.names[key]
        base = re.sub(r"[^A-Za-z0-9_#]", "_", n.replace("'", "_p"))
        if base.lower() in MUCLP_RESERVED or not re.match(r"[A-Za-z_#]", base):
            base = base + "_"
        cand, k = base, 1
        while cand in self.used:
            k += 1
            cand = "%s_%d" % (base, k)
        self.used.add(cand)
        self.names[key] = cand
        return cand

    # -- functions as values
    def is_fun_read(self, e, env):
        """Whether e applies a function-valued term (a variable or parameter of function sort, an update, an
        application's result) rather than a map, a constructor or a predicate."""
        if e[0] == "apply":
            return True
        return e[0] == "app" and e[1] in env and self.norm(env[e[1]]) in self.funsorts

    def fun_head_sort(self, e, env):
        h = ("var", e[1]) if e[0] == "app" else e[1]
        srt = self.sort_of(h, env)
        if srt not in self.funsorts or len(self.funsorts[srt][0]) != len(e[2]):
            raise Refused("an application of a term of sort %s to %d arguments" % (srt, len(e[2])))
        return srt

    def fun_read(self, e, env):
        """The array read of a function-valued application f(a1, .., an): f[a1]..[an]."""
        h = ("var", e[1]) if e[0] == "app" else e[1]
        srt = self.fun_head_sort(e, env)
        doms, _ = self.funsorts[srt]
        idx = "".join("[%s]" % self.term(a, env, self.want_of(d)) for a, d in zip(e[2], doms))
        return "%s%s" % (self.term(h, env, srt), idx)

    def map_value_sort(self, n):
        """The function sort of a map named as a value (`constfalse` passed as an argument), or None."""
        sgs = [sg for sg in self.spec["maps"].get(n, []) if isinstance(sg, tuple) and sg[0] == "fun"]
        if len(sgs) != 1:
            return None
        return self.norm(sgs[0])

    def map_value(self, e, env, srt):
        """A map named as a value is the function its catch-all equation f(x1..xn) = t defines: a fresh array r with
        forall x. r[x] = t (an Intro: exactly one r up to the cells at junk indices, which nothing reads), the cells of
        a Bool codomain kept in {0, 1}."""
        n = e[1]
        plan = self.case_plan(n, self.spec["maps"][n][0]) if self.funs.get(n) else None
        if not plan or isinstance(plan, Refused) or plan[0] != "linear":
            raise Refused("the map %s as a value has no catch-all equation" % n)
        _, pats, rhs = plan
        doms, cod = self.funsorts[srt]
        r = self.fresh_var()
        xs = [self.fresh_var() for _ in doms]
        body = subst(rhs, {p[1]: ("var", x) for p, x in zip(pats, xs)})
        eq_ = ("bin", "==", ("app", r, [("var", x) for x in xs]), body)
        if cod == "Bool":
            rv = self.ident(r, "var") + "".join("[%s]" % self.ident(x, "var") for x in xs)
            eq_ = ("bin", "&&", ("rawfml", "(%s = 0 \\/ %s = 1)" % (rv, rv), "(%s < 0 \\/ %s > 1)" % (rv, rv)), eq_)
        raise Intro(e, r, srt, ("q", "forall", list(zip(xs, doms)), eq_))

    # -- sort inference
    # Within one atom, a case split replaces one subterm and translates the atom again, so every argument it leaves
    # unchanged (the same object) would be translated again at each split: flexray's predicate applications take some
    # 60 splits of 36-way case functions, and nearly all the time went into re-translating the arguments before the
    # split one (measured, one profile of 300 s).  sort_of and term are memoised per object while one outermost atom
    # is translated (atom), which leaves every output as it was: both are functions of the subterm and of the sorts
    # its free variables have, and within one atom a subterm object keeps its variables' bindings (the environment
    # only gains fresh variables and binders whose names are fresh).  An entry holds the object itself, so its id is
    # not reused while the entry lives; the tables are emptied when the outermost atom is done.
    def sort_of(self, e, env):
        key = (id(e), id(env))
        hit = self.sort_memo.get(key)
        if hit is not None and hit[0] is e and hit[1] is env:
            return hit[2]
        s = self.sort_of1(e, env)
        self.sort_memo[key] = (e, env, s)
        return s

    def sort_of1(self, e, env):
        k = e[0]
        if k == "num":
            return "Num"
        if k == "var":
            n = e[1]
            if n in env:
                return self.norm(env[n])
            if n in ("true", "false"):
                return "Bool"
            if n in self.consts:
                return self.norm(self.spec["maps"][n][0])
            if n in self.cons:
                return self.cons[n][0]
            if n in self.preds:
                return "Pred"
            if n in self.funs and self.map_value_sort(n) is not None:
                return self.map_value_sort(n)
            if n in self.glob_bad:
                raise Refused("a global variable %s of a sort with no representative here" % n)
            raise Refused("unknown name %s" % n)
        if k == "setcomp":
            # {x: E | t} is a bag comprehension when t is a number (bag.spec's @bagcomp), else a set comprehension
            try:
                bag = self.sort_of(e[3], dict(env, **{e[1]: e[2]})) in NUMERIC + ("Num",)
            except Refused:
                bag = False
            return self.container("Bag" if bag else "Set", self.norm(e[2]))
        if k == "lambda":
            env2 = dict(env)
            env2.update({x: s for (x, s) in e[1]})
            cod = self.sort_of(e[2], env2)
            return self.funsort([self.norm(s) for (_, s) in e[1]], "Int" if cod == "Num" else cod)
        if k == "bag":
            if e[1]:
                es = self.sort_of(e[1][0], env)
                if es != "Num" and not self.unknown(es):
                    return self.container("Bag", es)
            return "Bag(?)"
        if k in ("list", "set"):
            kind = "List" if k == "list" else "Set"
            if e[1]:
                es = self.sort_of(e[1][0], env)
                if es != "Num" and not self.unknown(es):
                    return self.container(kind, es)
            return kind + "(?)"
        if k == "un":
            if e[1] == "#":
                return "Nat"
            if e[1] == "!":
                if self.has_containers:
                    sa = self.sort_of(e[2], env)
                    if sa in self.containers or self.unknown(sa) or sa in self.arrsets:
                        return sa
                return "Bool"
            return self.num_join([self.sort_of(e[2], env)], neg=True)
        if k == "bin":
            op = e[1]
            if op in ("&&", "||", "=>", "==", "!=", "<", "<=", ">", ">=", "in"):
                return "Bool"
            if op == "|>":
                sb = self.sort_of(e[3], env)
                return sb if not self.unknown(sb) else self.container("List", self.sort_of(e[2], env))
            if op == "<|":
                sa = self.sort_of(e[2], env)
                return sa if not self.unknown(sa) else self.container("List", self.sort_of(e[3], env))
            if op == "++":
                return self.pick(e[2], e[3], env)
            if op == ".":
                if e[2] == ("list", []):
                    # [] . i (mCRL2 prints it after rewriting): an element of the empty list, whose sort only the
                    # context gives; read as a number (term gives it the representative of the context's sort)
                    return "Num"
                return self.elem_of(self.sort_of(e[2], env))
            ss = [self.sort_of(e[2], env), self.sort_of(e[3], env)]
            if self.has_containers and op in ("+", "-", "*") and \
                    any(x in self.containers or self.unknown(x) or x in self.arrsets or x in self.arrbags for x in ss):
                return self.pick(e[2], e[3], env)
            if op == "/":
                return "Real"
            if op == "-":
                return self.num_join(ss, neg=True)
            return self.num_join(ss)
        if k == "q":
            return "Bool"
        if k == "upd":
            return self.sort_of(e[1], env)
        if self.is_fun_read(e, env):
            return self.funsorts[self.fun_head_sort(e, env)][1]
        if k == "app":
            f, args = e[1], e[2]
            if f in self.preds:
                return "Pred"
            if f in LISTFUNS and f not in self.funs and f not in self.cons and len(args) == 1:
                sa = self.sort_of(args[0], env)
                return self.elem_of(sa) if f in ("head", "rhead") else sa
            if f in BAGFUNS and f not in self.funs and f not in self.cons:
                return self.bagfun_sort(e, env)
            if f in CONV:
                return CONV[f]
            if f in TOREAL:
                return "Real"
            if f in SUCC:
                s = self.num_join([self.sort_of(args[0], env)])
                return "Pos" if s in ("Pos", "Nat", "Num") else s
            if f in ("pred",):
                s = self.sort_of(args[0], env)
                return {"Pos": "Nat", "Nat": "Int"}.get(s, s)
            if f in ("max", "min"):
                return self.num_join([self.sort_of(a, env) for a in args])
            if f == "abs":
                s = self.sort_of(args[0], env)
                return "Nat" if s == "Int" else s
            if f == "if":
                ss = [self.sort_of(args[1], env), self.sort_of(args[2], env)]
                if "Num" in ss or ss[0] in NUMERIC:
                    return self.num_join(ss)
                return ss[0]
            if f in self.cons:
                return self.cons[f][0]
            if f in self.sels:
                return self.norm(self.sels[f][1])
            if f in self.recs:
                return "Bool"
            if f in self.funs:
                return self.norm(self.signature(f, args, env)[2])
            if f in ("floor", "ceil", "round"):
                raise Refused("rounding %s" % f)
            raise Refused("function %s" % f)
        raise Refused("expression %r" % (e,))

    @staticmethod
    def num_join(ss, neg=False):
        rank = {"Pos": 0, "Nat": 1, "Int": 2, "Real": 3, "Num": -1}
        best = "Num"
        for s in ss:
            if s not in rank:
                raise Refused("arithmetic on sort %s" % s)
            if rank[s] > rank[best]:
                best = s
        if neg and best in ("Pos", "Nat"):
            best = "Int"
        return best

    # -- terms
    def num(self, n, real):
        return ("%d.0" % n if n >= 0 else "(-%d.0)" % -n) if real else str(n)

    def term(self, e, env, want):
        """want: 'int', 'real', 'bool01', a struct name or a container sort name."""
        key = (id(e), want)
        hit = self.term_memo.get(key)
        if hit is not None and hit[0] is e:
            return hit[1]
        t = self.term1(e, env, want)
        self.term_memo[key] = (e, t)
        return t

    def term1(self, e, env, want):
        k = e[0]
        real = want == "real"
        if want == "bool01":
            return self.bool01(e, env)
        if self.has_containers:
            if want in self.containers:
                t = self.container_term(e, env, want)
                if t is not None:
                    return t
            self.intro_node(e, env)
        if k in ("set", "bag", "setcomp", "lambda") and want in self.funsorts:
            t = self.arr_term(e, env, want)
            if t is not None:
                return t
        if k == "app" and e[1] == "count" and e[1] not in self.funs and e[1] not in self.cons and len(e[2]) == 2:
            return "(%s)" % self.arr_read(e[2][1], [e[2][0]], env)
        if k == "num":
            return self.num(e[1], real)
        if k == "bin" and e[1] == "." and e[2] == ("list", []):
            # mCRL2 has no equation for [] . i: like l . i past the end (aux_list), the representative of the sort
            # the context wants, here an integer or a real one (0, Nat's and Int's representative)
            if want not in ("int", "real"):
                raise Refused("[] . i at the sort %s" % want)
            return self.num(0, real)
        if k == "upd":
            srt = self.sort_of(e[1], env)
            doms, cod = self.funsorts[srt]
            if len(doms) != 1:
                raise Refused("an update of a function of %d arguments" % len(doms))
            return "(store %s %s %s)" % (self.term(e[1], env, srt), self.term(e[2], env, self.want_of(doms[0])),
                                         self.term(e[3], env, self.want_of(cod)))
        if self.is_fun_read(e, env):
            return "(%s)" % self.fun_read(e, env)
        if k == "var" and e[1] not in env and e[1] in self.funs and want in self.funsorts:
            self.map_value(e, env, want)
        if k == "var":
            n = e[1]
            if n in env:
                s = self.norm(env[n])
                if real and s != "Real" and not self.int_reals:
                    raise Refused("an integer variable %s used as a real" % n)
                return self.ident(n, "var")
            if n in self.consts:
                try:
                    return "(" + self.term(self.consts[n], env, want) + ")"
                except (Lift, Intro):
                    raise ConstExpand(n)
            if n in self.cons:
                self.used_structs.add(self.cons[n][0])
                return self.ident(n, "cons")
            if n in self.glob_bad:
                raise Refused("a global variable %s of a sort with no representative here" % n)
            raise Refused("term %s" % n)
        if k == "un" and e[1] == "-":
            return "(-" + self.term(e[2], env, want) + ")" if not real else "(0.0 - " + self.term(e[2], env, want) + ")"
        if k == "bin" and e[1] in ("+", "-", "*"):
            return "(%s %s %s)" % (self.term(e[2], env, want), e[1], self.term(e[3], env, want))
        if k == "bin" and e[1] == "/":
            if not real:
                raise Refused("real division in an integer position")
            a, b = e[2], e[3]
            if a[0] == "num" and b[0] == "num":
                return "real(%d/%d)" % (a[1], b[1]) if not self.int_reals else "(%d / %d)" % (a[1], b[1])
            return "(%s /. %s)" % (self.term(a, env, want), self.term(b, env, want))
        if k == "bin" and e[1] in ("div", "mod"):
            if self.sort_of(e[3], env) not in ("Pos", "Num") or (e[3][0] == "num" and e[3][1] <= 0):
                raise Refused("div/mod by a divisor that may be non-positive")
            # mCRL2's div and mod on a positive divisor are the floor pair, which is the Euclidean one there
            return "(%s %s %s)" % (self.term(e[2], env, want), e[1], self.term(e[3], env, want))
        if k == "app":
            f, args = e[1], e[2]
            if f in CONV:
                return self.term(args[0], env, want)
            if f in TOREAL:
                a = args[0]
                if a[0] == "num":
                    return self.num(a[1], real)
                if self.int_reals:
                    return self.term(a, env, want)
                raise Refused("%s of a non-literal" % f)
            if f in SUCC:
                return "(%s + %s)" % (self.term(args[0], env, want), self.num(1, real))
            if f == "pred":
                return "(%s - %s)" % (self.term(args[0], env, want), self.num(1, real))
            if f in ("max", "min", "abs", "if") or f in self.funs:
                raise self.lift_or_intro(e, env)
            if f in self.cons:
                s, fields = self.cons[f]
                self.used_structs.add(s)
                parts = [self.term(a, env, self.want_of(fs)) for a, (_, fs) in zip(args, fields)]
                return "(" + " ".join([self.ident(f, "cons")] + parts) + ")"
            if f in self.sels:
                s, fs = self.sels[f]
                return "(%s %s)" % (self.ident(f, "sel"), self.term(args[0], env, s))
        raise Refused("term %s" % show(e))

    def want_of(self, s):
        s = self.norm(s)
        if s == "Bool":
            return "bool01"
        if s == "Real":
            return "int" if self.int_reals else "real"
        if s in NUMERIC:
            return "int"
        return s

    def bool01(self, e, env):
        if e == ("var", "true"):
            return "1"
        if e == ("var", "false"):
            return "0"
        if e[0] == "var" and e[1] in env:
            return self.ident(e[1], "var")
        if e[0] == "un" and e[1] == "!":
            return "(1 - %s)" % self.bool01(e[2], env)
        if e[0] == "var" and e[1] in self.consts:
            try:
                return self.bool01(self.consts[e[1]], env)
            except (Lift, Intro):
                raise ConstExpand(e[1])
        if e[0] == "app" and e[1] in self.sels and len(e[2]) == 1:
            # a Bool field of a struct is stored as int 0/1, as every Bool is
            s, _ = self.sels[e[1]]
            return "(%s %s)" % (self.ident(e[1], "sel"), self.term(e[2][0], env, s))
        if self.is_fun_read(e, env):
            return "(%s)" % self.fun_read(e, env)
        if e[0] == "app" and (e[1] in ("if",) or e[1] in self.funs):
            raise self.lift_or_intro(e, env)
        if self.has_containers:
            self.intro_node(e, env)
        raise Lift(e, [(e, ("var", "true")), (("un", "!", e), ("var", "false"))])

    def lift_or_intro(self, e, env):
        """The exception that removes the application e from its atom: a case split over the map's equations when
        they form a case table (map_cases), else, for a user map, the map's graph as an auxiliary predicate."""
        try:
            return Lift(e, self.cases(e, env))
        except Refused:
            if e[0] == "app" and e[1] in self.funs:
                return self.graph_intro(e, env)
            raise

    def cases(self, e, env):
        f, args = e[1], e[2]
        if f == "if":
            return [(args[0], args[1]), (("un", "!", args[0]), args[2])]
        if f in ("max", "min"):
            a, b = args
            op = ">=" if f == "max" else "<="
            return [(("bin", op, a, b), a), (("un", "!", ("bin", op, a, b)), b)]
        if f == "abs":
            a = args[0]
            return [(("bin", ">=", a, ("num", 0)), a), (("bin", "<", a, ("num", 0)), ("un", "-", a))]
        return self.map_cases(f, args, env)

    def signature(self, f, args, env):
        """The declared sort of map f (an overloaded name has several) that fits the argument sorts."""
        fits = []
        for sg in self.spec["maps"][f]:
            if not (isinstance(sg, tuple) and sg[0] == "fun" and len(sg[1]) == len(args)):
                continue
            ok = True
            for d, a in zip(sg[1], args):
                sa = self.sort_of(a, env)
                nd = self.norm(d)
                if not (sa == nd or (sa == "Num" and nd in NUMERIC) or self.fits_unknown(sa, nd) or
                        (sa in NUMERIC and nd in NUMERIC and sa != "Real" and nd != "Real")):
                    ok = False
            if ok:
                fits.append(sg)
        if len(fits) != 1:
            raise Refused("map %s: %d of its declared sorts fit the application %s" % (f, len(fits),
                                                                                    show(("app", f, args))))
        return fits[0]

    def fits_unknown(self, sa, nd):
        if not self.unknown(sa) or nd not in self.containers:
            return False
        kind = self.containers[nd][0]
        return sa == "List(?)" and kind == "List" or sa == "Set(?)" and kind in ("Set", "FSet")

    def is_ctor(self, p, srt):
        if srt == "Bool":
            return p in (("var", "true"), ("var", "false"))
        return p[0] == "var" and p[1] in self.cons and self.cons[p[1]][0] == srt and not self.cons[p[1]][1]

    def ctors_of(self, srt):
        if srt == "Bool":
            return ["true", "false"]
        if srt in self.spec["structs"] and all(not fl for (_, fl, _) in self.spec["structs"][srt]):
            return [c for (c, _, _) in self.spec["structs"][srt]]
        return None

    def map_cases(self, f, args, env):
        """mCRL2's equations are equalities that hold, not ordered rules, so any one of them may be used.  An
        equation whose patterns are distinct variables defines the map alone; otherwise the map must have, at
        one argument position, one equation per constructor of that argument's (enumerated) sort whose other
        patterns are distinct variables, and the application is case-split over those constructors.  Other
        equations (mCRL2 adds e.g. f(e, x, x, x) = x to its case functions) are true and not needed."""
        sg = self.signature(f, args, env)
        key = (f, show_sort(sg))
        if key not in self.case_plans:
            self.case_plans[key] = self.case_plan(f, sg)
        plan = self.case_plans[key]
        if isinstance(plan, Refused):
            raise Refused(str(plan))
        if plan[0] == "linear":
            _, pats, rhs = plan
            return [(("var", "true"), subst(rhs, {p[1]: a for p, a in zip(pats, args)}))]
        _, i, table, cs = plan

        def inst(c):
            pats, rhs = table[c]
            return subst(rhs, {p[1]: a for j, (p, a) in enumerate(zip(pats, args)) if j != i})
        a = args[i]
        if a[0] == "var" and a[1] in cs and a[1] not in env:
            return [(("var", "true"), inst(a[1]))]
        if a[0] == "var" and a[1] in env:
            return [(("bin", "==", a, ("var", c)), ("subst", a[1], ("var", c))) for c in cs]
        return [(("bin", "==", a, ("var", c)), inst(c)) for c in cs]

    def case_plan(self, f, sg):
        """How map_cases uses the equations of f at the declared sort sg, which does not depend on the arguments:
        ("linear", patterns, rhs) for an equation whose patterns are distinct variables, ("table", i, {constructor:
        (patterns, rhs)}, constructors) for a constructor case table at argument i, or the Refused to raise.  Computed
        once per map and sort (flexray applies case functions of 36 equations thousands of times)."""
        dom = [self.norm(d) for d in sg[1]]
        n = len(dom)
        if any(has_kind(rhs, "setcomp") for (_, _, rhs, _) in self.funs[f]):
            # inlining a set comprehension copies its body once per element of the enumeration, and nested
            # applications (LiftGenerated_and(LiftGenerated_or(..), ..)) multiply the copies; the map's graph
            # (lift_or_intro) states each comprehension once
            return Refused("map %s is defined by a set comprehension" % f)

        def linear_vars(pats, skip, vars_):
            names = [p[1] for j, p in enumerate(pats) if j != skip]
            return all(p[0] == "var" and p[1] in vars_ for j, p in enumerate(pats) if j != skip) and \
                len(set(names)) == len(names)

        def pat_fits(p, d, vars_):
            if p[0] == "var" and p[1] in vars_:
                return self.norm(vars_[p[1]]) == d
            return self.is_ctor(p, d)

        eqs = [(pats, rhs, vs) for (cond, pats, rhs, vs) in self.funs[f] if cond is None and len(pats) == n
               and all(pat_fits(p, d, vs) for p, d in zip(pats, dom))]
        for (pats, rhs, vs) in eqs:
            if linear_vars(pats, -1, vs):
                return ("linear", pats, rhs)
        for i, d in enumerate(dom):
            cs = self.ctors_of(d)
            if not cs:
                continue
            table = {}
            for (pats, rhs, vs) in eqs:
                if self.is_ctor(pats[i], d) and linear_vars(pats, i, vs) and pats[i][1] not in table:
                    table[pats[i][1]] = (pats, rhs)
            if set(table) != set(cs):
                continue
            return ("table", i, table, cs)
        return Refused("map %s has no equation set this translator can use (a catch-all equation, or a "
                       "constructor case table)" % f)

    # -- containers: values, and the subterms an auxiliary predicate defines
    def container_term(self, e, env, want):
        """The muCLP term of e at container sort `want`, or None when e is not a container-building node."""
        kind, el = self.containers[want]
        k = e[0]
        if kind == "List":
            nil, cons, _, _ = self.lnames(want)
            self.used_structs.add(want)
            if k == "list":
                t = nil
                for x in reversed(e[1]):
                    t = "(%s %s %s)" % (cons, self.term(x, env, self.want_of(el)), t)
                return t
            if k == "bin" and e[1] == "|>":
                return "(%s %s %s)" % (cons, self.term(e[2], env, self.want_of(el)), self.term(e[3], env, want))
            return None
        mk, mems, cs = self.snames(want)
        self.used_structs.add(want)
        if k == "setcomp":
            return self.setcomp(e, env, want)
        if k == "set":
            if all(self.is_ctor(x, el) for x in e[1]):
                have = {x[1] for x in e[1]}
                return "(" + " ".join([mk] + ["1" if c in have else "0" for c in cs]) + ")"
            n = len(e[1])
            r = self.fresh_var()
            raise Intro(e, r, want, ("auxapp", self.aux_setlit(want, n), list(e[1]) + [("var", r)]))
        if k == "un" and e[1] == "!":
            t = self.term(e[2], env, want)
            return "(" + " ".join([mk] + ["(1 - (%s %s))" % (m, t) for m in mems]) + ")"
        return None

    def setcomp(self, e, env, S):
        """{x: E | phi} over an enumeration E = c1..ck is the set whose flag i is phi[ci]: the value r with
        /\_i ((phi[ci] /\ m_i(r) = 1) \/ (!phi[ci] /\ m_i(r) = 0)), exactly one r, so it is introduced like a set
        function's result (Intro).  A comprehension over a sort that is not an enumeration is refused."""
        _, x, srt, body = e
        el = self.norm(srt)
        if el != self.containers[S][1]:
            raise Refused("a set comprehension over %s at the sort %s" % (el, S))
        mk, mems, cs = self.snames(S)
        r = self.fresh_var()
        rv = self.ident(r, "var")
        conj = None
        for c, m in zip(cs, mems):
            ph = subst(body, {x: ("var", c)})
            flag1 = ("rawfml", "(%s %s) = 1" % (m, rv), "(%s %s) != 1" % (m, rv))
            flag0 = ("rawfml", "(%s %s) = 0" % (m, rv), "(%s %s) != 0" % (m, rv))
            d = ("bin", "||", ("bin", "&&", ph, flag1), ("bin", "&&", ("un", "!", ph), flag0))
            conj = d if conj is None else ("bin", "&&", conj, d)
        raise Intro(e, r, S, conj)

    # -- sets over sorts that are not enumerations, bags, lambda: arrays (funsort), the operations pointwise
    def lit_sort(self, e, env, other=None):
        """The sort of a set or bag term e, an empty literal taking its sort from `other` (a term of the same sort or of
        the element sort) when it has none of its own; None when it is no array set or bag."""
        try:
            s = self.sort_of(e, env)
            if self.unknown(s) and other is not None:
                so = self.sort_of(other, env)
                if so in self.arrsets or so in self.arrbags:
                    s = so
                elif not self.unknown(so) and so != "Num" and s in ("Set(?)", "Bag(?)"):
                    s = self.container(s[:-3], so)
        except Refused:
            return None
        return s if (s in self.arrsets or s in self.arrbags) else None

    def bagfun_sort(self, e, env):
        f, args = e[1], e[2]
        if f == "count":
            return "Nat"
        s = self.lit_sort(args[0], env)
        if s is None:
            raise Refused("%s of a term of no known set or bag sort" % f)
        el = self.funsorts[s][0][0]
        if f == "Set2Bag":
            if s not in self.arrsets:
                raise Refused("Set2Bag of a set over an enumeration")
            return self.container("Bag", el)
        if s not in self.arrbags:
            raise Refused("Bag2Set of %s" % s)
        if self.ctors_of(el) is not None:
            raise Refused("Bag2Set to a set over an enumeration")
        return self.container("Set", el)

    def arr_at(self, a, xv):
        """The value of the set or bag term a at the element xv[0], as a term (an array read, or for a literal the
        disjunction of equalities, the sum of the counts of the equal elements)."""
        if a[0] == "set":
            out = None
            for el in a[1]:
                d = ("bin", "==", xv[0], el)
                out = d if out is None else ("bin", "||", out, d)
            return out if out is not None else ("var", "false")
        if a[0] == "bag":
            out = None
            for el, n in zip(a[1][0::2], a[1][1::2]):
                d = ("app", "if", [("bin", "==", xv[0], el), n, ("num", 0)])
                out = d if out is None else ("bin", "+", out, d)
            return out if out is not None else ("num", 0)
        return ("apply", a, xv)

    def arr_define(self, e, S, body_fn):
        """Raise the Intro of a fresh array r for e, defined pointwise: forall x. r[x] = body_fn(x), the quantifier
        guarded by the index sort (the cells at junk indices are left free; nothing reads them, since every index the
        translation reads is a value of the index sort), the cells of a Bool codomain kept in {0, 1}.  Up to those
        free cells exactly one r satisfies it, which is what Intro needs."""
        doms, cod = self.funsorts[S]
        r = self.fresh_var()
        xs = [self.fresh_var() for _ in doms]
        xv = [("var", x) for x in xs]
        eq_ = ("bin", "==", ("app", r, xv), body_fn(xv))
        if cod == "Bool":
            rv = self.ident(r, "var") + "".join("[%s]" % self.ident(x, "var") for x in xs)
            eq_ = ("bin", "&&", ("rawfml", "(%s = 0 \\/ %s = 1)" % (rv, rv), "(%s < 0 \\/ %s > 1)" % (rv, rv)), eq_)
        raise Intro(e, r, S, ("q", "forall", list(zip(xs, doms)), eq_))

    def arr_node(self, e, env):
        """For a node on array sets or bags: raise the Intro of its value (union, intersection, difference,
        complement, sum, the conversions), or return True for membership, which atom1_pos reads; False otherwise.
        The operands are translated first, so that an operand that needs its own Intro gets it at the atom, not
        inside this node's pointwise definition."""
        k = e[0]
        if k == "bin" and e[1] == "in":
            return self.lit_sort(e[3], env, e[2]) is not None
        if k == "bin" and e[1] in ("+", "-", "*"):
            a, b = e[2], e[3]
            S = self.lit_sort(a, env, b) or self.lit_sort(b, env, a)
            if S is None:
                return False
            for x in (a, b):
                if x[0] not in ("set", "bag"):
                    self.term(x, env, S)
            if S in self.arrsets:
                op = {"+": lambda p, q: ("bin", "||", p, q), "*": lambda p, q: ("bin", "&&", p, q),
                      "-": lambda p, q: ("bin", "&&", p, ("un", "!", q))}[e[1]]
            else:
                # bag.spec: + adds the counts, * is their minimum, - their truncated difference (@monus)
                op = {"+": lambda p, q: ("bin", "+", p, q), "*": lambda p, q: ("app", "min", [p, q]),
                      "-": lambda p, q: ("app", "if", [("bin", ">=", p, q), ("bin", "-", p, q), ("num", 0)])}[e[1]]
            self.arr_define(e, S, lambda xv: op(self.arr_at(a, xv), self.arr_at(b, xv)))
        if k == "un" and e[1] == "!":
            S = self.lit_sort(e[2], env)
            if S is None or S not in self.arrsets:
                return False
            if e[2][0] != "set":
                self.term(e[2], env, S)
            self.arr_define(e, S, lambda xv: ("un", "!", self.arr_at(e[2], xv)))
        if k == "app" and e[1] in ("Set2Bag", "Bag2Set") and e[1] not in self.funs and e[1] not in self.cons:
            S = self.sort_of(e, env)
            a = e[2][0]
            if a[0] not in ("set", "bag"):
                self.term(a, env, self.lit_sort(a, env))
            if e[1] == "Set2Bag":
                self.arr_define(e, S, lambda xv: ("app", "if", [self.arr_at(a, xv), ("num", 1), ("num", 0)]))
            self.arr_define(e, S, lambda xv: ("bin", ">", self.arr_at(a, xv), ("num", 0)))
        return False

    def arr_term(self, e, env, S):
        """The muCLP term of e at the array set or bag sort S when e is a literal, or raise the Intro of a
        comprehension or a lambda; None for any other node."""
        k = e[0]
        doms, cod = self.funsorts[S]
        if k in ("set", "bag") and (S in self.arrsets) == (k == "set"):
            t = "(const 0)"
            if k == "set":
                pairs = [(x, ("num", 1)) for x in e[1]]
            else:
                pairs = list(zip(e[1][0::2], e[1][1::2]))
                if len(pairs) > 1:
                    # two elements may be equal, and then their counts add: defined pointwise instead
                    self.arr_define(e, S, lambda xv: self.arr_at(e, xv))
            for x, n in pairs:
                t = "(store %s %s %s)" % (t, self.term(x, env, self.want_of(doms[0])), self.term(n, env, "int"))
            return t
        if k == "setcomp":
            if self.norm(e[2]) != doms[0]:
                raise Refused("a comprehension over %s at the sort %s" % (show_sort(e[2]), S))
            self.arr_define(e, S, lambda xv: subst(e[3], {e[1]: xv[0]}))
        if k == "lambda":
            if len(e[1]) != len(doms) or any(self.norm(s) != d for (_, s), d in zip(e[1], doms)):
                raise Refused("a lambda over %s at the sort %s" % (", ".join(show_sort(s) for _, s in e[1]), S))
            self.arr_define(e, S, lambda xv: subst(e[2], {x: v for (x, _), v in zip(e[1], xv)}))
        return None

    def arr_read(self, a, idx, env):
        """The read of the array set or bag term a at the elements idx (count(d, B) = B[d], membership)."""
        S = self.lit_sort(a, env, idx[0])
        if S is None:
            raise Refused("a membership or count on %s, of no known set or bag sort" % show(a))
        doms, _ = self.funsorts[S]
        return self.term(a, env, S) + "".join("[%s]" % self.term(i, env, self.want_of(d)) for i, d in zip(idx, doms))

    def aux_guarded(self, d):
        """Whether the guard of the sort d is an auxiliary predicate (wf/nwf), which must not stand under a negation."""
        return d not in ("Nat", "Pos", "Bool", "Int", "Real") and d not in self.funsorts and self.needs_guard(d)

    def arr_order(self, op, a, b, env, S, neg=False):
        """Inclusion of sets and bags (set.spec, bag.spec: x <= y = x * y == x, so pointwise <= of the flags and of
        the counts; x < y is x <= y and x != y), at every index of the element sort; its negation when neg."""
        if op in (">", ">="):
            a, b, op = b, a, {">": "<", ">=": "<="}[op]
        doms, _ = self.funsorts[S]
        v = self.ident(self.fresh_var(), "var")
        ta, tb = self.term(a, env, S), self.term(b, env, S)
        ra, rb = "%s[%s]" % (ta, v), "%s[%s]" % (tb, v)
        bs = "(%s: %s)" % (v, self.muclp_sort(doms[0]))
        g = self.guard(v, doms[0])
        le = "(forall %s. %s)" % (bs, " \\/ ".join(([g[1]] if g else []) + ["%s <= %s" % (ra, rb)]))
        nle = "(exists %s. %s)" % (bs, " /\\ ".join(([g[0]] if g else []) + ["%s > %s" % (ra, rb)]))
        ne = "(exists %s. %s)" % (bs, " /\\ ".join(([g[0]] if g else []) + ["%s != %s" % (ra, rb)]))
        nne = "(forall %s. %s)" % (bs, " \\/ ".join(([g[1]] if g else []) + ["%s = %s" % (ra, rb)]))
        if op == "<=":
            return nle if neg else le
        return "(%s \\/ %s)" % (nle, nne) if neg else "(%s /\\ %s)" % (le, ne)

    def fresh_var(self):
        self.fresh += 1
        return "@r%d" % self.fresh

    def intro_node(self, e, env):
        """Raise Intro when e is an application of a list or set function that has no muCLP term: #, ., ++, <|,
        head, tail, rhead, rtail, `in`, and union, intersection, difference and inclusion of sets."""
        if (self.has_sets or self.arrsets or self.arrbags) and self.arr_node(e, env):
            return
        k = e[0]
        if k == "un" and e[1] == "#":
            L = self.sort_of(e[2], env)
            self.elem_of(L)
            r = self.fresh_var()
            raise Intro(e, r, "Nat", ("auxapp", self.aux_list(L, "len"), [e[2], ("var", r)]))
        if k == "app" and e[1] in LISTFUNS and e[1] not in self.funs and e[1] not in self.cons and len(e[2]) == 1:
            L = self.sort_of(e[2][0], env)
            el = self.elem_of(L)
            r = self.fresh_var()
            res = el if e[1] in ("head", "rhead") else L
            raise Intro(e, r, res, ("auxapp", self.aux_list(L, e[1]), [e[2][0], ("var", r)]))
        if k != "bin":
            return
        op, a, b = e[1], e[2], e[3]
        if op == "." and a == ("list", []):
            return
        if op in (".", "++", "<|"):
            L = self.sort_of(e, env) if op != "." else self.sort_of(a, env)
            el = self.elem_of(L)
            r = self.fresh_var()
            res = el if op == "." else L
            name = self.aux_list(L, {".": "at", "++": "cat", "<|": "snoc"}[op])
            raise Intro(e, r, res, ("auxapp", name, [a, b, ("var", r)]))
        if op == "in":
            S = self.sort_of(b, env)
            if self.unknown(S):
                S = self.container(S[:-3], self.sort_of(a, env))
            kind, el = self.containers.get(S, (None, None))
            if kind is None:
                raise Refused("`in` on the sort %s" % S)
            r = self.fresh_var()
            name = self.aux_list(S, "in") if kind == "List" else self.aux_set(S, "member")
            raise Intro(e, r, "Bool", ("auxapp", name, [a, b, ("var", r)]))
        if op in ("+", "-", "*", "<", "<=", ">", ">=") and self.has_sets:
            sa = self.sort_of(a, env) if a[0] not in ("list", "set") else None
            sb = self.sort_of(b, env) if b[0] not in ("list", "set") else None
            S = sa if sa in self.containers else sb if sb in self.containers else None
            if S is None:
                if a[0] not in ("list", "set") and b[0] not in ("list", "set"):
                    return
                # literals on both sides: their elements give the sort
                for x in (a, b):
                    sx = self.sort_of(x, env) if x[0] in ("list", "set") else None
                    if sx in self.containers:
                        S = sx
                        break
                if S is None:
                    raise Refused("an operation on container literals of no known sort: %s" % show(e))
            kind = self.containers[S][0]
            if kind == "List":
                raise Refused("the list operation %s" % op)
            r = self.fresh_var()
            if op in ("+", "-", "*"):
                name = self.aux_set(S, {"+": "union", "-": "diff", "*": "inter"}[op])
                raise Intro(e, r, S, ("auxapp", name, [a, b, ("var", r)]))
            if op in (">", ">="):
                a, b, op = b, a, {">": "<", ">=": "<="}[op]
            name = self.aux_set(S, "subset" if op == "<=" else "psubset")
            raise Intro(e, r, "Bool", ("auxapp", name, [a, b, ("var", r)]))

    # -- auxiliary predicates (all least fixpoints, independent of the PBES's equations, so where they stand in the
    # hierarchy does not change their solution; each defines the graph of a total function on finite lists or on
    # sets, so exactly one result satisfies it)
    def define_aux(self, key, sorts, names, body_fn):
        name = self.ident(key, "pred")
        if name in self.aux:
            return name
        self.aux[name] = None
        self.aux_sig[name] = sorts
        vs = [self.ident("%s@%s" % (key, x), "var") for x in names]
        params = " ".join("(%s: %s)" % (v, self.muclp_sort(srt)) for v, srt in zip(vs, sorts))
        self.aux[name] = (params, body_fn(*vs))
        return name

    def aux_list(self, L, fn):
        el = self.elem_of(L)
        nil, cons, hd, tl = self.lnames(L)
        self.used_structs.add(L)
        isnil = lambda x: "(is_%s %s)" % (nil, x)
        iscons = lambda x: "(is_%s %s)" % (cons, x)
        H = lambda x: "(%s %s)" % (hd, x)
        T = lambda x: "(%s %s)" % (tl, x)
        rep = lambda: self.term(self.representative(el), {}, self.want_of(el))
        key = "%s@%s" % (fn, L)
        me = lambda: self.ident(key, "pred")
        if fn == "len":
            return self.define_aux(key, [L, "Nat"], ["l", "n"], lambda l, n:
                "(%s /\\ %s = 0) \\/ (%s /\\ %s %s %s)" % (isnil(l), n, iscons(l), me(), T(l), "(%s - 1)" % n))
        if fn == "at":
            # mCRL2 leaves l . i unspecified for i >= #l; here it is the representative of the element sort, the
            # value mCRL2's own solvers give a global variable (see representative)
            return self.define_aux(key, [L, "Nat", el], ["l", "i", "r"], lambda l, i, r:
                "(%s /\\ %s = %s) \\/ (%s /\\ %s = 0 /\\ %s = %s) \\/ (%s /\\ %s > 0 /\\ %s %s (%s - 1) %s)" %
                (isnil(l), r, rep(), iscons(l), i, r, H(l), iscons(l), i, me(), T(l), i, r))
        if fn == "head":
            return self.define_aux(key, [L, el], ["l", "r"], lambda l, r:
                "(%s /\\ %s = %s) \\/ (%s /\\ %s = %s)" % (isnil(l), r, rep(), iscons(l), r, H(l)))
        if fn == "tail":
            return self.define_aux(key, [L, L], ["l", "r"], lambda l, r:
                "(%s /\\ %s = %s) \\/ (%s /\\ %s = %s)" % (isnil(l), r, nil, iscons(l), r, T(l)))
        if fn == "rhead":
            return self.define_aux(key, [L, el], ["l", "r"], lambda l, r:
                "(%s /\\ %s = %s) \\/ (%s /\\ %s /\\ %s = %s) \\/ (%s /\\ %s /\\ %s %s %s)" %
                (isnil(l), r, rep(), iscons(l), isnil(T(l)), r, H(l), iscons(l), iscons(T(l)), me(), T(l), r))
        if fn == "rtail":
            return self.define_aux(key, [L, L], ["l", "r"], lambda l, r:
                "(%s /\\ %s = %s) \\/ (%s /\\ %s /\\ %s = %s) \\/ (%s /\\ %s /\\ %s /\\ %s = %s /\\ %s %s %s)" %
                (isnil(l), r, nil, iscons(l), isnil(T(l)), r, nil, iscons(l), iscons(T(l)), iscons(r), H(r), H(l),
                 me(), T(l), T(r)))
        if fn == "cat":
            return self.define_aux(key, [L, L, L], ["a", "b", "r"], lambda a, b, r:
                "(%s /\\ %s = %s) \\/ (%s /\\ %s /\\ %s = %s /\\ %s %s %s %s)" %
                (isnil(a), r, b, iscons(a), iscons(r), H(r), H(a), me(), T(a), b, T(r)))
        if fn == "snoc":
            return self.define_aux(key, [L, el, L], ["a", "x", "r"], lambda a, x, r:
                "(%s /\\ %s = (%s %s %s)) \\/ (%s /\\ %s /\\ %s = %s /\\ %s %s %s %s)" %
                (isnil(a), r, cons, x, nil, iscons(a), iscons(r), H(r), H(a), me(), T(a), x, T(r)))
        if fn == "in":
            return self.define_aux(key, [el, L, "Bool"], ["x", "l", "b"], lambda x, l, b:
                "(%s /\\ %s = 0) \\/ (%s /\\ %s = %s /\\ %s = 1) \\/ (%s /\\ %s != %s /\\ %s %s %s %s)" %
                (isnil(l), b, iscons(l), H(l), x, b, iscons(l), H(l), x, me(), x, T(l), b))
        raise Refused("list function %s" % fn)

    def aux_set(self, S, fn):
        el = self.elem_of(S)
        mk, mems, cs = self.snames(S)
        self.used_structs.add(S)
        M = lambda m, x: "(%s %s)" % (m, x)
        cts = [self.ctor_term(c, el) for c in cs]
        key = "%s@%s" % (fn, S)
        conj = lambda xs: "(" + " /\\ ".join(xs) + ")" if xs else "true"
        disj = lambda xs: "(" + " \\/ ".join(xs) + ")" if xs else "false"
        if fn == "member":
            return self.define_aux(key, [el, S, "Bool"], ["x", "s", "b"], lambda x, s_, b:
                disj(["(%s = %s /\\ %s = %s)" % (x, ct, b, M(m, s_)) for m, ct in zip(mems, cts)]))
        if fn in ("union", "inter", "diff"):
            def body(a, b, r):
                parts = []
                for m in mems:
                    A, B, R = M(m, a), M(m, b), M(m, r)
                    if fn == "union":
                        on, off = "(%s = 1 \\/ %s = 1)" % (A, B), "(%s = 0 /\\ %s = 0)" % (A, B)
                    elif fn == "inter":
                        on, off = "(%s = 1 /\\ %s = 1)" % (A, B), "(%s = 0 \\/ %s = 0)" % (A, B)
                    else:
                        on, off = "(%s = 1 /\\ %s = 0)" % (A, B), "(%s = 0 \\/ %s = 1)" % (A, B)
                    parts.append("((%s = 1 /\\ %s) \\/ (%s = 0 /\\ %s))" % (R, on, R, off))
                return conj(parts)
            return self.define_aux(key, [S, S, S], ["a", "b", "r"], body)
        if fn in ("subset", "psubset"):
            def body(a, b, v):
                le = conj(["%s <= %s" % (M(m, a), M(m, b)) for m in mems])
                gt = disj(["%s > %s" % (M(m, a), M(m, b)) for m in mems])
                if fn == "subset":
                    return "(%s = 1 /\\ %s) \\/ (%s = 0 /\\ %s)" % (v, le, v, gt)
                lt = disj(["%s < %s" % (M(m, a), M(m, b)) for m in mems])
                eq = conj(["%s = %s" % (M(m, a), M(m, b)) for m in mems])
                return "(%s = 1 /\\ %s /\\ %s) \\/ (%s = 0 /\\ (%s \\/ %s))" % (v, le, lt, v, gt, eq)
            return self.define_aux(key, [S, S, "Bool"], ["a", "b", "v"], body)
        raise Refused("set function %s" % fn)

    def aux_setlit(self, S, n):
        el = self.elem_of(S)
        mk, mems, cs = self.snames(S)
        self.used_structs.add(S)
        cts = [self.ctor_term(c, el) for c in cs]
        names = ["x%d" % i for i in range(n)] + ["r"]

        def body(*vs):
            xs, r = vs[:-1], vs[-1]
            parts = []
            for m, ct in zip(mems, cts):
                hit = "(" + " \\/ ".join("%s = %s" % (x, ct) for x in xs) + ")"
                miss = "(" + " /\\ ".join("%s != %s" % (x, ct) for x in xs) + ")"
                parts.append("(((%s %s) = 1 /\\ %s) \\/ ((%s %s) = 0 /\\ %s))" % (m, r, hit, m, r, miss))
            return " /\\ ".join(parts)
        return self.define_aux("setof%d@%s" % (n, S), [el] * n + [S], names, body)

    def graph_intro(self, e, env):
        """A user map whose equations are not a case table: its graph as an auxiliary least fixpoint
        F(x1..xn, r) = \\/ over the equations c -> f(p1..pn) = t of (exists pattern variables. x_i = p_i /\\ c /\\ r = t).
        Exact at every application where the equations, read as rewrite rules, define a value (which mCRL2's rewriter
        needs as well); a map with no equations is tabulated (tabulate_uninterpreted) or refused here."""
        f, args = e[1], e[2]
        sg = self.signature(f, args, env)
        dom = [self.norm(d) for d in sg[1]]
        cod = self.norm(sg[2])
        eqs = [e_ for e_ in self.funs[f] if len(e_[1]) == len(args)]
        if not eqs:
            raise Refused("map %s has no equations (an uninterpreted map)" % f)
        key = "graph@%s@%s" % (f, ",".join(dom))

        # the parameters' AST names are the names define_aux gives them, so ident() maps one to the other
        X = ["%s@x%d" % (key, i) for i in range(len(dom))]
        R = "%s@r" % key

        def body(*vs):
            penv = dict(zip(X, dom))
            penv[R] = cod
            parts = []
            for (cond, pats, rhs, vars_) in eqs:
                if not all(self.pattern_fits(p, d, vars_) for p, d in zip(pats, dom)):
                    continue
                sub, conj, bound = {}, [], []
                for i, p in enumerate(pats):
                    if p[0] == "var" and p[1] in vars_ and p[1] not in sub:
                        sub[p[1]] = ("var", X[i])
                    else:
                        conj.append(("bin", "==", ("var", X[i]), p))
                free = []
                for x in free_vars(("app", "_", list(pats) + ([cond] if cond else []) + [rhs])):
                    if x in vars_ and x not in sub and x not in free:
                        free.append(x)
                if cond is not None:
                    conj.append(cond)
                conj.append(("bin", "==", ("var", R), rhs))
                a = conj[0]
                for c in conj[1:]:
                    a = ("bin", "&&", a, c)
                a = subst(a, sub)
                if free:
                    a = ("q", "exists", [(x, vars_[x]) for x in free], a)
                parts.append(self.fml(a, penv))
            if not parts:
                raise Refused("map %s: no equation fits the application" % f)
            return " \\/ ".join("(%s)" % x for x in parts)
        name = self.define_aux(key, dom + [cod], ["x%d" % i for i in range(len(dom))] + ["r"], body)
        r = self.fresh_var()
        return Intro(e, r, cod, ("auxapp", name, list(args) + [("var", r)]))

    def pattern_fits(self, p, d, vars_):
        if p[0] == "var" and p[1] in vars_:
            return self.norm(vars_[p[1]]) == d
        try:
            sp = self.sort_of(p, dict(vars_))
        except Refused:
            return False
        return sp == d or (sp == "Num" and d in NUMERIC) or self.fits_unknown(sp, d)

    # -- well-formedness of quantified values: a muCLP int or datatype has values no mCRL2 term denotes (a negative
    # Nat, a Bool field 7, a set flag 2); a quantifier over such a sort is guarded by the range of mCRL2's values
    def fun_guard(self, t, s):
        """(every cell of the array t at mCRL2's indices holds a value of the codomain, not), or None when every value
        of the codomain's muCLP sort is one."""
        doms, cod = self.funsorts[s]
        xs = [self.ident(self.fresh_var(), "var") for _ in doms]
        g = self.guard(t + "".join("[%s]" % x for x in xs), cod)
        if g is None:
            return None
        bs = " ".join("(%s: %s)" % (x, self.muclp_sort(d)) for x, d in zip(xs, doms))
        dg = [self.guard(x, d) for x, d in zip(xs, doms)]
        pos = " \\/ ".join([d[1] for d in dg if d] + [g[0]])
        neg = " /\\ ".join([d[0] for d in dg if d] + [g[1]])
        return ("(forall %s. %s)" % (bs, pos), "(exists %s. %s)" % (bs, neg))

    def fun_eq(self, a, b, env, srt, same):
        """f == g on a function sort: equal at every one of mCRL2's indices (pointwise under the domain's guard)."""
        doms, cod = self.funsorts[srt]
        xs = [self.fresh_var() for _ in doms]
        env2 = dict(env)
        env2.update(zip(xs, doms))
        ta, tb = self.term(a, env, srt), self.term(b, env, srt)
        vs = [self.ident(x, "var") for x in xs]
        rd = lambda t: t + "".join("[%s]" % v for v in vs)
        cmp_ = "%s = %s" % (rd(ta), rd(tb)) if same else "%s != %s" % (rd(ta), rd(tb))
        bs = " ".join("(%s: %s)" % (v, self.muclp_sort(d)) for v, d in zip(vs, doms))
        dg = [self.guard(v, d) for v, d in zip(vs, doms)]
        if same:
            return "(forall %s. %s)" % (bs, " \\/ ".join([d[1] for d in dg if d] + [cmp_]))
        return "(exists %s. %s)" % (bs, " /\\ ".join([d[0] for d in dg if d] + [cmp_]))

    def needs_guard(self, s, stack=()):
        if s in self.funsorts:
            return self.needs_guard(self.funsorts[s][1], stack)
        if s in ("Nat", "Pos", "Bool"):
            return True
        if s in ("Int", "Real") or s in stack:
            return False
        if s in self.guard_memo:
            return self.guard_memo[s]
        if s in self.containers:
            kind, el = self.containers[s]
            v = True if kind != "List" else self.needs_guard(el, stack + (s,))
        else:
            v = any(self.needs_guard(self.norm(fs), stack + (s,))
                    for (_, fields, _) in self.spec["structs"][s] for (_, fs) in fields)
        self.guard_memo[s] = v
        return v

    def guard(self, t, s):
        """(t is a value of sort s, t is not), as muCLP formulae, or None when every value of s's muCLP sort is."""
        if s == "Nat":
            return (t + " >= 0", t + " < 0")
        if s == "Pos":
            return (t + " >= 1", t + " < 1")
        if s == "Bool":
            return ("(%s = 0 \\/ %s = 1)" % (t, t), "(%s < 0 \\/ %s > 1)" % (t, t))
        if s in self.funsorts:
            return self.fun_guard(t, s)
        if s in ("Int", "Real") or not self.needs_guard(s):
            return None
        wf, nwf = self.aux_wf(s)
        # an auxiliary predicate in the formula: a negation around it is translated in negation normal form (fml),
        # as for an Intro, so that the predicate stays positive
        self.intros += 1
        return ("(%s %s)" % (wf, t), "(%s %s)" % (nwf, t))

    def aux_wf(self, s):
        self.used_structs.add(s)
        disj = lambda xs: "(" + " \\/ ".join(xs) + ")" if xs else "false"
        conj = lambda xs: "(" + " /\\ ".join(xs) + ")" if xs else "true"
        if s in self.containers and self.containers[s][0] == "List":
            el = self.containers[s][1]
            nil, cons, hd, tl = self.lnames(s)

            def wf(x):
                g = self.guard("(%s %s)" % (hd, x), el)
                return "(is_%s %s) \\/ (is_%s %s /\\ %s %s (%s %s))" % (
                    nil, x, cons, x, (g[0] + " /\\") if g else "", self.ident("wf@" + s, "pred"), tl, x)

            def nwf(x):
                g = self.guard("(%s %s)" % (hd, x), el)
                return "(is_%s %s) /\\ (%s %s (%s %s))" % (
                    cons, x, (g[1] + " \\/") if g else "", self.ident("nwf@" + s, "pred"), tl, x)
        elif s in self.containers:
            mk, mems, cs = self.snames(s)
            wf = lambda x: conj(["((%s %s) = 0 \\/ (%s %s) = 1)" % (m, x, m, x) for m in mems])
            nwf = lambda x: disj(["((%s %s) < 0 \\/ (%s %s) > 1)" % (m, x, m, x) for m in mems])
        else:
            def fields(c, fl, x):
                out = []
                for j, (fname, fs) in enumerate(fl):
                    sel = self.ident(fname, "sel") if fname else self.ident("%s_%d" % (c, j + 1), "sel")
                    g = self.guard("(%s %s)" % (sel, x), self.norm(fs))
                    if g:
                        out.append(g)
                return out

            def wf(x):
                return disj(["(is_%s %s /\\ %s)" % (self.ident(c, "cons"), x, conj([g[0] for g in fields(c, fl, x)]))
                             for (c, fl, _) in self.spec["structs"][s]])

            def nwf(x):
                return disj(["(is_%s %s /\\ %s)" % (self.ident(c, "cons"), x, disj([g[1] for g in fields(c, fl, x)]))
                             for (c, fl, _) in self.spec["structs"][s] if fields(c, fl, x)])
        return (self.define_aux("wf@" + s, [s], ["x"], wf), self.define_aux("nwf@" + s, [s], ["x"], nwf))

    # -- formulae
    def fml(self, e, env, neg=False):
        """The muCLP formula of e (of its negation when neg).  The negated form is built in negation normal form
        only where e introduced an auxiliary predicate (Intro), so that every predicate occurs positively; elsewhere
        a negation stays `!(...)` around data, as before."""
        k = e[0]
        if k == "rawfml":
            return e[2] if neg else e[1]
        if k == "var" and e[1] in ("true", "false"):
            return "true" if (e[1] == "true") != neg else "false"
        if k == "bin" and e[1] in ("&&", "||", "=>"):
            if not neg:
                op = {"&&": "/\\", "||": "\\/", "=>": "=>"}[e[1]]
                mark = self.intros
                a = self.fml(e[2], env)
                if e[1] == "=>" and self.intros != mark:
                    # the premise holds an auxiliary predicate, which `=>` would make negative: a => b is !a \/ b,
                    # with !a in negation normal form
                    return "(%s \\/ %s)" % (self.fml(e[2], env, True), self.fml(e[3], env))
                return "(%s %s %s)" % (a, op, self.fml(e[3], env))
            if e[1] == "&&":
                return "(%s \\/ %s)" % (self.fml(e[2], env, True), self.fml(e[3], env, True))
            if e[1] == "||":
                return "(%s /\\ %s)" % (self.fml(e[2], env, True), self.fml(e[3], env, True))
            return "(%s /\\ %s)" % (self.fml(e[2], env), self.fml(e[3], env, True))
        if k == "un" and e[1] == "!":
            a = e[2]
            if neg:
                return self.fml(a, env)
            if a[0] == "var" and a[1] in env and self.sort_of(a, env) == "Bool":
                return "%s = 0" % self.ident(a[1], "var")
            mark = self.intros
            out = "!(%s)" % self.fml(a, env)
            return out if self.intros == mark else self.fml(a, env, True)
        if k == "q":
            q = e[1] if not neg else {"forall": "exists", "exists": "forall"}[e[1]]
            env2 = dict(env)
            bs, guards = [], []
            for (x, srt) in e[2]:
                self.check_finite_quant(srt)
                env2[x] = srt
                v = self.ident(x, "var")
                bs.append("(%s: %s)" % (v, self.muclp_sort(srt)))
                g = self.guard(v, self.norm(srt))
                if g:
                    guards.append(g)
            body = self.fml(e[3], env2, neg)
            if guards:
                if q == "forall":
                    body = "(%s \\/ %s)" % (" \\/ ".join(g[1] for g in guards), body)
                else:
                    body = "(%s /\\ %s)" % (" /\\ ".join(g[0] for g in guards), body)
            return "(%s %s. %s)" % (q, " ".join(bs), body)
        if k == "bin" and e[1] in ("==", "!=") and self.sort_of(e[2], env) == "Bool" and \
                self.sort_of(e[3], env) == "Bool":
            mark = self.intros
            a, b = self.fml(e[2], env), self.fml(e[3], env)
            same = (e[1] == "==") != neg
            if self.intros == mark:
                iff = "(%s <=> %s)" % (a, b)
                return iff if same else "!(%s)" % iff
            na, nb = self.fml(e[2], env, True), self.fml(e[3], env, True)
            if same:
                return "((%s /\\ %s) \\/ (%s /\\ %s))" % (a, b, na, nb)
            return "((%s /\\ %s) \\/ (%s /\\ %s))" % (a, nb, na, b)
        return self.atom(e, env, neg=neg)

    def atom(self, e, env, depth=0, neg=False, linear=False):
        """A case split doubles the atom per lifted subterm.  An atom whose splits nest deeper than 64 is translated
        again with every split as a fresh value instead (`linear`), which is linear in their number; an atom that
        splits less deeply is translated exactly as before."""
        if depth == 0 and not linear:
            saved, self.splits = self.splits, 0
            saved_lin, self.lin_splits = self.lin_splits, 0
            self.atom_nest += 1
            try:
                copies, apps = self.subst_product(e, env)
                if copies > 1 and copies * apps > SUBST_PREDICT:
                    # its case splits on enumeration variables make that many copies, each lifting the applications
                    # on those variables again: the linear translation would run past its budget (flexray), so the
                    # third is taken at once
                    return self.atom_split(e, env, 0, neg, "all")
                return self.atom_split(e, env, 0, neg, False)
            except DepthExceeded:
                try:
                    return self.atom_split(e, env, 0, neg, True)
                except LinearExceeded:
                    return self.atom_split(e, env, 0, neg, "all")
            finally:
                self.splits = saved
                self.lin_splits = saved_lin
                self.atom_nest -= 1
                if self.atom_nest == 0:
                    self.sort_memo.clear()
                    self.term_memo.clear()
        return self.atom_split(e, env, depth, neg, linear)

    def subst_product(self, e, env):
        """(copies, applications): the number of copies of e that its case splits on enumeration variables make
        (map_cases' "subst" cases: a case function applied to a variable of an enumerated sort, split once per
        variable), the product of those variables' constructor counts, and the number of such applications in e;
        (0, 0) when it cannot be told."""
        sel = {}
        apps = 0
        todo = [e]
        try:
            while todo:
                x = todo.pop()
                if not isinstance(x, tuple) or x[0] in ("q", "setcomp", "lambda", "num", "var", "rawfml"):
                    continue
                if x[0] == "app" and x[1] in self.funs and self.funs[x[1]]:
                    sg = self.signature(x[1], x[2], env)
                    key = (x[1], show_sort(sg))
                    if key not in self.case_plans:
                        self.case_plans[key] = self.case_plan(x[1], sg)
                    plan = self.case_plans[key]
                    if not isinstance(plan, Refused) and plan[0] == "table":
                        a = x[2][plan[1]]
                        if a[0] == "var" and a[1] in env:
                            sel[a[1]] = len(plan[3])
                            apps += 1
                for y in x[1:]:
                    if isinstance(y, tuple):
                        todo.append(y)
                    elif isinstance(y, list):
                        todo.extend(y)
        except Refused:
            return (0, 0)
        n = 1
        for k in sel.values():
            n *= k
        return (n, apps) if sel else (0, 0)

    def atom_split(self, e, env, depth, neg, linear):
        if not linear:
            self.splits += 1
            if depth > 64 or self.splits > SPLIT_BUDGET:
                raise DepthExceeded()
        elif linear is True:
            self.lin_splits += 1
            if self.lin_splits > LINEAR_BUDGET:
                raise LinearExceeded()
        if depth > 4096:
            raise Refused("case splitting does not terminate")
        try:
            return self.atom1(e, env, neg)
        except ConstExpand as ce:
            return self.atom_split(subst(e, {ce.name: self.consts[ce.name]}), env, depth, neg, linear)
        except Lift as lf:
            if linear == "all" and any(r[0] == "subst" for (_, r) in lf.cases):
                # the value of the lifted node when the variable is the constructor c_i (LINEAR_BUDGET)
                lf = Lift(lf.node, [(c, subst(lf.node, {r[1]: r[2]}) if r[0] == "subst" else r) for (c, r) in lf.cases])
            if linear and all(r[0] != "subst" for (_, r) in lf.cases) and \
                    not (linear == "all" and len(lf.cases) == 1 and lf.cases[0][0] == ("var", "true")):
                # Deep in a chain of case splits (one per lifted subterm, so the output doubles each time; flexray
                # lifts some 70 `if`s in one predicate application): the remaining lifts become a fresh value r
                # with `exists r. (\\/ c_i /\\ r = t_i) /\\ phi[r]`, linear in their number.  The c_i are exhaustive and
                # exclusive, so exactly one r satisfies the disjunction and the shape is exact in both polarities.
                # Atoms that split less deeply are translated as before (64 is where the translation used to give up).
                srt = self.sort_of(lf.node, env)
                if srt == "Num":
                    srt = "Int"
                v = self.fresh_var()
                env2 = dict(env)
                env2[v] = srt
                rv = ("var", v)
                cons = None
                for (c, r) in lf.cases:
                    eq_ = ("bin", "==", rv, r)
                    d = eq_ if c == ("var", "true") else ("bin", "&&", c, eq_)
                    cons = d if cons is None else ("bin", "||", cons, d)
                self.intros += 1
                e2 = replace(e, lf.node, rv)
                return "(exists (%s: %s). %s /\\ %s)" % (self.ident(v, "var"), self.muclp_sort(srt),
                                                           self.fml(cons, env2),
                                                           self.atom_split(e2, env2, depth + 1, neg, linear))
            parts = []
            for (c, r) in lf.cases:
                e2 = subst(e, {r[1]: r[2]}) if r[0] == "subst" else replace(e, lf.node, r)
                if c == ("var", "true"):
                    parts.append(self.atom_split(e2, env, depth + 1, neg, linear))
                else:
                    parts.append("(%s /\\ %s)" % (self.fml(c, env), self.atom_split(e2, env, depth + 1, neg, linear)))
            return "(" + " \\/ ".join(parts) + ")"
        except Intro as it:
            self.intros += 1
            env2 = dict(env)
            env2[it.var] = it.sort
            e2 = replace(e, it.node, ("var", it.var))
            v = self.ident(it.var, "var")
            c = self.fml(it.constraint, env2)
            return "(exists (%s: %s). %s /\\ %s)" % (v, self.muclp_sort(it.sort), c,
                                                       self.atom_split(e2, env2, depth + 1, neg, linear))

    def atom1(self, e, env, neg=False):
        k = e[0]
        if k == "auxapp":
            if neg:
                raise Refused("an auxiliary predicate in a negative position")
            sorts = self.aux_sig[e[1]]
            args = [self.term(a, env, self.want_of(srt)) for a, srt in zip(e[2], sorts)]
            return "(" + " ".join([e[1]] + args) + ")"
        if (k == "var" and e[1] in self.preds) or (k == "app" and e[1] in self.preds):
            if neg:
                raise Refused("a negated predicate variable")
        elif self.has_containers:
            self.intro_node(e, env)
        out = self.atom1_pos(e, env, neg)
        if out is None:
            return self.fml(e, env, neg)
        if isinstance(out, tuple):
            # already in the polarity asked for (a formula with an auxiliary guard predicate inside, which a
            # negation around it would make negative)
            return out[1]
        return "!(%s)" % out if neg else out

    def atom1_pos(self, e, env, neg):
        k = e[0]
        if k == "var" and e[1] in self.preds:
            if self.preds[e[1]]:
                raise Refused("predicate %s applied to no arguments" % e[1])
            return self.ident(e[1], "pred")
        if k == "app" and e[1] in self.preds:
            params = self.preds[e[1]]
            if len(params) != len(e[2]):
                raise Refused("predicate %s applied to %d arguments, declared with %d" % (e[1], len(e[2]),
                                                                                         len(params)))
            args = [self.term(a, env, self.want_of(s)) for a, (_, s) in zip(e[2], params)]
            return "(" + " ".join([self.ident(e[1], "pred")] + args) + ")"
        if k == "var" and (e[1] in env or e[1] in self.consts) and self.sort_of(e, env) == "Bool":
            return "%s = 1" % self.bool01(e, env)
        if k == "app" and e[1] in self.sels and self.sort_of(e, env) == "Bool":
            return "%s = 1" % self.bool01(e, env)
        if self.is_fun_read(e, env) and self.sort_of(e, env) == "Bool":
            return "%s = 1" % self.fun_read(e, env)
        if k == "app" and e[1] in self.recs:
            s, c = self.recs[e[1]]
            self.used_structs.add(s)
            return "(is_%s %s)" % (self.ident(c, "cons"), self.term(e[2][0], env, s))
        if k == "app" and (e[1] in ("if",) or e[1] in self.funs) and self.sort_of(e, env) == "Bool":
            raise self.lift_or_intro(e, env)
        if k == "bin" and e[1] == "in" and (self.arrsets or self.arrbags):
            S = self.lit_sort(e[3], env, e[2])
            if S is not None:
                # bag.spec: in(e, x) = count(e, x) > 0
                return ("%s = 1" if S in self.arrsets else "%s > 0") % self.arr_read(e[3], [e[2]], env)
        if k == "bin" and e[1] in ("==", "!=", "<", "<=", ">", ">="):
            sa, sb = self.sort_of(e[2], env), self.sort_of(e[3], env)
            if sa in NUMERIC + ("Num",) and sb in NUMERIC + ("Num",):
                w = "real" if "Real" in (sa, sb) and not self.int_reals else "int"
            elif sa == "Bool" or sb == "Bool":
                w = "bool01"
            elif self.has_containers:
                w = self.pick(e[2], e[3], env)
                if self.unknown(w):
                    # both sides are literals whose elements fix no sort ([] == [], after a case split): they are
                    # equal exactly when they are the same empty literal
                    if e[2][0] in ("list", "set") and e[2] == e[3] and not e[2][1] and e[1] in ("==", "!="):
                        return "true" if e[1] == "==" else "false"
                    raise Refused("a comparison of literals of no known sort: %s" % show(e))
            else:
                w = sa if sa != "Num" else sb
            op = {"==": "=", "!=": "!="}.get(e[1], e[1])
            if w in self.funsorts and op in ("=", "!="):
                if neg and any(self.aux_guarded(d) for d in self.funsorts[w][0]):
                    return ("nnf", self.fun_eq(e[2], e[3], env, w, op != "="))
                return self.fun_eq(e[2], e[3], env, w, op == "=")
            if w in self.funsorts and (w in self.arrsets or w in self.arrbags):
                return ("nnf", self.arr_order(op, e[2], e[3], env, w, neg))
            if op in ("<", "<=", ">", ">=") and w not in ("int", "real", "bool01"):
                return self.enum_order(op, e[2], e[3], env, w)
            return "(%s %s %s)" % (self.term(e[2], env, w), op, self.term(e[3], env, w))
        if k in ("bin", "un", "q", "var") or (k == "app" and e[1] in self.recs):
            return None
        raise Refused("formula %s" % show(e))

    def enum_order(self, op, a, b, env, srt):
        """mCRL2 orders the constructors of a struct sort by their declaration order; an SMT-LIB datatype has no
        order, so for an enumeration (constructors without arguments) `a < b` is spelled as the disjunction of
        `a = ci /\\ b = cj` over the pairs with i < j (<= adds i = j; > and >= swap the operands).  Ordering on a struct
        whose constructors take arguments is refused."""
        cs = self.ctors_of(srt)
        if cs is None:
            raise Refused("ordering %s on struct sort %s with non-constant constructors" % (op, srt))
        if op in (">", ">="):
            a, b, op = b, a, {">": "<", ">=": "<="}[op]
        self.used_structs.add(srt)
        ta, tb = self.term(a, env, srt), self.term(b, env, srt)
        parts = ["(%s = %s /\\ %s = %s)" % (ta, self.ident(ci, "cons"), tb, self.ident(cj, "cons"))
                 for i, ci in enumerate(cs) for j, cj in enumerate(cs) if i < j or (op == "<=" and i == j)]
        return "(" + (" \\/ ".join(parts) if parts else "false") + ")"

    # -- whole problem
    def datatypes(self):
        # close the used sorts under the sorts of their fields and elements, keeping the input's order (structs, then
        # container sorts in the order they were met)
        todo = list(self.used_structs)
        while todo:
            n = todo.pop()
            if n in self.containers:
                inner = [self.containers[n][1]]
            else:
                inner = [self.norm(fs) for (_, fields, _) in self.spec["structs"][n] for (_, fs) in fields]
            for m in inner:
                if (m in self.spec["structs"] or m in self.containers) and m not in self.used_structs:
                    self.used_structs.add(m)
                    todo.append(m)
        names = [n for n in self.spec["structs"] if n in self.used_structs] + \
            [n for n in self.containers if n in self.used_structs]
        if not names:
            return ""

        def fsort(srt):
            # a field's sort is written in SMT-LIB's spelling (Int, Real, a function as (Array D E)), which is what
            # the datatype declarations of a .hes are read with; `int` and `D ->> E` there are undefined sorts
            n = self.norm(srt)
            if n in self.funsorts:
                doms, cod = self.funsorts[n]
                out = fsort(cod)
                for d in reversed(doms):
                    out = "(Array %s %s)" % (fsort(d), out)
                return out
            m = self.muclp_sort(srt)
            return {"int": "Int", "real": "Real"}.get(m, m)
        heads = " ".join("(%s 0)" % self.ident(n, "sort") for n in names)
        bodies = []
        for n in names:
            cs = []
            if n in self.containers and self.containers[n][0] == "List":
                nil, cons, hd, tl = self.lnames(n)
                cs = ["(%s)" % nil, "(%s (%s %s) (%s %s))" % (cons, hd, fsort(self.containers[n][1]), tl,
                                                            self.ident(n, "sort"))]
            elif n in self.containers:
                mk, mems, _ = self.snames(n)
                cs = ["(" + " ".join([mk] + ["(%s Int)" % m for m in mems]) + ")"]
            else:
                for (c, fields, _) in self.spec["structs"][n]:
                    fs = []
                    for k, (f, fs_) in enumerate(fields):
                        fname = self.ident(f, "sel") if f else self.ident("%s_%d" % (c, k + 1), "sel")
                        fs.append("(%s %s)" % (fname, fsort(fs_)))
                    cs.append("(" + " ".join([self.ident(c, "cons")] + fs) + ")")
            bodies.append("(" + " ".join(cs) + ")")
        return "(declare-datatypes (%s) (%s))\n" % (heads, " ".join(bodies))

    def translate(self):
        self.sort_memo.clear()
        # reserve every name first, in a fixed order, so the output does not depend on traversal order
        for n in self.spec["structs"]:
            self.ident(n, "sort")
            for (c, fields, _) in self.spec["structs"][n]:
                self.ident(c, "cons")
        for (_, name, params, _) in self.spec["eqs"]:
            self.ident(name, "pred")
        lines = []
        init = self.atom(self.spec["init"], {})
        eqs = []
        for (fix, name, params, body) in self.spec["eqs"]:
            env = {x: s for (x, s) in params}
            ps = " ".join("(%s: %s)" % (self.ident(x, "var"), self.muclp_sort(s)) for (x, s) in params)
            bguards = []
            for (x, s) in params:
                self.norm(s)
            rhs = self.fml(body, env)
            eqs.append("%s %s: bool =%s %s;" % (self.ident(name, "pred"), ps, fix, rhs) if ps else
                       "%s : bool =%s %s;" % (self.ident(name, "pred"), fix, rhs))
        # auxiliary predicates (list and set functions, user maps' graphs, well-formedness guards) come last: they do not
        # mention the PBES's predicates, so their solution does not depend on their place in the hierarchy
        for name, (params, body) in self.aux.items():
            eqs.append("%s %s: bool =mu %s;" % (name, params, body))
        lines.append(self.datatypes() + init)
        lines.append("s.t.")
        lines += eqs
        return "\n".join(lines) + "\n"


def subst(e, sub):
    k = e[0]
    if k == "var":
        return sub.get(e[1], e)
    if k == "num":
        return e
    if k == "un":
        return ("un", e[1], subst(e[2], sub))
    if k == "bin":
        return ("bin", e[1], subst(e[2], sub), subst(e[3], sub))
    if k == "app":
        args = [subst(a, sub) for a in e[2]]
        if e[1] in sub:
            # an application of a function-sorted variable (vs(v) in vss_is_free(v, vs) = status(vs(v)) == ..):
            # the head is substituted too, keeping the shape of an application of a name when it is one
            r = sub[e[1]]
            return ("app", r[1], args) if r[0] == "var" else ("apply", r, args)
        return ("app", e[1], args)
    if k in ("list", "set", "bag"):
        return (k, [subst(a, sub) for a in e[1]])
    if k == "lambda":
        return ("lambda", e[1], subst(e[2], {x: v for x, v in sub.items() if x not in {b for b, _ in e[1]}}))
    if k == "auxapp":
        return ("auxapp", e[1], [subst(a, sub) for a in e[2]])
    if k == "q":
        sub2 = {x: v for x, v in sub.items() if x not in {b for b, _ in e[2]}}
        return ("q", e[1], e[2], subst(e[3], sub2))
    if k == "setcomp":
        return ("setcomp", e[1], e[2], subst(e[3], {x: v for x, v in sub.items() if x != e[1]}))
    if k == "rawfml":
        return e
    if k == "upd":
        return ("upd", subst(e[1], sub), subst(e[2], sub), subst(e[3], sub))
    if k == "apply":
        return ("apply", subst(e[1], sub), [subst(a, sub) for a in e[2]])
    raise ValueError(e)


def replace(e, node, r):
    """Replace the first occurrence of node (by identity of structure) in e; the caller lifts one node at a time."""
    if e is node or e == node:
        return r
    k = e[0]
    # every branch returns e itself when node does not occur in it: the callers detect "replaced here" by
    # identity, and a rebuilt but unchanged subterm made the application branch stop at the first argument that
    # contained a negation, so a lifted subterm further right was never replaced and the case split looped
    if k == "un":
        a = replace(e[2], node, r)
        return e if a is e[2] else ("un", e[1], a)
    if k == "bin":
        a = replace(e[2], node, r)
        if a is not e[2]:
            return ("bin", e[1], a, e[3])
        b = replace(e[3], node, r)
        return e if b is e[3] else ("bin", e[1], e[2], b)
    if k == "upd":
        for j in (1, 2, 3):
            b = replace(e[j], node, r)
            if b is not e[j]:
                return e[:j] + (b,) + e[j + 1:]
        return e
    if k == "apply":
        b = replace(e[1], node, r)
        if b is not e[1]:
            return ("apply", b, e[2])
        args = list(e[2])
        for i, a in enumerate(args):
            b = replace(a, node, r)
            if b is not a:
                args[i] = b
                return ("apply", e[1], args)
        return e
    if k in ("app", "auxapp", "list", "set", "bag"):
        j = 2 if k in ("app", "auxapp") else 1
        args = list(e[j])
        for i, a in enumerate(args):
            b = replace(a, node, r)
            if b is not a:
                args[i] = b
                return (k, e[1], args) if j == 2 else (k, args)
        return e
    return e


def app_names(e):
    """The names applied as functions in e."""
    out = []
    if isinstance(e, tuple) and e and e[0] in ("app", "auxapp"):
        out.append(e[1])
    if isinstance(e, tuple):
        for a in e[1:]:
            if isinstance(a, tuple):
                out += app_names(a)
            elif isinstance(a, list):
                for b in a:
                    out += app_names(b)
    return out


def has_kind(e, kind):
    """Whether the AST e has a node of the given kind."""
    if not isinstance(e, tuple) or not e:
        return False
    if e[0] == kind:
        return True
    for a in e[1:]:
        if isinstance(a, tuple) and has_kind(a, kind):
            return True
        if isinstance(a, list) and any(has_kind(b, kind) for b in a):
            return True
    return False


def free_vars(e, bound=frozenset()):
    k = e[0]
    if k == "var":
        return [] if e[1] in bound else [e[1]]
    if k == "num":
        return []
    if k == "un":
        return free_vars(e[2], bound)
    if k == "bin":
        return free_vars(e[2], bound) + free_vars(e[3], bound)
    if k in ("app", "auxapp"):
        # the head counts as well: it is a free variable when a function-sorted variable is applied (callers keep
        # the names they know as variables)
        return ([e[1]] if k == "app" and e[1] not in bound else []) + [x for a in e[2] for x in free_vars(a, bound)]
    if k in ("list", "set", "bag"):
        return [x for a in e[1] for x in free_vars(a, bound)]
    if k == "q":
        return free_vars(e[3], bound | {b for b, _ in e[2]})
    if k == "lambda":
        return free_vars(e[2], bound | {b for b, _ in e[1]})
    if k == "setcomp":
        return free_vars(e[3], bound | {e[1]})
    if k == "upd":
        return free_vars(e[1], bound) + free_vars(e[2], bound) + free_vars(e[3], bound)
    if k == "apply":
        return free_vars(e[1], bound) + [x for a in e[2] for x in free_vars(a, bound)]
    return []


def show(e):
    k = e[0]
    if k == "num":
        return str(e[1])
    if k == "var":
        return e[1]
    if k == "un":
        return e[1] + show(e[2])
    if k == "bin":
        return "(%s %s %s)" % (show(e[2]), e[1], show(e[3]))
    if k == "app":
        return "%s(%s)" % (e[1], ", ".join(show(a) for a in e[2]))
    if k == "q":
        return "(%s %s. %s)" % (e[1], ", ".join("%s:%s" % (b, show_sort(srt)) for b, srt in e[2]), show(e[3]))
    if k == "list":
        return "[%s]" % ", ".join(show(a) for a in e[1])
    if k == "set":
        return "{%s}" % ", ".join(show(a) for a in e[1])
    if k == "bag":
        return "{%s}" % ", ".join("%s: %s" % (show(a), show(n)) for a, n in zip(e[1][0::2], e[1][1::2])) \
            if e[1] else "{:}"
    if k == "lambda":
        return "(lambda %s. %s)" % (", ".join("%s:%s" % (b, show_sort(srt)) for b, srt in e[1]), show(e[2]))
    if k == "setcomp":
        return "{%s: %s | %s}" % (e[1], show_sort(e[2]), show(e[3]))
    if k == "upd":
        return "%s[%s -> %s]" % (show(e[1]), show(e[2]), show(e[3]))
    if k == "apply":
        return "%s(%s)" % (show(e[1]), ", ".join(show(a) for a in e[2]))
    return repr(e)


def show_sort(s):
    if isinstance(s, tuple) and s[0] == "container":
        return "%s(%s)" % (s[1], show_sort(s[2]))
    return s if isinstance(s, str) else repr(s)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("input")
    ap.add_argument("-o", "--output")
    ap.add_argument("--header", help="a file whose text is written first, inside one /* ... */ comment")
    ap.add_argument("--int-reals", action="store_true")
    a = ap.parse_args()
    with open(a.input, encoding="utf-8") as f:
        text = f.read()
    try:
        out = Translator(parse_spec(text), int_reals=a.int_reals).translate()
    except Refused as r:
        print("pbes2muclp: %s: refused: %s" % (a.input, r), file=sys.stderr)
        return 2
    if a.header:
        with open(a.header, encoding="utf-8") as f:
            h = f.read().rstrip("\n")
        if "*/" in h:
            print("pbes2muclp: the header contains */", file=sys.stderr)
            return 1
        out = "/*\n" + h + "\n*/\n\n" + out
    if a.output:
        with open(a.output, "w", encoding="utf-8") as f:
            f.write(out)
    else:
        sys.stdout.write(out)
    return 0


if __name__ == "__main__":
    # the parser and the translator recurse along the formula; mCRL2 prints long conjunctions and disjunctions as
    # right-nested chains, which reach Python's default depth of 1000 on PBESs of a few hundred kilobytes
    import threading
    sys.setrecursionlimit(200000)
    threading.stack_size(1 << 29)
    status = [1]

    def run():
        try:
            status[0] = main()
        except SystemExit as e:     # argparse
            status[0] = e.code if isinstance(e.code, int) else 1
        except BaseException:
            import traceback
            traceback.print_exc()
            status[0] = 1
    t = threading.Thread(target=run)
    t.start()
    t.join()
    sys.exit(status[0])
