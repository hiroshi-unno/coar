#!/usr/bin/env python3
"""Write `-p ltsmucal` specifications for LTL-VerP's corpus (run with python3 -I).

LTL-VerP (Chatterjee, Goharshady, Goharshady, Karrabi, Zikelic, FM 2024) ships each (program, property) pair as a
T2 file already multiplied with a Buchi automaton: `<P>/<prog>.c.t2` with the automaton of the property (read
universally, `-p ltsbuchi`) and `<P>-not/<prog>.c.t2` with that of its negation (read existentially,
`-p ltsexbuchi`).  This script writes two kinds of specification from the fetched corpus
(`script/fetch_benchmarks.sh ltlverp`, default `benchmarks/LTS/ltl/ltlverp`) into an output directory (default
`benchmarks/LTS/mucal/ltlverp`, ignored):

1. `buchi/<P>[-not]/<prog>.mucal`: the product file itself with its `BUCHI` set restated as
   `(buchi forall (at ...))` (`exists` for `-not`), so that `-p ltsmucal` asks exactly the question `-p ltsbuchi`
   (`-p ltsexbuchi`) asks of the file.  A file whose BUCHI set is empty would be skipped (`(buchi ...)` names at
   least one location); the pinned corpus has none.

2. `programs/<prog>.t2` and `ltl/<P>/<prog>.mucal`: the program alone, projected from the RA product, and each of
   the four properties of the paper's Table 1 as `(ltl ...)` over it, with the PRE line of that property's
   product as `(init ...)`:
     RA  F(at(term)) && G(x >= 0)        OV  F(at(term) || x < -64 || x > 63)
     RC  G(F(x >= 0))                    PR  G(x < -5 -> F(x > 0))
   The projection reads the product as LTL-VerP's `mult.py` writes it: location p*1000+a for program location p and
   automaton state a; a transition's assume lines are the program's followed by the automaton edge's; the update
   lines are the program's.  The RA automaton (the repository's `example_ba.t2` shape) has states 1 (initial),
   2 (accepting: the terminal location was reached) and 3 (the sink of a violation), edges 1->1, 1->2, 2->2 guarded
   by `x>=0`, 1->3 and 2->3 by `x<0`, and 3->3 unguarded, where x is the property's variable; 1->2 is taken only at
   the terminal location.  So the program transition of a product transition (p*1000+a, p'*1000+a') is its assume
   lines without the last one (unless a = a' = 3) and its updates, from p to p'; x is read off the stripped lines and
   the terminal location is the program location of the 1->2 edges.  A file whose stripped lines are not all
   `assume(x>=0);` / `assume(x<0);` for one x, or with no 1->2 edge, is skipped and recorded.  The product dropped
   unreachable locations and transitions subsumed by another with fewer guards (`has_subset_transition`), so the
   projection is the program restricted to what its syntax can reach, with subsumed copies of a transition removed:
   the same runs.  Each program file carries `BUCHI: {};`, which makes the T2 reader read `/` as LTL-VerP does
   (exact division by a constant); the `(ltl ...)` route ignores the set.  A PRE line that divides, or that this
   reader cannot translate to SMT-LIB, skips the pair and is recorded.

3. With `--spot LTL2TGBA` (Spot's `ltl2tgba`), `hoa/<P>/<prog>.<kind>.hoa` and `.mucal`: each property of 2. as an
   automaton in HOA format made by Spot from the formula with its atoms quoted (`F "at(T)" & G "x >= 0"`), named by
   the atoms' text, which the `(automaton ...)` form reads in the LTL grammar, over the same program and `(init ...)`:
     tgba_neg  `ltl2tgba -H '!phi'`: a generalised Buchi automaton, transition-based, of the violating runs (rejects)
     nba_neg   `ltl2tgba -B -H '!phi'`: a state-based Buchi automaton of the violating runs (rejects)
     dpa       `ltl2tgba -D -P -H phi`: a deterministic parity automaton, transition-based (accepts)
     el        `ltl2tgba -G -D -H phi`: a deterministic automaton with Spot's choice of an Emerson-Lei condition (accepts)

A record `STATUS.tsv` lists every file written or skipped with the reason.
"""
import os
import re
import subprocess
import sys

PROPS = ["RA", "OV", "RC", "PR"]


def read_t2(path):
    """START, BUCHI list, PRE text, transitions [(src, [assume lines], [update lines], dst)]."""
    start, buchi, pre, trans = None, [], None, []
    cur = None
    for line in open(path):
        s = line.strip()
        if not s:
            continue
        if s.startswith("START:"):
            start = s[len("START:"):].strip().rstrip(";").strip()
        elif s.startswith("BUCHI:"):
            body = s[len("BUCHI:"):].strip().rstrip(";").strip().strip("{}")
            buchi = [b.strip() for b in body.split(",") if b.strip()]
        elif s.startswith("PRE:"):
            pre = s[len("PRE:"):].strip().rstrip(";").strip()
            if pre.startswith("{") and pre.endswith("}"):
                pre = pre[1:-1].strip()
        elif s.startswith("CUTPOINT:"):
            pass
        elif s.startswith("FROM:"):
            cur = [s[len("FROM:"):].strip().rstrip(";").strip(), [], [], None]
        elif s.startswith("TO:"):
            cur[3] = s[len("TO:"):].strip().rstrip(";").strip()
            trans.append(tuple([cur[0], tuple(cur[1]), tuple(cur[2]), cur[3]]))
            cur = None
        elif s.startswith("assume"):
            cur[1].append(s)
        else:
            cur[2].append(s)
    return start, buchi, pre, trans


GUARD = re.compile(r"^assume\(\s*([A-Za-z_][A-Za-z0-9_']*)\s*(>=\s*0|<\s*0)\s*\)\s*;$")


def project_ra(path):
    """(program start, transitions, x, terminal location) or a reason string."""
    start, _buchi, _pre, trans = read_t2(path)
    prog, xs, term = set(), set(), set()
    for (src, guards, updates, dst) in trans:
        p, a = divmod(int(src), 1000)
        p2, a2 = divmod(int(dst), 1000)
        if (a, a2) == (3, 3):
            g = guards
        elif (a, a2) in [(1, 1), (1, 2), (2, 2), (1, 3), (2, 3)]:
            if not guards:
                return "an automaton edge without its guard"
            m = GUARD.match(guards[-1])
            if not m:
                return "the automaton guard %r is not x>=0 / x<0" % guards[-1]
            want = ">=" if a2 in (1, 2) else "<"
            if not m.group(2).replace(" ", "").startswith(want):
                return "the automaton guard %r does not match the edge %d->%d" % (guards[-1], a, a2)
            xs.add(m.group(1))
            g = guards[:-1]
            if (a, a2) == (1, 2):
                term.add(p)
        else:
            return "the automaton states %d->%d are not RA's" % (a, a2)
        prog.add((str(p), g, updates, str(p2)))
    if len(xs) != 1:
        return "the automaton guards name %d variables" % len(xs)
    if len(term) != 1:
        return "%d terminal locations (1->2 edges)" % len(term)
    p0 = str(int(start) // 1000)
    return p0, sorted(prog), xs.pop(), str(term.pop())


# ---- the PRE line (T2's condition syntax) as an SMT-LIB formula ----
TOK = re.compile(r"\s*(\d+|[A-Za-z_][A-Za-z0-9_']*|&&|\|\||<=|>=|==|!=|[-+*/()<>=!])")


def smt_of_pre(pre):
    toks, pos = [], 0
    while pos < len(pre):
        m = TOK.match(pre, pos)
        if not m:
            raise ValueError("cannot tokenize at %d" % pos)
        toks.append(m.group(1))
        pos = m.end()
        while pos < len(pre) and pre[pos].isspace():
            pos += 1
    i = [0]

    def peek():
        return toks[i[0]] if i[0] < len(toks) else None

    def eat(t):
        if peek() != t:
            raise ValueError("expected %s at token %d" % (t, i[0]))
        i[0] += 1

    def disj():
        f = [conj()]
        while peek() == "||":
            i[0] += 1
            f.append(conj())
        return f[0] if len(f) == 1 else "(or %s)" % " ".join(f)

    def conj():
        f = [neg()]
        while peek() == "&&":
            i[0] += 1
            f.append(neg())
        return f[0] if len(f) == 1 else "(and %s)" % " ".join(f)

    def neg():
        if peek() == "!":
            i[0] += 1
            return "(not %s)" % neg()
        save = i[0]
        try:
            return atom()
        except ValueError:
            i[0] = save
            eat("(")
            f = disj()
            eat(")")
            return f

    def atom():
        a = term()
        op = peek()
        if op not in ("<", ">", "<=", ">=", "=", "==", "!="):
            raise ValueError("no comparison")
        i[0] += 1
        b = term()
        if op == "!=":
            return "(not (= %s %s))" % (a, b)
        return "(%s %s %s)" % ({"==": "="}.get(op, op), a, b)

    def term():
        f = factor()
        while peek() in ("+", "-"):
            op = peek()
            i[0] += 1
            f = "(%s %s %s)" % (op, f, factor())
        return f

    def factor():
        f = unary()
        while peek() in ("*", "/"):
            if peek() == "/":
                raise ValueError("division")
            i[0] += 1
            f = "(* %s %s)" % (f, unary())
        return f

    def unary():
        t = peek()
        if t == "-":
            i[0] += 1
            return "(- %s)" % unary()
        if t is not None and t.isdigit():
            i[0] += 1
            return t
        if t is not None and re.match(r"[A-Za-z_]", t):
            i[0] += 1
            return t
        if t == "(":
            i[0] += 1
            f = term()
            eat(")")
            return f
        raise ValueError("unexpected %r" % t)

    f = disj()
    if i[0] != len(toks):
        raise ValueError("trailing text")
    return f


def ltl_of(prop, x, term):
    return {
        "RA": "F(at(%s)) && G(%s >= 0)" % (term, x),
        "OV": "F(at(%s) || %s < -64 || %s > 63)" % (term, x, x),
        "RC": "G(F(%s >= 0))" % x,
        "PR": "G(%s < -5 -> F(%s > 0))" % (x, x),
    }[prop]


def spot_of(prop, x, term):
    """The property of ltl_of in Spot's syntax, each atom a quoted proposition named by its text."""
    return {
        "RA": 'F "at(%s)" & G "%s >= 0"' % (term, x),
        "OV": 'F("at(%s)" | "%s < -64" | "%s > 63")' % (term, x, x),
        "RC": 'G F "%s >= 0"' % x,
        "PR": 'G("%s < -5" -> F "%s > 0")' % (x, x),
    }[prop]


HOA_KINDS = [
    ("tgba_neg", True, ["-H"], "rejects"),
    ("nba_neg", True, ["-B", "-H"], "rejects"),
    ("dpa", False, ["-D", "-P", "-H"], "accepts"),
    ("el", False, ["-G", "-D", "-H"], "accepts"),
]


def write_hoa(ltl2tgba, out, prop, name, f, init, x, term, status):
    d = os.path.join(out, "hoa", prop)
    os.makedirs(d, exist_ok=True)
    phi = spot_of(prop, x, term)
    for kind, neg, args, role in HOA_KINDS:
        formula = "!(%s)" % phi if neg else phi
        r = subprocess.run([ltl2tgba] + args + [formula], capture_output=True, text=True, timeout=600)
        if r.returncode != 0 or not r.stdout.startswith("HOA:"):
            status.append(("hoa", prop, name + "." + kind, "skipped", "ltl2tgba rc=%d %s" % (r.returncode, r.stderr.strip()[:200])))
            continue
        with open(os.path.join(d, "%s.%s.hoa" % (name, kind)), "w") as o:
            o.write(r.stdout)
        with open(os.path.join(d, "%s.%s.mucal" % (name, kind)), "w") as o:
            o.write("; LTL-VerP's %s over the program of RA/%s as Spot's automaton (ltl2tgba %s '%s')\n"
                    % (prop, f, " ".join(args), formula))
            o.write('(lts "../../programs/%s.t2")\n' % name)
            if init:
                o.write("(init %s)\n" % init)
            o.write('(automaton "%s.%s.hoa" %s)\n' % (name, kind, role))
        status.append(("hoa", prop, name + "." + kind, "written", role))


def main():
    argv = sys.argv[1:]
    ltl2tgba = None
    if "--spot" in argv:
        i = argv.index("--spot")
        ltl2tgba = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    src = argv[0] if len(argv) > 0 else "benchmarks/LTS/ltl/ltlverp"
    out = argv[1] if len(argv) > 1 else "benchmarks/LTS/mucal/ltlverp"
    status = []
    for spec in [p for q in PROPS for p in (q, q + "-not")]:
        d = os.path.join(out, "buchi", spec)
        os.makedirs(d, exist_ok=True)
        for f in sorted(os.listdir(os.path.join(src, spec))):
            if not f.endswith(".t2"):
                continue
            path = os.path.join(src, spec, f)
            _s, buchi, _p, _t = read_t2(path)
            name = f[: -len(".c.t2")] if f.endswith(".c.t2") else f[:-3]
            if not buchi:
                status.append(("buchi", spec, name, "skipped", "empty BUCHI set"))
                continue
            q = "exists" if spec.endswith("-not") else "forall"
            rel = os.path.relpath(os.path.abspath(path), os.path.abspath(d))
            with open(os.path.join(d, name + ".mucal"), "w") as o:
                o.write("; LTL-VerP's %s/%s with its BUCHI set as a (buchi %s ...) form\n" % (spec, f, q))
                o.write('(lts "%s")\n(buchi %s (at %s))\n' % (rel, q, " ".join(buchi)))
            status.append(("buchi", spec, name, "written", q))
    pd = os.path.join(out, "programs")
    os.makedirs(pd, exist_ok=True)
    for f in sorted(os.listdir(os.path.join(src, "RA"))):
        if not f.endswith(".t2"):
            continue
        name = f[: -len(".c.t2")] if f.endswith(".c.t2") else f[:-3]
        r = project_ra(os.path.join(src, "RA", f))
        if isinstance(r, str):
            status.append(("program", "RA", name, "skipped", r))
            continue
        p0, prog, x, term = r
        with open(os.path.join(pd, name + ".t2"), "w") as o:
            o.write("// The program of LTL-VerP's RA/%s, projected from the product (script/gen_ltlverp_mucal.py);\n" % f)
            o.write("// property variable %s, terminal location %s.\n" % (x, term))
            o.write("START: %s;\nBUCHI: {};\n" % p0)
            for (s, g, u, t) in prog:
                o.write("\nFROM: %s;\n" % s)
                for line in g + u:
                    o.write(line + "\n")
                o.write("TO: %s;\n" % t)
        status.append(("program", "RA", name, "written", "x=%s term=%s" % (x, term)))
        for prop in PROPS:
            pf = os.path.join(src, prop, f)
            if not os.path.exists(pf):
                status.append(("ltl", prop, name, "skipped", "no product file"))
                continue
            _s, _b, pre, _t = read_t2(pf)
            try:
                init = smt_of_pre(pre) if pre else None
            except ValueError as e:
                status.append(("ltl", prop, name, "skipped", "PRE %r: %s" % (pre, e)))
                continue
            d = os.path.join(out, "ltl", prop)
            os.makedirs(d, exist_ok=True)
            with open(os.path.join(d, name + ".mucal"), "w") as o:
                o.write("; LTL-VerP's %s over the program of RA/%s, the PRE of %s/%s as (init ...)\n" % (prop, f, prop, f))
                o.write('(lts "../../programs/%s.t2")\n' % name)
                if init:
                    o.write("(init %s)\n" % init)
                o.write('(ltl "%s")\n' % ltl_of(prop, x, term))
            status.append(("ltl", prop, name, "written", ltl_of(prop, x, term)))
            if ltl2tgba:
                write_hoa(ltl2tgba, out, prop, name, f, init, x, term, status)
    with open(os.path.join(out, "STATUS.tsv"), "w") as o:
        o.write("kind\tspec\tprogram\tstatus\tnote\n")
        for row in status:
            o.write("\t".join(row) + "\n")
    counts = {}
    for row in status:
        counts[(row[0], row[3])] = counts.get((row[0], row[3]), 0) + 1
    print(" ".join("%s_%s=%d" % (k[0], k[1], v) for k, v in sorted(counts.items())), "DONE")


if __name__ == "__main__":
    main()
