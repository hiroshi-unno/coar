#!/usr/bin/env python3
"""Turn the pGCL benchmarks of cegispro2 and Caesar into bound queries of CoAR's pGCL (`-p pgcl`).

    python3 -I script/gen_mrwth_pgcl.py CEGISPRO2_BENCH CAESAR_EXAMPLES OUT_DIR

CEGISPRO2_BENCH is cegispro2's `cegispro2/benchmarks/` directory and CAESAR_EXAMPLES Caesar's `pgcl/examples/`
directory (both fetched by script/fetch_benchmarks.sh).  OUT_DIR receives `cegispro2/<stem>_<k>.pgcl`, one per
property line of a cegispro2 file, `caesar/<stem>.pgcl`, one per Caesar example, and `refused.tsv` with the
inputs that were not translated and why.  Nothing is solved.

Both tools read the same pGCL dialect (the `probably` parser), which CoAR's pGCL grammar shares, so a program
is kept as written except for three things: a categorical assignment `x := e1 : p1 + ...` becomes nested
binary choices (CoAR's pGCL has no categorical assignment), a bounded declaration `nat x [a,b];` loses its bounds (CoAR has no
bounded declaration; the bounds become a condition on the initial state, below), and the question, which the
tools take from the command line recorded in a header comment, is appended as a query.

THE QUESTIONS.
  * cegispro2, `TACAS23/`: `# benchmarks/TACAS23/F --post "f" --prop "[G1]*e1 + ... + [Gn]*en"`.  The tool
    proves wp[C](f) <= prop where a state satisfying no guard Gi is given the bound infinity (its `--prop` help
    text).  A state with bound infinity asks nothing, so the program is run only where some Gi and the declared
    bounds hold, `if (R) { C } else { while (true) { skip } }`, whose preexpectation is 0 elsewhere, and the
    query is `?Ex [f] <= prop`.  A property with a term that has no guard asks at every state.
  * cegispro2, `TACAS23_ABSYNTH/` (`--invarianttype past --initialstates "[G]"`) asks positive almost-sure
    termination (PAST) from the states G: a finite expected number of loop iterations.  It is asked exactly, as
    `?Ert [0] < \\infty` with a `tick(1)` at the head of every loop body (`count_iterations`) and `skip` outside G
    (expected runtime 0 there); the program's own ticks are non-negative constants, which change the expected
    runtime by at most a constant factor and so not its finiteness.  A property line continued on the next
    comment line (crowds.pgcl's `#--prop`) is read as one line.
  * cegispro2, `TACAS23_EXIST/`: the files' header lines name several properties, and not always the one that was
    run, so the question is taken from upstream's runner for that table,
    `scripts/TACAS23/table_exist/run_cegispro_benchmarks_exist.py` (read as text, never run): one
    `(file, post, prop)` per file, run with `--invarianttype sub --nocdb`.  A sub-invariant proves the lower bound
    prop <= wp[C](f), where a state satisfying no guard of prop is given the bound 0 (`--prop`'s help text), which
    is what the sum of guarded terms is worth there anyway; so the query is `?Ex [f] >= prop` at every state.
    Bounded declarations restrict the initial states as for the other files, here by the factor
    `[R]*(prop)`: a lower bound of 0 asks nothing, while the `abort` branch used for an upper bound would give
    wp 0 outside R and so ask prop <= 0 there.
  * Caesar: `// ARGS: --encoding E --calculus K --post f --pre g`.  For E = `encode-k-induction` or
    `encode-bmc` the bound is wp[C](f) <= g or ert[C](f) <= g (K = wp, ert), and g <= wlp[C](f) (K = wlp), each
    at every initial state (pgcl2heyvl's `encode_k_ind`: direction up for wp and ert, down for wlp).  They become
    `?Ex [f] <= g`, `?Ert [f] <= g` and `?Ex [f] >= g cwlp`; cwlp is wlp on a program without `observe`, since
    wlp[C](1) = 1 there.  A summand `[not G]*\\infty` of an upper bound g restricts the question to G, as above.
    E = `encode-ast` asks almost-sure termination, `?Ex [1] >= 1`.  The three proof-rule encodings ask what the
    rule concludes: `encode-past-rule` (Chakarov et al.) PAST, asked exactly as above;
    `encode-ost-rule` (the optional stopping theorem) invariant <= wp[C](post), `?Ex [post] >= invariant`; and
    `encode-omega-invariant` over ert, sup_n I_n <= ert[C](post), where the program does not declare the chain's
    index n: test_omega's `[x <= n] * x` has supremum x, `?Ert [post] >= x`.  Another encoding is refused.
"""
import os
import re
import shlex
import sys

ABORT = "while (true) { skip }"
CATEGORICAL = re.compile(r"^(\s*)([A-Za-z_][A-Za-z_0-9]*)\s*:=\s*([^;{}\[\]]*:[^;{}\[\]]*);?\s*$")


def expand_categorical(line):
    """`x := e1 : p1 + ... + en : pn;` (probably's categorical assignment, which CoAR's pGCL lacks) as nested
    binary choices {x := e1}[p1/r1]{...} with r_i = 1 - p1 - ... - p_(i-1): each e_i gets weight p_i exactly."""
    m = CATEGORICAL.match(line)
    if not m:
        return line
    from fractions import Fraction
    ind, x, rhs = m.groups()
    arms = []
    for t in top_level_terms(rhs):
        e, _, p = t.rpartition(":")
        arms.append((e.strip(), Fraction(p.strip().replace(" ", ""))))
    if sum(p for _, p in arms) != 1:
        raise Refuse("a categorical assignment whose weights do not sum to 1")

    def chain(k, rest):
        e, p = arms[k]
        if k == len(arms) - 1:
            return "%s := %s" % (x, e)  # a block's content: `{{x := e}}` would be a block inside a block
        q = p / rest
        return "{%s := %s}[%d/%d]{%s}" % (x, e, q.numerator, q.denominator, chain(k + 1, rest - p))

    return ind + chain(0, Fraction(1))
DECL = re.compile(r"^\s*(nat|int|real|bool|const|rparam|nparam)\b")
BOUNDED = re.compile(r"^(\s*nat\s+([A-Za-z_][A-Za-z_0-9]*))\s*\[\s*([^,\]]+)\s*,\s*([^\]]+)\]\s*;")


class Refuse(Exception):
    pass


def split_program(text):
    """(declarations, bound conditions, body, comment lines) of a program, header comments dropped."""
    decls, conds, body, comments = [], [], [], []
    in_body = False
    for line in text.split("\n"):
        s = line.strip()
        if not in_body:
            if s.startswith("#") or s.startswith("//") or s == "":
                if s.startswith("#P") or s.startswith("# P"):
                    comments.append(s)
                continue
            if DECL.match(line):
                m = BOUNDED.match(line)
                if m:
                    decls.append(m.group(1) + ";")
                    conds.append("%s <= %s & %s <= %s" % (m.group(3).strip(), m.group(2), m.group(2), m.group(4).strip()))
                else:
                    decls.append(line.rstrip())
                continue
            in_body = True
        body.append(expand_categorical(line.rstrip()))
    while body and body[-1].strip() == "":
        body.pop()
    if any(DECL.match(l) for l in body):
        raise Refuse("a declaration after the first statement")
    return decls, conds, body, comments


def top_level_terms(expr):
    """Split an expectation at its top-level '+'."""
    terms, depth, cur = [], 0, ""
    for ch in expr:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == "+" and depth == 0:
            terms.append(cur.strip())
            cur = ""
        else:
            cur += ch
    terms.append(cur.strip())
    return terms


GUARDED = re.compile(r"^\[(.*)\]\s*\*\s*(.+)$", re.S)


def guard_of(term):
    m = GUARDED.match(term)
    if not m:
        return None
    g = m.group(1)
    depth = 0
    for ch in g:  # the bracket must close at the end, not inside
        depth += ch == "["
        depth -= ch == "]"
        if depth < 0:
            return None
    return g, m.group(2)


WHILE_OPEN = re.compile(r"^(\s*)while\s*\(.*\)\s*\{")
CONST_TICK = re.compile(r"^\s*tick\s*\(\s*[0-9]+(\.[0-9]+)?\s*\)\s*;?\s*(#.*)?$")


def count_iterations(body):
    """`body` with `tick(1);` at the head of every loop body, so that the expected runtime counts the loop iterations
    (each loop opens its body on its own line in these files).  The program's own ticks must be non-negative
    constants: then the expected runtime of the result is between the expected number of iterations and a constant
    times it, so its finiteness is positive almost-sure termination."""
    out = []
    for line in body:
        code = line.split("#", 1)[0]
        if re.match(r"^\s*tick\b", code) and not CONST_TICK.match(line):
            raise Refuse("a tick whose cost is not a non-negative constant, under a PAST question: %r" % line.strip())
        out.append(line)
        if re.match(r"^\s*while\b", code):
            m = WHILE_OPEN.match(code)
            if not m:
                raise Refuse("a loop whose body does not open on its own line: %r" % line.strip())
            out.append(m.group(1) + "\ttick(1);")
    return out


def emit(decls, body, restrict, query, comments, header, otherwise=ABORT):
    """The output file.  `restrict` limits the question to the initial states it allows: the program runs there and
    `otherwise` elsewhere, which must make the query hold trivially there (abort, preexpectation 0, under an upper
    bound; skip, preexpectation 1, under almost-sure termination)."""
    out = header
    out += "".join("# %s\n" % c.lstrip("# ") for c in comments)
    out += "\n".join(decls) + "\n\n"
    if restrict:
        out += "if (%s) {\n%s\n} else {\n\t%s\n}\n" % (" & ".join("(%s)" % r for r in restrict),
                                                     "\n".join("\t" + l for l in body), otherwise)
    else:
        out += "\n".join(body) + "\n"
    return out + "\n" + query + "\n"


EXIST_RUNNER = os.path.join("scripts", "TACAS23", "table_exist", "run_cegispro_benchmarks_exist.py")


def exist_questions(cp2):
    """{file name: (post, prop)} from the `exist_benchmarks` list of upstream's TACAS23_EXIST runner, read with
    `ast` (the runner is never executed).  Each entry is `(prefix + "NAME.pgcl", post, prop)`.  The runner must run
    them as sub-invariants (lower bounds) without cdb in its first loop, the one the paper's table reports."""
    import ast
    path = os.path.join(cp2, EXIST_RUNNER)
    if not os.path.isfile(path):
        return None
    text = open(path, encoding="utf-8").read()
    first_loop = text.split("--nocdb", 1)[0]
    if "--invarianttype sub" not in first_loop:
        sys.exit("gen_mrwth_pgcl: %s: the first run is not --invarianttype sub ... --nocdb" % path)
    out = {}
    for node in ast.walk(ast.parse(text)):
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "exist_benchmarks"
                                                for t in node.targets):
            for elt in node.value.elts:
                prog, post, prop = elt.elts
                name = prog.right.value if isinstance(prog, ast.BinOp) else prog.value
                if name in out:
                    sys.exit("gen_mrwth_pgcl: %s names %s twice" % (path, name))
                out[os.path.basename(name)] = (post.value, prop.value)
    if not out:
        sys.exit("gen_mrwth_pgcl: no exist_benchmarks list in %s" % path)
    return out


def exist_task(path, rel, questions):
    """The TACAS23_EXIST file at PATH as the lower-bound query its runner entry asks."""
    if questions is None:
        raise Refuse("upstream's runner %s, which states the question, is not present" % EXIST_RUNNER)
    base = os.path.basename(path)
    if base not in questions:
        raise Refuse("no entry in upstream's runner %s" % EXIST_RUNNER)
    post, prop = questions[base]
    decls, conds, body, comments = split_program(open(path, encoding="utf-8").read())
    bound = "[%s]*(%s)" % (" & ".join("(%s)" % c for c in conds), prop) if conds else prop
    header = ("# Generated by script/gen_mrwth_pgcl.py from cegispro2 %s, the question of upstream's runner\n"
              "#   %s: (\"%s\", \"%s\", \"%s\"), run with --invarianttype sub --nocdb\n"
              "# Question: prop <= wp[C](post) at every state, prop 0 where no guard holds (cegispro2's --prop)%s.\n"
              % (rel, EXIST_RUNNER, base, post, prop,
                 "; the declared bounds restrict the initial states" if conds else ""))
    return emit(decls, body, [], "?Ex [%s] >= %s" % (post, bound), comments, header)


def cegispro2_tasks(path, rel, questions=None):
    text = open(path, encoding="utf-8").read()
    base = os.path.basename(path)
    sub = os.path.basename(os.path.dirname(path))
    if sub == "TACAS23_ABSYNTH":
        return [absynth_task(path, rel, text)]
    if sub == "TACAS23_EXIST" or "TACAS23_EXIST" in rel:
        return [exist_task(path, rel, questions)]
    decls, conds, body, comments = split_program(text)
    tasks = []
    # a property line continued on the next comment line (`#--prop ...`; crowds.pgcl) is read as one line
    for line in re.sub(r"\n#(\s*--)", r" \1", text).split("\n"):
        m = re.match(r"^#\s*benchmarks/(\S+)\s+(.*)$", line)
        if not m or os.path.basename(m.group(1)) != base:
            continue
        try:
            args = shlex.split(m.group(2))
        except ValueError:
            continue
        opts = {}
        i = 0
        while i < len(args):
            if args[i].startswith("--"):
                if i + 1 < len(args) and not args[i + 1].startswith("--"):
                    opts[args[i][2:]] = args[i + 1]
                    i += 2
                else:
                    opts[args[i][2:]] = True
                    i += 1
            else:
                i += 1
        if "post" not in opts or "prop" not in opts:
            continue
        if opts.get("invarianttype", "super") != "super":
            raise Refuse("invariant type %s" % opts["invarianttype"])
        prop = opts["prop"]
        guards = []
        for t in top_level_terms(prop):
            g = guard_of(t)
            if g is None:
                guards = None
                break
            guards.append(g[0])
        restrict = list(conds)
        if guards:
            restrict.append(" || ".join("(%s)" % g for g in guards) if len(guards) > 1 else guards[0])
        header = ("# Generated by script/gen_mrwth_pgcl.py from cegispro2 %s, the property line\n#   %s\n"
                  "# Question: wp[C](post) <= prop at every state some guard of prop allows (cegispro2's --prop).\n"
                  % (rel, line.strip()))
        tasks.append(emit(decls, body, restrict, "?Ex [%s] <= %s" % (opts["post"], prop), comments, header))
    if not tasks:
        raise Refuse("no property line for this file")
    return tasks


def absynth_task(path, rel, text):
    """A TACAS23_ABSYNTH file (`--invarianttype past --initialstates "[G]"`): cegispro2 proves positive almost-sure
    termination from the states satisfying G, a finite expected runtime.  The file asks it exactly,
    `?Ert [0] < \\infty` with one tick per loop iteration (`count_iterations`): the program runs where G and the
    declared bounds hold and `skip` (expected runtime 0) elsewhere."""
    m = re.search(r'--invarianttype\s+past\b.*--initialstates\s+"\[(.*)\]"', text.split("\n", 1)[0])
    if not m:
        raise Refuse("a TACAS23_ABSYNTH file without --invarianttype past and --initialstates on its first line")
    decls, conds, body, comments = split_program(text)
    header = ("# Generated by script/gen_mrwth_pgcl.py from cegispro2 %s, whose first line is\n#   %s\n"
              "# cegispro2's question is positive almost-sure termination (a finite expected runtime) from the initial\n"
              "# states [%s]; asked exactly: a tick(1) heads every loop body, so ert[C](0) is the expected number of\n"
              "# iterations, and the query is its finiteness.  No result table read states the answer.\n"
              % (rel, text.split("\n", 1)[0].strip(), m.group(1)))
    return emit(decls, count_iterations(body), list(conds) + [m.group(1)], "?Ert [0] < \\infty", comments, header,
                otherwise="skip")


INF = re.compile(r"^\[(.*)\]\s*\*\s*\\{1,2}infty$")


def caesar_task(path, rel):
    text = open(path, encoding="utf-8").read()
    m = re.search(r"^//\s*ARGS:\s*(.*)$", text, re.M)
    if not m:
        raise Refuse("no ARGS line")
    args = shlex.split(m.group(1))
    opts = {}
    for i in range(0, len(args) - 1):
        if args[i].startswith("--"):
            opts[args[i][2:]] = args[i + 1]
    enc = opts.get("encoding")
    decls, conds, body, comments = split_program(text)
    header = "# Generated by script/gen_mrwth_pgcl.py from Caesar %s, whose ARGS line is\n#   %s\n" % (rel, m.group(0).strip())
    restrict = list(conds)
    if enc == "encode-ast":
        return emit(decls, body, restrict, "?Ex [1] >= 1", comments,
                    header + "# Question: almost-sure termination, wp[C](1) >= 1 at every state.\n")
    if enc == "encode-past-rule":
        # Chakarov et al.'s rule proves positive almost-sure termination, asked exactly: one tick per iteration
        return emit(decls, count_iterations(body), restrict, "?Ert [0] < \\infty", comments,
                    header + "# Question: positive almost-sure termination at every state, a finite expected number of loop\n"
                    "# iterations (a tick(1) heads every loop body): ert[C](0) < \\infty.\n")
    if enc == "encode-ost-rule" and opts.get("post") and opts.get("invariant"):
        # the optional stopping theorem rule (Hark et al., POPL 2020) concludes invariant <= wp[C](post)
        return emit(decls, body, restrict, "?Ex [%s] >= %s" % (opts["post"], opts["invariant"]), comments,
                    header + "# Question: the rule's conclusion, invariant <= wp[C](post) at every state.\n")
    if enc == "encode-omega-invariant" and opts.get("calculus") == "ert" and opts.get("post") and \
            opts.get("invariant") == "[x <= n] * x":
        # an omega-invariant I_n with I_n <= Phi(I_(n-1)) concludes sup_n I_n <= lfp Phi = ert[C](post); n is the
        # chain's index, not a program variable, and sup_n [x <= n] * x = x
        return emit(decls, body, restrict, "?Ert [%s] >= x" % opts["post"], comments,
                    header + "# Question: the rule's conclusion, sup_n [x <= n] * x = x <= ert[C](post) at every state.\n")
    if enc not in ("encode-k-induction", "encode-bmc"):
        raise Refuse("encoding %s asks a question or uses a rule CoAR's pGCL cannot state" % enc)
    calc, post, pre = opts.get("calculus"), opts.get("post"), opts.get("pre")
    if not (calc and post and pre):
        raise Refuse("ARGS without calculus, post or pre")
    if "infty" in pre:
        if calc == "wlp":
            raise Refuse("an infinite lower bound")
        kept = []
        for t in top_level_terms(pre):
            mi = INF.match(t)
            if mi:
                restrict.append("not (%s)" % mi.group(1))
            elif "infty" in t:
                raise Refuse("infinity in a bound outside the form [G]*\\infty")
            else:
                kept.append(t)
        pre = " + ".join(kept) if kept else "0"
    if calc == "wp":
        q, what = "?Ex [%s] <= %s" % (post, pre), "wp[C](post) <= pre"
    elif calc == "ert":
        q, what = "?Ert [%s] <= %s" % (post, pre), "ert[C](post) <= pre"
    elif calc == "wlp":
        q, what = "?Ex [%s] >= %s cwlp" % (post, pre), "pre <= wlp[C](post)"
    else:
        raise Refuse("calculus %s" % calc)
    return emit(decls, body, restrict, q, comments,
                header + "# Question: %s at every initial state (pgcl2heyvl's encoding direction).\n" % what)


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    cp2, caesar, out = sys.argv[1:]
    refused, n = [], 0
    questions = exist_questions(cp2)
    for sub in ("cegispro2", "caesar"):
        os.makedirs(os.path.join(out, sub), exist_ok=True)
    for dirpath, _, files in sorted(os.walk(cp2)):
        for f in sorted(files):
            if not f.endswith(".pgcl"):
                continue
            p = os.path.join(dirpath, f)
            rel = os.path.relpath(p, cp2)
            try:
                tasks = cegispro2_tasks(p, rel, questions)
            except Refuse as e:
                refused.append(("cegispro2/" + rel, str(e)))
                continue
            stem = rel[:-5].replace("/", "__")
            for k, t in enumerate(tasks):
                with open(os.path.join(out, "cegispro2", "%s_%d.pgcl" % (stem, k)), "w", encoding="utf-8") as fh:
                    fh.write(t)
                n += 1
    for f in sorted(os.listdir(caesar)):
        if not f.endswith(".pgcl"):
            continue
        try:
            t = caesar_task(os.path.join(caesar, f), f)
        except Refuse as e:
            refused.append(("caesar/" + f, str(e)))
            continue
        with open(os.path.join(out, "caesar", f), "w", encoding="utf-8") as fh:
            fh.write(t)
        n += 1
    with open(os.path.join(out, "refused.tsv"), "w", encoding="utf-8") as fh:
        for r, why in refused:
            fh.write("%s\t%s\n" % (r, why))
    print("written %d, refused %d" % (n, len(refused)))


if __name__ == "__main__":
    main()
