#!/usr/bin/env python3
"""Classify every fetched Prodigy, Polar and PSI file by the question it asks, as a TSV on stdout.

    python3 -I script/classify_probprog_sets.py benchmarks/pGCL/bounds > OUT.tsv
    python3 -I script/classify_probprog_sets.py --second benchmarks/pGCL/bounds benchmarks/QFL/bounds/qvbs-dtmc-src benchmarks/QHFL > OUT.tsv

The second form classifies the second collection instead (Amber, Absynth, eco-imp, KoAT's probabilistic examples, GuBPI,
the QVBS DTMC models, Exist and ASTNAR), from amber-src/, absynth-src/, ecoimp-src/, koat-prob-src/, gubpi-src/ and
exist-src/ under the first argument, the QVBS directory given second and astnar-src/ under the third, as
script/fetch_benchmarks.sh places them; see second() and second_more() below.  Its rows add the route into CoAR that
fits the files (pGCL/QFL for first-order loops, QHFL for higher-order programs) and the kind of question.

The argument holds prodigy-src/, polar-src/ and psi-src/ as script/fetch_benchmarks.sh prodigy-pgf polar-oopsla22
psi-test places them.  One row per file: tool, path inside its directory, class, and why the file is not turned into
a bound query of CoAR's pGCL (`?Ex [f] <= g`, `?Ex [f] >= g`).  None of the three tools asks such a question:
  * Prodigy decides equality of output distributions with a loop-free program (for every post-expectation, not
    one), computes distributions and posteriors, synthesises invariants and parameters, decides independence, and
    approximates a queried probability or expectation whose value the file does not give;
  * Polar computes moments of the n-th iterate of a loop as closed forms in n, with the goals given on the command
    line, and most of its loops are `while true`, whose weakest preexpectation is 0 in pGCL;
  * PSI computes the exact normalised posterior of a program in its own language (functions, tuples, arrays,
    continuous distributions); the Colorado `.imp` originals ask `estimateProb(...)`, a probability with no threshold.
The features listed for a PSI program are found by keyword, not parsed.  Nothing is translated or solved.
"""
import os, re, sys
if sys.argv[1] == "--second":
    import importlib.util
    _spec = importlib.util.spec_from_file_location(
        "gen_probprog_pgcl", os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen_probprog_pgcl.py"))
    G = importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(G)
    sys.argv = sys.argv[1:]
root = sys.argv[1]
rows = []
def add(tool, path, cls, reason):
    rows.append((tool, path, cls, reason))


def files(P):
    for d, _, fs in sorted(os.walk(P)):
        for f in sorted(fs):
            yield os.path.join(d, f), os.path.relpath(os.path.join(d, f), P)


def second(root, qvbs):
    """The second collection.  A file's class is the question it asks; `translated` marks the Amber and Absynth files
    script/gen_probprog_pgcl.py turns into queries (its own checks decide, called here), and the reason column says
    why every other file is not:
      * Amber: AST, PAST or non-AST by directory (ast/, past/, non-ast/, also under cav/ and tests/benchmarks/); the
        other directories (old/, paper1-3, rvs/, symb/) carry no verdict, so their question is not stated;
      * Absynth, eco-imp, KoAT: infer an upper bound on the expected cost; a file states a bound only in a comment, and
        Absynth's BOUNDS table lists the ones that do (eco-imp's comments give an asymptotic order only);
      * GuBPI: guaranteed lower and upper bounds on the posterior, per interval of a histogram the file configures;
        its ProbEstimation programs ask estimateProb(..), a probability with no threshold;
      * QVBS: each property asks a value (a probability or an expected reward), whose reference results index.json
        gives; none states a threshold."""
    P = os.path.join(root, "amber-src")
    for p, rel in files(P):
        kind = os.path.basename(os.path.dirname(p))
        if rel == "LICENSE":
            add("amber", rel, "not-a-program", "licence")
            continue
        q = {"ast": "ast", "past": "past", "non-ast": "non-ast"}.get(kind)
        if q is None:
            add("amber", rel, "unlabelled", "a Prob-solvable loop in a directory that states no verdict (%s)" % os.path.dirname(rel))
            continue
        try:
            G.amber_program(open(p, encoding="utf-8").read())
            add("amber", rel, q + ":translated", "AST from the initial assignments, ?Ex [1] >= 1 (expected %s; duplicates are written once)"
                % ("not valid" if q == "non-ast" else "valid"))
        except G.Refuse as e:
            add("amber", rel, q + ":refused", str(e))
    P = os.path.join(root, "absynth-src")
    for p, rel in files(P):
        if not rel.endswith(".imp"):
            add("absynth", rel, "not-a-program", "README or run script")
        elif rel[len("demo/"):] in G.BOUNDS:
            add("absynth", rel, "cost-bound:translated", "the comment states it: " + G.BOUNDS[rel[len("demo/"):]][0]
                + ("; the same program as examples/no_loop.imp, written once" if rel == "demo/linear/no_loop.imp" else ""))
        else:
            add("absynth", rel, "bound-inference", "infer an upper bound on the expected cost: no bound given")
    P = os.path.join(root, "ecoimp-src")
    for p, rel in files(P):
        if rel == "LICENSE":
            add("ecoimp", rel, "not-a-program", "licence")
            continue
        m = re.search(r"Upper Bound:\s*(.*)", open(p, encoding="utf-8").read())
        add("ecoimp", rel, "bound-inference", "infer an upper bound on the expected cost: no bound given"
            + ("; the comment gives the order %s only" % m.group(1).strip() if m else "")
            + ("; Absynth's program, re-encoded" if rel.startswith("examples/NCH-18/") else ""))
    P = os.path.join(root, "koat-prob-src")
    for p, rel in files(P):
        if rel.endswith(".koat"):
            add("koat-prob", rel, "bound-inference", "GOAL EXPECTEDCOMPLEXITY: infer an upper bound on the expected runtime; no bound given")
        else:
            add("koat-prob", rel, "copy", "the same program in the .imp format KoAT's evaluation gave %s" % rel.split("/")[0][len("input_"):])
    P = os.path.join(root, "gubpi-src")
    for p, rel in files(P):
        if rel.endswith(".spcf"):
            add("gubpi", rel, "posterior-bounds", "guaranteed bounds on the posterior per histogram interval: a value, no threshold")
        elif rel.endswith(".i") or rel.endswith(".prp"):
            add("gubpi", rel, "colorado-original", "the PLDI 2013 program or its estimateProb(..) list: a probability with no threshold")
        elif rel.endswith(".psi"):
            add("gubpi", rel, "psi-copy", "the PSI original of a Discrete program")
        else:
            add("gubpi", rel, "not-a-program", "licence, README or expected output")
    import json
    for p, rel in files(qvbs):
        if rel.endswith("index.json"):
            props = json.load(open(p, encoding="utf-8"), parse_int=str).get("properties", [])  # some reference values are exact integers of thousands of digits
            add("qvbs-dtmc", rel, "metadata", "parameters, properties (%s) and reference values"
                % ", ".join(sorted({x.get("type", "?") for x in props})))
        elif re.search(r"\.(prism|jani|pm|pgcl)$", rel):
            add("qvbs-dtmc", rel, "model", "a DTMC; its properties ask values, with no threshold")
        elif rel.endswith(".props") or rel.endswith(".prctl"):
            add("qvbs-dtmc", rel, "properties", "P=? and R=? queries: values, with no threshold")
        else:
            add("qvbs-dtmc", rel, "not-a-program", "README (licence)")


def second_more(root, qhfl):
    """Exist and ASTNAR, added to the second collection.
      * Exist: one file, ex_prog.py, holds the programs; each program asks an exact invariant (wp itself) and, for some
        preexpectations, a sub-invariant (preE <= wp), which script/gen_probprog_pgcl.py writes as pGCL queries;
      * ASTNAR: two examples.md files list higher-order terms with continuous sampling; the questions are AST and a
        lower bound on the probability of termination."""
    P = os.path.join(root, "exist-src")
    for p, rel in files(P):
        if rel == "ex_prog.py":
            add("exist", rel, "exact-and-sub-invariants:translated", "the 18 loops; the paper's exact invariants (16 stated) and its 33 sub-invariant rows")
        elif rel.startswith("configuration_files/"):
            add("exist", rel, "configuration", "a program's probabilities, guard, loop body and postexpectation (and preexpectations)")
        else:
            add("exist", rel, "not-a-program", "README or program list")
    P = os.path.join(qhfl, "astnar-src")
    for p, rel in files(P):
        if rel.endswith("examples.md"):
            n = sum(1 for l in open(p, encoding="utf-8") if l.startswith("## ") and "References" not in l)
            add("astnar", rel, "ast" if rel.startswith("astnar/") else "termination-lower-bound",
                "%d terms; translatable to QHFL (expectation mode, a lower bound on the probability of termination), "
                "whose smallest instance did not answer within 60 s, so none is translated" % n)
        else:
            add("astnar", rel, "not-a-program", "README or licence")


# The route each tool's files would take into CoAR (the language that fits them, whatever the question) and the
# question kind, columns 5 and 6.  The ICFP 2024 paper (Kura, Unno) compared against Absynth, eco-imp, Amber, GuBPI
# and ASTNAR.
ROUTE = {"amber": ("pGCL/QFL", "AST, PAST or non-AST"), "absynth": ("pGCL/QFL", "expected-cost upper bound"),
         "ecoimp": ("pGCL/QFL", "expected-cost upper bound"), "koat-prob": ("pGCL/QFL", "expected-runtime upper bound"),
         "gubpi": ("QHFL", "posterior probability bounds"), "qvbs-dtmc": ("QFL (finite-state)", "probability or expected reward value"),
         "exist": ("pGCL/QFL", "expectation equal to (or at least) a closed form"),
         "astnar": ("QHFL", "AST; lower bound on the probability of termination")}


if "G" in globals():
    second(sys.argv[1], sys.argv[2])
    second_more(sys.argv[1], sys.argv[3])
    print("tool\tfile\tclass\treason\troute\tquestion")
    for r in rows:
        route, q = ROUTE[r[0]]
        if r[2] == "not-a-program" or r[2] == "configuration":
            route, q = "-", "-"
        elif r[0] == "gubpi" and r[2] in ("colorado-original",):
            route, q = "pGCL/QFL", "probability of an event (estimateProb), no threshold"
        elif r[0] == "gubpi" and r[2] == "psi-copy":
            route = "pGCL/QFL"
        print("\t".join(r + (route, q)))
    sys.exit(0)
P = os.path.join(root, "prodigy-src")
for d, _, fs in os.walk(P):
    for f in sorted(fs):
        rel = os.path.relpath(os.path.join(d, f), P)
        if not f.endswith(".ppy"):
            add("prodigy", rel, "not-a-program", "licence or README")
            continue
        txt = open(os.path.join(d, f), encoding="utf-8").read()
        first = txt.split("\n", 1)[0]
        parts = rel.split("/")
        cat = parts[1]
        if "invariants" in parts or (parts[2:3] == ["loop_free"] and cat == "equivalence" and f.endswith("2.ppy")):
            add("prodigy", rel, "auxiliary", "the loop-free counterpart (or second program) another file is compared with; asks nothing itself")
        elif cat == "equivalence":
            add("prodigy", rel, "equivalence", "is the output distribution equal to a loop-free program's, at every input: an equality for every post-expectation, not one bound")
        elif cat == "template_parameter_synthesis":
            add("prodigy", rel, "parameter-synthesis", "which parameter values make the program equivalent to its loop-free template: a synthesis question")
        elif cat == "inference":
            add("prodigy", rel, "inference", "compute the (posterior) output distribution: a value, no bound to check")
        elif cat == "independence":
            add("prodigy", rel, "independence", "are two output variables independent: not an expectation bound")
        elif cat == "invariant_synthesis":
            add("prodigy", rel, "invariant-synthesis", "synthesise an expected-visiting-time invariant: a synthesis question")
        elif cat == "lower_bounds":
            q = re.findall(r"^query .*", txt, re.M)
            add("prodigy", rel, "value-query" if q else "distribution",
                ("approximate %s from below or between two bounds: a value, no bound given" % "; ".join(x.strip() for x in q)) if q
                else "the lower-bound modes approximate the whole output distribution: a value, no bound given")
        else:
            add("prodigy", rel, "unclassified", "?")
P = os.path.join(root, "polar-src")
for d, _, fs in os.walk(P):
    for f in sorted(fs):
        rel = os.path.relpath(os.path.join(d, f), P)
        if rel == "LICENSE":
            add("polar", rel, "not-a-program", "licence")
            continue
        txt = open(os.path.join(d, f), encoding="utf-8").read()
        loops = re.findall(r"^\s*while\s+(.*?):?\s*$", txt, re.M)
        if not loops:
            cls = "loop-free"
        elif all(l.strip().rstrip(":").strip() == "true" for l in loops):
            cls = "while-true"
        else:
            cls = "guarded-loop"
        add("polar", rel, cls, "moments E(x^k) after n iterations as a closed form in n, goals given on the command line (none in the file)"
            + ("; a `while true` loop never terminates, so its pGCL wp is 0" if cls == "while-true" else ""))
P = os.path.join(root, "psi-src")
cont = re.compile(r"\b(gauss|uniform|beta|gamma|exponential|laplace|cauchy|studentT|weibull|rayleigh|pareto|chiSquared|logNormal)\(")
for d, _, fs in os.walk(P):
    for f in sorted(fs):
        rel = os.path.relpath(os.path.join(d, f), P)
        if f.endswith(".psi"):
            txt = open(os.path.join(d, f), encoding="utf-8", errors="replace").read()
            feats = [n for n, b in (("expected-comment", "expected" in txt), ("continuous", bool(cont.search(txt))),
                                    ("observe", "observe" in txt), ("loop", bool(re.search(r"\b(while|repeat|for)\b", txt))))
                     if b]
            add("psi", rel, "psi-program", "the exact normalised posterior of main's result, in PSI's own language (functions, tuples, arrays); features: " + (",".join(feats) or "-"))
        elif f.endswith(".imp"):
            add("psi", rel, "colorado-imp", "the PLDI 2013 Colorado original; estimateProb(...) asks a probability, with no threshold")
        else:
            add("psi", rel, "not-a-program", "licence, data, expected output or script")
print("tool\tfile\tclass\treason")
for r in rows:
    print("\t".join(r))
