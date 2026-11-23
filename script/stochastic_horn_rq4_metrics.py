#!/usr/bin/env python3
"""stochastic_horn_rq4_metrics.py -- the RQ4 metrics of the stochastic Horn evaluation (prob-chc draft, contents/06-evaluation.tex,
"Metrics": depth at which a proof or refutation is found; child attempts per call; accumulated witnesses per
subformula; CAD cells constructed; size of the inductive bounds found; how often a run stops because an integrand
leaves the guarded functions), read from what a run of `main.exe -p qfl -c config/solver/mucyc_stochastic_horn*.json`
prints.

usage: stochastic_horn_rq4_metrics.py [--md] OUT_DIR ERR_DIR [ROWS_TSV]
  OUT_DIR/NAME and ERR_DIR/NAME are one run's stdout and stderr; NAME is <stem>.<config>.<run>.  ROWS_TSV (optional)
  is the driver's row file (name, rc, wall, ...), whose wall clock is used when the phase report is missing.
  Prints one TSV row per run (or, with --md, a Markdown table per run and a summary per stem and config).

What each column is read from (all on stderr unless said otherwise):
  verdict        first line of stdout (valid / invalid / unknown / timeout); empty stdout -> "none"
  wall           `phase-time: ... wall=W` (COAR_PHASE_TIME=1), else the driver's row
  depth          the depth of the last unfolding step printed: `[stochastic-horn] depth N: refine ...`
                 (STOCHASTIC_HORN_TRACE) or `[stochastic-horn profile] depth N refine: ...` (STOCHASTIC_HORN_PROFILE).
                 Under a portfolio the searches alternate one depth each and the lines do not say which search
                 printed them; the last line before the answer is the answering search's step, so `depth` is the
                 depth of the answer for a decided run and the deepest step reached otherwise ("-" without either
                 trace: the plain output does not expose depth).
  steps          number of unfolding steps printed (all searches together)
  frames         `frame sizes [...]` of the last trace line: per frame (newest first), the number of formulas in
                 each predicate's bound, i.e. the size of the candidate inductive bounds at the last depth; the
                 frame a proof used is not printed
  root_chars     characters of the root bounds printed after the last trace line (formula size of the newest frame)
  rnd_attempts   profile counter `rnd_attempt` summed over depths (one per budget attempt at a randomized
                 quantifier, i.e. child attempts at Rnd nodes; the number of calls they belong to is not counted)
  integrate, read, read_linear, read_linear_cell, mbp, cover, itp, sat, split, leq_frame
                 profile counters (calls) summed over the per-depth `refine:` and `frames:` lines, plus the open
                 depth's report when the run was cut (mbp = single-cell projections built;
                 read_linear_cell = cells of the decompositions built to read a bound as a piecewise function)
  decomps        number of `Decomp basis` lines (DECOMP_TRACE: one per full cylindrical decomposition built), and
  max_basis      the largest basis (polynomials over all levels) among them
  closure_stops  occurrences of "closure assumption fails" (an integrand not polynomial in the drawn variable)
  algebraic_stops occurrences of "algebraic pieces are not built" (a reading or an integration bound at a root of
                 degree > 1)
  gave_up        the reason after `note: stochastic Horn search gave up:` (printed only when every search of a
                 portfolio gave up; the reason is the first search's)

From the run report MuCyc prints at every answer (`[stochastic-horn stats] ...` lines, always on; with
COAR_PHASE_TIME=1 also when a run is cut by a termination signal, marked `result=cut` / `status=cut`):
  ans_result     the main run's result (proved / refuted / gave_up / cut); "-" without a report
  ans_search     the search of the portfolio that answered the main run, as INDEX:LEAVES (e.g. 2:weakest)
  ans_depth      the unfolding depth at which it answered
  runs           runs of the search in this solve (the main run, plus the confirmations of a refutation or
                 of a lower bound: labels off_domain_zero, below_point)
  bound_formulas, bound_atoms, bound_polys, bound_maxdeg
                 size of the proved inductive bound (formulas over all predicates, atoms, distinct
                 polynomials, their largest total degree); witness_atoms, witness_polys, witness_maxdeg
                 the same for a refutation's witness
  search_depths  per search of the main run, INDEX:DEPTH (deepest depth stepped)
  search_status  per search of the main run, INDEX:STATUS (answered, gave_up:CLASS, unfinished, cut)
  calls_K, children_K
                 refine calls at nodes of kind K and the child refinements they asked, summed over every run
                 and search (K in Or, And, Ite, Exists, Rnd, Call; Top/Bot nodes are leaves)
  wit_K, witmax_K
                 witnesses taken in at nodes of kind K (Rnd: child witnesses added to the witness cache;
                 And, Call: violations handled by the refinement loop), summed, and the largest number at
                 one node
  stop_closure, stop_algebraic, stop_depth, stop_other
                 searches that stopped for that class of reason (an integrand not polynomial in the drawn
                 variable; a boundary at an algebraic root of degree > 1; the depth bound; anything else)
  tighten_unknown
                 undecided readings inside `tighten` (the bound then stays at 1), CLASS:N summed
  cad_decomps, cad_cells, single_cells
                 full cylindrical decompositions built, their cells (all levels) and single cells built
                 around a model
"""
import os
import re
import sys

COUNTERS = ["rnd_attempt", "integrate", "read", "read_linear", "read_linear_cell", "mbp", "cover", "itp", "sat", "split", "leq_frame"]
RE_TRACE = re.compile(r"^\[stochastic-horn\] depth (\d+): refine ([0-9.]+) s CPU, frame sizes \[(.*)\]")
RE_PROF = re.compile(r"^\[stochastic-horn profile\] depth (\d+) (refine|frames): (.*)$")
RE_OPEN = re.compile(r"^\[stochastic-horn profile\] depth (\d+) open after [0-9.]+s: (.*?); in progress:")
RE_CTR = re.compile(r"([a-z_]+(?:\[[^\]]*\])?) (\d+)/([0-9.]+)s")
RE_WALL = re.compile(r"^phase-time[^:]*: reason=(\S+).* wall=([0-9.]+)")
RE_DECOMP = re.compile(r"Decomp basis [0-9.]+s: (.*)$")
STATS = "[stochastic-horn stats] "
KINDS = ["Or", "And", "Ite", "Exists", "Rnd", "Call"]
CLASSES = ["closure", "algebraic", "depth", "other"]


def kv(text):
    return dict(tok.split("=", 1) for tok in text.split() if "=" in tok)


def per_kind(field):
    """'And:4,Rnd:6' -> {'And': 4, 'Rnd': 6}; '-' -> {}"""
    out = {}
    if field and field != "-":
        for item in field.split(","):
            k, c = item.split(":")
            out[k] = int(c)
    return out


def stats_metrics(lines):
    """the columns read from the `[stochastic-horn stats]` report (the last report of the file wins)"""
    m = {"ans_result": "-", "ans_search": "-", "ans_depth": "-", "runs": 0}
    for c in ["bound_formulas", "bound_atoms", "bound_polys", "bound_maxdeg", "witness_atoms", "witness_polys",
              "witness_maxdeg", "cad_decomps", "cad_cells", "single_cells"]:
        m[c] = ""
    depths, status = [], []
    sums = {}
    maxes = {}
    stops = {c: 0 for c in CLASSES}
    tu = {c: 0 for c in CLASSES}
    for line in lines:
        rest = line[len(STATS):]
        if rest.startswith("cad "):
            d = kv(rest)
            m["cad_decomps"], m["cad_cells"], m["single_cells"] = d["decomps"], d["decomp_cells"], d["single_cells"]
            continue
        d = kv(rest)
        if "label" in d:
            m["runs"] += 1
            if d["label"] == "main":
                m["ans_result"] = d.get("result", "-")
                m["ans_search"], m["ans_depth"] = d.get("search", "-"), d.get("depth", "-")
                for c in ["bound_formulas", "bound_atoms", "bound_polys", "bound_maxdeg", "witness_atoms",
                          "witness_polys", "witness_maxdeg"]:
                    if c in d:
                        m[c] = d[c]
            continue
        if "search" in d:
            if d["run"] == "1":
                depths.append(d["search"] + ":" + d["depth"])
                status.append(d["search"] + ":" + d["status"])
            for f in ["calls", "children", "wit"]:
                for k, c in per_kind(d.get(f)).items():
                    sums[(f, k)] = sums.get((f, k), 0) + c
            for k, c in per_kind(d.get("witmax")).items():
                maxes[k] = max(maxes.get(k, 0), c)
            for k, c in per_kind(d.get("stops")).items():
                stops[k] += c
            for k, c in per_kind(d.get("tighten_unknown")).items():
                tu[k] += c
    m["search_depths"] = ",".join(depths) or "-"
    m["search_status"] = ",".join(status) or "-"
    for f in ["calls", "children", "wit"]:
        for k in KINDS:
            m[f + "_" + k] = sums.get((f, k), 0) if m["runs"] else ""
    for k in KINDS:
        m["witmax_" + k] = maxes.get(k, 0) if m["runs"] else ""
    for c in CLASSES:
        m["stop_" + c] = stops[c] if m["runs"] else ""
    m["tighten_unknown"] = ",".join(f"{c}:{n}" for c, n in tu.items() if n) or ("0" if m["runs"] else "")
    return m


def add_counters(acc, text):
    for name, c, _t in RE_CTR.findall(text):
        base = name.split("[")[0]
        if base in COUNTERS:
            acc[base] = acc.get(base, 0) + int(c)


def metrics(out_path, err_path):
    m = {"verdict": "none", "wall": "", "reason": "", "depth": "-", "steps": 0, "frames": "", "root_chars": "",
         "decomps": 0, "max_basis": 0, "closure_stops": 0, "algebraic_stops": 0, "gave_up": ""}
    try:
        with open(out_path, errors="replace") as f:
            first = f.readline().strip()
        if first:
            m["verdict"] = first.split(",")[0]
    except OSError:
        pass
    ctr = {}
    last_depth = None
    roots = []
    in_roots = False
    open_text = None
    try:
        f = open(err_path, errors="replace")
    except OSError:
        f = []
    stats = []
    for line in f:
        line = line.rstrip("\n")
        if line.startswith(STATS):
            if line[len(STATS):].startswith("run=1 label="):
                stats = []  # a later solve's report (one per query) replaces the earlier one
            stats.append(line)
            continue
        if in_roots and (line.startswith("  root: ") or line.startswith("[stochastic-horn]   root: ")):
            roots.append(line.split("root: ", 1)[1])
            continue
        in_roots = False
        t = RE_TRACE.match(line)
        if t:
            last_depth = int(t.group(1))
            m["steps"] += 1
            m["frames"] = t.group(3)
            roots = []
            in_roots = True
            continue
        p = RE_PROF.match(line)
        if p:
            if p.group(2) == "refine":
                last_depth = int(p.group(1))
                m.setdefault("_prof_steps", 0)
                m["_prof_steps"] += 1
            add_counters(ctr, p.group(3))
            open_text = None
            continue
        o = RE_OPEN.match(line)
        if o:
            open_text = o.group(2)  # cumulative within the open depth: keep only the last one
            last_depth = max(last_depth or 0, int(o.group(1)))
            continue
        w = RE_WALL.match(line)
        if w:
            m["reason"], m["wall"] = w.group(1), w.group(2)
            continue
        d = RE_DECOMP.search(line)
        if d:
            m["decomps"] += 1
            n = sum(int(x) for x in re.findall(r"n=(\d+)", d.group(1)))
            m["max_basis"] = max(m["max_basis"], n)
            continue
        if "closure assumption fails" in line:
            m["closure_stops"] += 1
        if "algebraic pieces are not built" in line:
            m["algebraic_stops"] += 1
        if line.startswith("note: stochastic Horn search gave up: "):
            m["gave_up"] = line[len("note: stochastic Horn search gave up: "):]
    if open_text:
        add_counters(ctr, open_text)
    if m["steps"] == 0:
        m["steps"] = m.pop("_prof_steps", 0)
    m.pop("_prof_steps", None)
    if last_depth is not None:
        m["depth"] = str(last_depth)
    m["root_chars"] = str(sum(len(r) for r in roots)) if roots else ""
    for c in COUNTERS:
        m[c] = ctr.get(c, "")
    m.update(stats_metrics(stats))
    if m["ans_depth"] not in ("-", "") and m["depth"] == "-":
        m["depth"] = m["ans_depth"]
    return m


COLS = ["verdict", "wall", "reason", "depth", "steps", "frames", "root_chars"] + COUNTERS + [
    "decomps", "max_basis", "closure_stops", "algebraic_stops", "gave_up",
    "ans_result", "ans_search", "ans_depth", "runs", "bound_formulas", "bound_atoms", "bound_polys", "bound_maxdeg",
    "witness_atoms", "witness_polys", "witness_maxdeg", "search_depths", "search_status"] + [
    f + "_" + k for f in ["calls", "children", "wit", "witmax"] for k in KINDS] + [
    "stop_" + c for c in CLASSES] + ["tighten_unknown", "cad_decomps", "cad_cells", "single_cells"]


def main():
    args = sys.argv[1:]
    md = False
    if args and args[0] == "--md":
        md, args = True, args[1:]
    if len(args) < 2:
        print(__doc__)
        sys.exit(2)
    out_dir, err_dir = args[0], args[1]
    rows_wall = {}
    if len(args) > 2:
        with open(args[2]) as f:
            for line in f:
                parts = line.rstrip("\n").split("\t")
                if len(parts) >= 3:
                    rows_wall[parts[0]] = parts[2]
    names = sorted(set(os.listdir(err_dir)) | set(os.listdir(out_dir)))
    table = []
    for n in names:
        m = metrics(os.path.join(out_dir, n), os.path.join(err_dir, n))
        if not m["wall"] and n in rows_wall:
            m["wall"] = rows_wall[n] + " (driver)"
        table.append((n, m))
    if not md:
        print("\t".join(["run"] + COLS))
        for n, m in table:
            print("\t".join([n] + [str(m[c]) for c in COLS]))
        return
    print("| run | " + " | ".join(COLS) + " |")
    print("|" + " --- |" * (len(COLS) + 1))
    for n, m in table:
        print("| " + n + " | " + " | ".join(str(m[c]).replace("|", "\\|") for c in COLS) + " |")


if __name__ == "__main__":
    main()
