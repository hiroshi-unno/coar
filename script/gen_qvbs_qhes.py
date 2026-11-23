#!/usr/bin/env python3
"""Translate three Quantitative Verification Benchmark Set models into stochastic Horn clause problems (.qhes).

The models are fetched, never shipped (script/fetch_benchmarks.sh qvbs-mdp puts them under benchmarks/QFL/bounds/qvbs-mdp/):
the MDPs cdrive.2.jani (CDrive2) and tireworld.17.jani (TireWorld) and the DTMC haddad-monmege.pm, which AdjointPDR
(Kori, Ascari, Bonchi, Bruni, Gori and Hasuo, CAV 2023, Tables 1-2) evaluates with the thresholds listed in INSTANCES
below.  One .qhes per (model, threshold) goes into the ignored benchmarks/QFL/bounds/qvbs-mdp-qhes/, with a manifest.

The JANI subset read: an `mdp` or `dtmc` with one automaton of one location, bounded integer variables with initial
values, no constants, edges whose guard is built from the variables, integer literals, `=`, `!=`, `<`, `<=`, `>`, `>=`,
`+`, `-`, `*`, conjunction, disjunction and negation, and whose destinations carry literal probabilities and
assignments of such expressions; one property `filter(min|max, Pmax=? [true U target], initial)` (Pmin and other
operators are refused by name).  The PRISM model is read by script/gen_pric3_qhes.py's parser after its open constants
are given values (N and p as AdjointPDR chose them) and its "Target" label is renamed "goal".  The encoding is that
script's (one function over the variables, `max` over the enabled edges of an MDP, a uniform draw with threshold `if`s
for a probabilistic choice, the variables' ranges as its domain).

Exact values (the file-name verdict compares the threshold with them):
- MDPs: a policy is chosen by floating-point value iteration (among the actions within 1e-9 of the best, one that
  moves closer to the target in the graph of such actions), its value is computed exactly in rationals by solving the
  induced chain one strongly connected component at a time, and the result is checked to satisfy the Bellman
  optimality equation exactly at every reachable state.  A policy's value is at most Pmax, and a fixpoint of the
  optimality operator is at least its least fixpoint, which is Pmax: so the checked value is Pmax exactly.
- Haddad-Monmege: from x < N, P(x) = 2^-x + (1 - 2^-x) P(N); from x > N, P(x) = (1 - 2^-(2N-x)) P(N); then
  P(N) = p P(N-1) + (1-p) P(N+1) gives P(N) 2^-(N-1) = p 2^-(N-1), i.e. the value is exactly p for every N.  The same
  exact solver confirms it for N = 20.
"""
import importlib.util
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("gen_pric3_qhes", os.path.join(HERE, "gen_pric3_qhes.py"))
G = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(G)
Refused = G.Refused

SRC = "benchmarks/QFL/bounds/qvbs-mdp/benchmarks"
DST = "benchmarks/QFL/bounds/qvbs-mdp-qhes"
COMMIT = "a96cf379885c0a160a552a8fe0de417e2b55b161"

# (name, source file under SRC, open constants for a PRISM model, |S| as AdjointPDR prints it, P as it prints it,
#  thresholds of its Tables 1-2)
INSTANCES = [
    ("cdrive2", "mdp/cdrive/cdrive.2.jani", None, "38", "0.865", ["0.9", "0.75", "0.5"]),
    ("tireworld", "mdp/tireworld/tireworld.17.jani", None, "8670", "0.233", ["0.9", "0.75", "0.5", "0.2"]),
    ("haddad_monmege_41", "dtmc/haddad-monmege/haddad-monmege.pm", {"N": 20, "p": "0.7"}, "41", "0.7",
     ["0.9", "0.75"]),
    ("haddad_monmege_1001", "dtmc/haddad-monmege/haddad-monmege.pm", {"N": 500, "p": "0.7"}, "10^3", "0.7",
     ["0.9", "0.75"]),
]

# ---------------------------------------------------------------- JANI subset

OPS = {"∧": "&", "∨": "|", "=": "=", "≠": "!=", "<": "<", "≤": "<=", ">": ">", "≥": ">=", "+": "+", "-": "-",
       "*": "*"}


def jexp(e):
    """A JANI expression as gen_pric3_qhes's expression tuple."""
    if isinstance(e, bool):
        return ("bool", e)
    if isinstance(e, int):
        return ("num", Fraction(e))
    if isinstance(e, float):
        return ("num", Fraction(repr(e)))
    if isinstance(e, str):
        return ("var", e)
    if isinstance(e, dict) and "op" in e:
        op = e["op"]
        if op == "¬":
            return ("not", jexp(e["exp"]))
        if op in OPS:
            return (OPS[op], jexp(e["left"]), jexp(e["right"]))
        raise Refused("JANI operator %r" % op)
    raise Refused("JANI expression %r" % (e,))


def parse_jani(text):
    d = json.loads(text)
    kind = d.get("type")
    if kind not in ("mdp", "dtmc"):
        raise Refused("JANI model type %r" % kind)
    if d.get("constants"):
        raise Refused("JANI constants")
    if d.get("restrict-initial"):
        raise Refused("restrict-initial")
    variables = []
    for v in d["variables"]:
        t = v["type"]
        if not (isinstance(t, dict) and t.get("kind") == "bounded" and t.get("base") == "int"):
            raise Refused("variable %s of type %r" % (v["name"], t))
        variables.append((v["name"], int(t["lower-bound"]), int(t["upper-bound"]), False, int(v["initial-value"])))
    auts = d["automata"]
    if len(auts) != 1 or len(auts[0]["locations"]) != 1 or auts[0].get("variables"):
        raise Refused("more than one automaton or location, or local variables")
    commands = []
    for e in auts[0]["edges"]:
        guard = jexp(e["guard"]["exp"]) if "guard" in e else ("bool", True)
        branches = []
        for dst in e["destinations"]:
            prob = jexp(dst["probability"]["exp"]) if "probability" in dst else ("num", Fraction(1))
            upd = {}
            for a in dst.get("assignments", []):
                if a.get("index", 0) != 0:
                    raise Refused("an indexed assignment")
                upd[a["ref"]] = jexp(a["value"])
            branches.append((prob, upd))
        commands.append((guard, branches))
    props = d.get("properties", [])
    if len(props) != 1:
        raise Refused("%d properties (one Pmax reachability property expected)" % len(props))
    ex = props[0]["expression"]
    if ex.get("op") == "filter":
        if ex.get("states", {}).get("op") != "initial":
            raise Refused("a filter over states other than the initial one")
        ex = ex["values"]
    if ex.get("op") != "Pmax" and not (kind == "dtmc" and ex.get("op") in ("Pmin", "Pmax")):
        raise Refused("property operator %r (Pmax only)" % ex.get("op"))
    u = ex["exp"]
    if u.get("op") != "U" or u.get("left") is not True:
        raise Refused("path formula %r (true U target only)" % u.get("op"))
    goal = jexp(u["right"])
    return kind, {}, variables, commands, goal


def parse_prism(text, open_consts):
    for name, val in open_consts.items():
        for typ in ("int", "double"):
            text = text.replace("const %s %s;" % (typ, name), "const %s %s = %s;" % (typ, name, val))
    text = text.replace('label "Target"', 'label "goal"')
    return G.parse_model(text)


# ---------------------------------------------------------------- exact reachability

def explore(consts, variables, commands, goal):
    names = [v[0] for v in variables]
    init = tuple(v[4] for v in variables)
    idx, states, moves, is_goal = {init: 0}, [init], [], []
    i = 0
    while i < len(states):
        s = states[i]
        env = {n: Fraction(x) for n, x in zip(names, s)}
        g = bool(G.const_value(goal, dict(consts, **env)))
        is_goal.append(g)
        acts = []
        if not g:
            for (guard, branches) in commands:
                if G.const_value(guard, dict(consts, **env)):
                    dist = {}
                    for (prob, upd) in branches:
                        q = Fraction(G.const_value(prob, consts))
                        t = tuple(int(G.const_value(upd[n], dict(consts, **env))) if n in upd else x
                                  for n, x in zip(names, s))
                        for (n, lo, hi, _, _), x in zip(variables, t):
                            if not lo <= x <= hi:
                                raise Refused("an update leaves the range of %s" % n)
                        if t not in idx:
                            idx[t] = len(states)
                            states.append(t)
                        dist[idx[t]] = dist.get(idx[t], 0) + q
                    acts.append(dist)
        moves.append(acts)
        i += 1
    return states, moves, is_goal


def solve_policy(moves, is_goal, choice):
    """The exact value of the memoryless policy `choice` (state -> action index or None), by strongly connected
    components of the induced chain in reverse topological order; a state that cannot reach the goal gets 0."""
    n = len(moves)
    succ = [dict() if is_goal[s] or choice[s] is None else moves[s][choice[s]] for s in range(n)]
    can = [False] * n
    pred = [[] for _ in range(n)]
    for s in range(n):
        for t in succ[s]:
            pred[t].append(s)
    stack = [s for s in range(n) if is_goal[s]]
    for s in stack:
        can[s] = True
    while stack:
        t = stack.pop()
        for s in pred[t]:
            if not can[s]:
                can[s] = True
                stack.append(s)
    # Tarjan, iterative
    index, low, on, st, comp, order, counter = {}, {}, set(), [], [None] * n, [], [0]
    for root in range(n):
        if root in index:
            continue
        work = [(root, iter(succ[root]))]
        index[root] = low[root] = counter[0]; counter[0] += 1; st.append(root); on.add(root)
        while work:
            v, it = work[-1]
            advanced = False
            for w in it:
                if w not in index:
                    index[w] = low[w] = counter[0]; counter[0] += 1; st.append(w); on.add(w)
                    work.append((w, iter(succ[w])))
                    advanced = True
                    break
                elif w in on:
                    low[v] = min(low[v], index[w])
            if advanced:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                c = []
                while True:
                    w = st.pop(); on.discard(w); c.append(w)
                    if w == v:
                        break
                for w in c:
                    comp[w] = len(order)
                order.append(c)
    val = [Fraction(0)] * n
    for c in order:  # Tarjan emits components successors-first
        members = [s for s in c if can[s] and not is_goal[s]]
        for s in c:
            if is_goal[s]:
                val[s] = Fraction(1)
        if not members:
            continue
        pos = {s: k for k, s in enumerate(members)}
        m = len(members)
        A = [[Fraction(0)] * (m + 1) for _ in range(m)]
        for k, s in enumerate(members):
            A[k][k] += 1
            for t, q in succ[s].items():
                if t in pos:
                    A[k][pos[t]] -= q
                else:
                    A[k][m] += q * val[t]
        for col in range(m):
            piv = next(r for r in range(col, m) if A[r][col] != 0)
            A[col], A[piv] = A[piv], A[col]
            pv = A[col][col]
            A[col] = [x / pv for x in A[col]]
            for r in range(m):
                if r != col and A[r][col] != 0:
                    f = A[r][col]
                    A[r] = [x - f * y for x, y in zip(A[r], A[col])]
        for k, s in enumerate(members):
            val[s] = A[k][m]
    return val


def exact_pmax(moves, is_goal):
    n = len(moves)
    v = [1.0 if is_goal[s] else 0.0 for s in range(n)]
    for _ in range(200000):
        delta = 0.0
        for s in range(n):
            if is_goal[s] or not moves[s]:
                continue
            best = max(sum(q * v[t] for t, q in a.items()) for a in moves[s])
            delta = max(delta, abs(best - v[s]))
            v[s] = best
        if delta < 1e-15:
            break
    # among near-optimal actions, prefer one leading closer to the goal (attractor levels over such actions)
    good = [[k for k, a in enumerate(moves[s])
             if sum(q * v[t] for t, q in a.items()) >= v[s] - 1e-9] for s in range(n)]
    level = [0 if is_goal[s] else None for s in range(n)]
    choice = [None] * n
    changed = True
    while changed:
        changed = False
        for s in range(n):
            if level[s] is not None or not good[s]:
                continue
            for k in good[s]:
                ls = [level[t] for t in moves[s][k] if level[t] is not None]
                if ls:
                    level[s] = 1 + min(ls)
                    choice[s] = k
                    changed = True
                    break
    for s in range(n):
        if choice[s] is None and moves[s]:
            choice[s] = good[s][0] if good[s] else 0
    val = solve_policy(moves, is_goal, choice)
    for s in range(n):
        if is_goal[s]:
            ok = val[s] == 1
        elif not moves[s]:
            ok = val[s] == 0
        else:
            ok = val[s] == max(sum(q * val[t] for t, q in a.items()) for a in moves[s])
        if not ok:
            raise Refused("the policy's exact value is not a fixpoint of the optimality operator at state %d" % s)
    return val[0], len(moves)


# ---------------------------------------------------------------- main

def main():
    if not os.path.isdir(SRC):
        sys.exit("run script/fetch_benchmarks.sh qvbs-mdp first (no %s)" % SRC)
    os.makedirs(DST, exist_ok=True)
    rows = []
    for name, rel, open_consts, size, pr_printed, lams in INSTANCES:
        text = open(os.path.join(SRC, rel)).read()
        if rel.endswith(".jani"):
            kind, consts, variables, commands, goal = parse_jani(text)
        else:
            kind, consts, variables, commands, goal = parse_prism(text, open_consts)
        if open_consts and open_consts.get("N", 0) > 100:
            value, nstates = Fraction(open_consts["p"]), 2 * open_consts["N"] + 1
            how = "closed form (value exactly p), confirmed by the exact solver at N = 20"
        else:
            states, moves, is_goal = explore(consts, variables, commands, goal)
            value, nstates = exact_pmax(moves, is_goal)
            how = "exact policy value checked against the Bellman optimality equation"
            if open_consts and value != Fraction(open_consts["p"]):
                raise Refused("%s: exact value %s differs from the closed form p" % (name, value))
        for lam in lams:
            verdict = "valid" if value <= Fraction(lam) else "invalid"
            out = "%s_lambda_%s_%s.qhes" % (name, lam.replace(".", "_"), verdict)
            header = ("/* QVBS (Hartmanns, Klauck, Parker, Quatmann, Ruijters, TACAS 2019; ahartmanns/qcomp at %s,\n"
                      "   CC-BY 4.0): %s%s; evaluated by AdjointPDR (Kori et al., CAV 2023) with |S| = %s and\n"
                      "   P = %s as printed.  %d reachable states here.  Maximal probability of reaching the target:\n"
                      "   %s = %s (%s), so P(init) <= %s is %s.  Generated by script/gen_qvbs_qhes.py. */"
                      % (COMMIT[:10], rel, " with " + ", ".join("%s = %s" % kv for kv in open_consts.items())
                         if open_consts else "", size, pr_printed, nstates, value, format(float(value), ".12g"),
                         how, lam, verdict))
            with open(os.path.join(DST, out), "w") as f:
                f.write(G.qhes(kind, consts, variables, commands, goal, lam, header))
            rows.append((out, rel, lam, str(value), format(float(value), ".12g"), pr_printed, str(nstates),
                         verdict))
    with open(os.path.join(DST, "MANIFEST.tsv"), "w") as f:
        f.write("file\tmodel\tlambda\tvalue\tvalue_decimal\tprinted\tstates\texpected\n")
        for r in rows:
            f.write("\t".join(r) + "\n")
    print("%d instances written to %s" % (len(rows), DST))


if __name__ == "__main__":
    try:
        main()
    except Refused as e:
        sys.exit("refused: %s" % e)
