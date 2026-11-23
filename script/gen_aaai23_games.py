#!/usr/bin/env python3
"""Write the games of Faella and Parlato's AAAI 2023 evaluation as universal CHC, in the shape of their reduction.

Source: M. Faella and G. Parlato, "Reachability Games Modulo Theories with a Bounded Safety Player", AAAI 2023,
https://doi.org/10.1609/aaai.v37i5.25779 (Examples 1-4, Figure 1, Tables 1 and 2).  The paper
publishes no benchmark files; these are written from its text.

A game modulo theories with a bounded SAFE player (GMT) has REACH moves given by a relation and k SAFE moves, each a
total function.  The paper's system H(G) (Figure 1) is
  (I)   r(c) <- target(c)            (II)  s(c) <- target(c)
  (III) r(c) <- T_REACH(c, c') /\\ s(c')
  (IV)  s(c) <- /\\_i T_SAFE^i(c, c_i) /\\ /\\_i r(c_i)
  (V)   false <- r(c0) (REACH first) or false <- s(c0) (SAFE first)
satisfiable iff SAFE wins (Corollary 1).  Rule (IV) is written here with a universally quantified successor,
  s(c) <- forall c'. (\\/_i c' = f_i(c)) => r(c'),
which the unfolding of a bounded universal premise turns back into (IV) (the SAFE moves are equations), so the
universal CHC solver and the reduction read the same game.

Cinderella-Stepmother (Example 1): five real buckets on a circle, all empty, Stepmother (REACH) first; she pours one
unit split as she likes (sum grows by 1, no bucket decreases); Cinderella (SAFE) empties bucket i and its successor
(i = 1..5); target: some bucket above the capacity.  Table 1: Stepmother wins at 1.0, 1.5, 1.8; Cinderella at 2.0,
3.0, 4.0.

Nim (Example 4): three heaps, a move removes at least one and at most all tokens of one heap, and the player who
takes the last token wins.  Table 2 gives the winner per initial heap sizes; the nim-sums agree with SAFE moving
first ((1,2,3), (1,4,5), (3,5,6): nim-sum 0, the mover loses, REACH wins; (4,4,4), (5,5,5), (5,5,6): SAFE wins).
The paper does not print its Nim encoding.  Here heaps are integers, SAFE's moves are the k = 3 * max-heap functions
"remove j from heap h", each defined where heap h holds at least j (a partial function with a definable domain, the
form the unfolding theorem takes; the paper's totality is not imposed, since a total completion would have to choose
what an illegal move does), and the end of the game is read off the turn: s(0,0,0) holds (SAFE to move and nothing
to take: REACH took the last token); no clause derives r(0,0,0) (REACH to move and nothing to take: SAFE took it).
The same six Nim games are also written with TOTAL functional SAFE moves, the paper's requirement (nim_total_*):
move (h, j) removes j from heap h when it holds j, otherwise takes all of heap h when it is nonempty, otherwise takes
one token from the first nonempty heap (and stays at (0,0,0), where s holds as a fact).  Every successor is a legal
move's result and every legal move is some (h, j), so the game, and the winner, are the partial encoding's; rule (IV)
is written with one successor vector per move, each coordinate defined by an if-then-else inside the move's guard.

Run from the repository root:  python3 -I script/gen_aaai23_games.py [OUTDIR]
(default benchmarks/UCHC/aaai2023_games).  Prints one line per file written.
"""

import os
import sys

HEADER = """; Faella and Parlato, "Reachability Games Modulo Theories with a Bounded Safety Player", AAAI 2023,
; https://doi.org/10.1609/aaai.v37i5.25779, {what}, written as universal CHC in the shape of the paper's
; Figure 1 (rule (IV) with a universally quantified successor) by script/gen_aaai23_games.py.
; {detail}
; Sat iff SAFE wins (the paper's Corollary 1).  Expected winner: {winner} (the paper's {table}).
; expected: {expected}
"""


def cinderella(cap_num, cap_den):
    cap = f"(/ {cap_num}.0 {cap_den}.0)" if cap_den != 1 else f"{cap_num}.0"
    capf = cap_num / cap_den
    winner = "Cinderella (SAFE)" if capf >= 2 else "Stepmother (REACH)"
    expected = "sat" if capf >= 2 else "unsat"
    b = [f"b{i}" for i in range(1, 6)]
    bp = [f"c{i}" for i in range(1, 6)]
    decl = lambda vs: " ".join(f"({v} Real)" for v in vs)
    target = lambda vs: "(or " + " ".join(f"(> {v} {cap})" for v in vs) + ")"
    reach = ("(and " + " ".join(f"(>= {q} {p})" for p, q in zip(b, bp))
             + f" (= (+ {' '.join(bp)}) (+ {' '.join(b)} 1.0)))")
    moves = []
    for i in range(5):
        j = (i + 1) % 5
        eqs = [f"(= {bp[t]} {'0.0' if t in (i, j) else b[t]})" for t in range(5)]
        moves.append("(and " + " ".join(eqs) + ")")
    lines = [
        "(set-logic HORN)",
        "(declare-fun r (Real Real Real Real Real) Bool)",
        "(declare-fun s (Real Real Real Real Real) Bool)",
        f"(assert (forall ({decl(b)}) (=> {target(b)} (r {' '.join(b)}))))",
        f"(assert (forall ({decl(b)}) (=> {target(b)} (s {' '.join(b)}))))",
        f"(assert (forall ({decl(b)} {decl(bp)}) (=> (and {reach} (s {' '.join(bp)})) (r {' '.join(b)}))))",
        f"(assert (forall ({decl(b)}) (=> (forall ({decl(bp)}) (=> (or {' '.join(moves)}) (r {' '.join(bp)})))"
        f" (s {' '.join(b)}))))",
        "(assert (=> (r 0.0 0.0 0.0 0.0 0.0) false))",
        "(check-sat)",
    ]
    cap_s = f"{capf:.1f}".replace(".", "_")
    name = f"cinderella_cap{cap_s}_{'safe_sat' if expected == 'sat' else 'reach_unsat'}.smt2"
    head = HEADER.format(
        what="Example 1 (Cinderella-Stepmother, five buckets)",
        detail=(f"Capacity {capf:.1f}; real buckets, all empty, Stepmother (REACH, r) first; target: a bucket above"
                " the capacity; Cinderella (SAFE, s) empties bucket i and its successor, i = 1..5."),
        winner=winner, table="Table 1", expected=expected)
    return name, head + "\n".join(lines) + "\n"


def nim(heaps):
    x = ["x", "y", "z"]
    xp = ["u", "v", "w"]
    mx = max(heaps)
    nimsum = heaps[0] ^ heaps[1] ^ heaps[2]
    expected = "sat" if nimsum != 0 else "unsat"
    winner = "SAFE" if nimsum != 0 else "REACH"
    decl = lambda vs: " ".join(f"({v} Int)" for v in vs)
    reach = []
    for h in range(3):
        eqs = [f"(<= 0 {xp[t]}) (<= (+ {xp[t]} 1) {x[t]})" if t == h else f"(= {xp[t]} {x[t]})" for t in range(3)]
        reach.append("(and " + " ".join(eqs) + ")")
    moves = []
    for h in range(3):
        for j in range(1, mx + 1):
            eqs = [f"(>= {x[h]} {j})"] + [
                f"(= {xp[t]} (- {x[t]} {j}))" if t == h else f"(= {xp[t]} {x[t]})" for t in range(3)]
            moves.append("(and " + " ".join(eqs) + ")")
    lines = [
        "(set-logic HORN)",
        "(declare-fun r (Int Int Int) Bool)",
        "(declare-fun s (Int Int Int) Bool)",
        "(assert (s 0 0 0))",
        f"(assert (forall ({decl(x)} {decl(xp)}) (=> (and (or {' '.join(reach)}) (s {' '.join(xp)})) (r {' '.join(x)}))))",
        f"(assert (forall ({decl(x)}) (=> (forall ({decl(xp)}) (=> (or {' '.join(moves)}) (r {' '.join(xp)})))"
        f" (s {' '.join(x)}))))",
        f"(assert (=> (s {' '.join(map(str, heaps))}) false))",
        "(check-sat)",
    ]
    name = f"nim_{'_'.join(map(str, heaps))}_{'safe_sat' if expected == 'sat' else 'reach_unsat'}.smt2"
    head = HEADER.format(
        what="Example 4 (Nim, three heaps)",
        detail=(f"Heaps {tuple(heaps)}, integers, SAFE (s) first; a move removes 1..all tokens of one heap; the player"
                f" taking the last token wins; SAFE's moves are 'remove j from heap h' for j = 1..{mx}, each defined"
                " where the heap holds j; s(0,0,0) is the SAFE-to-move position REACH has won."),
        winner=f"{winner} (nim-sum {nimsum})", table="Table 2", expected=expected)
    return name, head + "\n".join(lines) + "\n"


def nim_total(heaps):
    """Nim with total SAFE moves (the module docstring): the same game as nim(heaps), a different encoding."""
    x = ["x", "y", "z"]
    xp = ["u", "v", "w"]
    mx = max(heaps)
    nimsum = heaps[0] ^ heaps[1] ^ heaps[2]
    expected = "sat" if nimsum != 0 else "unsat"
    winner = "SAFE" if nimsum != 0 else "REACH"
    decl = lambda vs: " ".join(f"({v} Int)" for v in vs)

    def first_nonempty(cv):
        # the successor taking one token from the first nonempty heap: heap t decreases iff it is that heap
        def comp(t):
            conds = [f"(= {x[u]} 0)" for u in range(t)] + [f"(>= {x[t]} 1)"]
            return f"(ite (and {' '.join(conds)}) (- {x[t]} 1) {x[t]})"
        return [f"(= {cv[t]} {comp(t)})" for t in range(3)]

    moves, cvs = [], []
    for h in range(3):
        for j in range(1, mx + 1):
            cv = [f"m{h}_{j}_{t}" for t in range(3)]
            cvs.append(cv)
            legal = [f"(= {cv[t]} {'(- ' + x[t] + ' ' + str(j) + ')' if t == h else x[t]})" for t in range(3)]
            takeall = [f"(= {cv[t]} {'0' if t == h else x[t]})" for t in range(3)]
            moves.append(f"(ite (>= {x[h]} {j}) (and {' '.join(legal)}) (ite (>= {x[h]} 1) (and {' '.join(takeall)})"
                         f" (and {' '.join(first_nonempty(cv))})))")
    reach = []
    for h in range(3):
        eqs = [f"(<= 0 {xp[t]}) (<= (+ {xp[t]} 1) {x[t]})" if t == h else f"(= {xp[t]} {x[t]})" for t in range(3)]
        reach.append("(and " + " ".join(eqs) + ")")
    allc = [v for c in cvs for v in c]
    lines = [
        "(set-logic HORN)",
        "(declare-fun r (Int Int Int) Bool)",
        "(declare-fun s (Int Int Int) Bool)",
        "(assert (s 0 0 0))",
        f"(assert (forall ({decl(x)} {decl(xp)}) (=> (and (or {' '.join(reach)}) (s {' '.join(xp)})) (r {' '.join(x)}))))",
        f"(assert (forall ({decl(x)} {decl(allc)}) (=> (and {' '.join(moves)} "
        + " ".join(f"(r {' '.join(c)})" for c in cvs) + f") (s {' '.join(x)}))))",
        f"(assert (=> (s {' '.join(map(str, heaps))}) false))",
        "(check-sat)",
    ]
    name = f"nim_total_{'_'.join(map(str, heaps))}_{'safe_sat' if expected == 'sat' else 'reach_unsat'}.smt2"
    head = HEADER.format(
        what="Example 4 (Nim, three heaps), total SAFE moves",
        detail=(f"Heaps {tuple(heaps)}, integers, SAFE (s) first; SAFE's {3 * mx} moves (h, j), j = 1..{mx}, are total:"
                " remove j from heap h when it holds j, else take all of heap h when nonempty, else take one token from"
                " the first nonempty heap; the same game as the partial-function encoding nim_*."),
        winner=f"{winner} (nim-sum {nimsum})", table="Table 2", expected=expected)
    return name, head + "\n".join(lines) + "\n"


def thermostat():
    """Example 3: the thermostat of Beyene et al. (POPL 2014) as Farzan and Kincaid's SimSat file thermostat.rg
    states it (SimSat, MIT licence): the controller (SAFE) moves first and only switches the heater (isOn' = 0 or 1,
    the paper's binary choice, where the .rg file leaves isOn' an unconstrained real), legal while 20 <= curr <= 25;
    the environment (REACH) lets the temperature evolve (curr' = curr + 1 - (curr - 19)/10 when on, curr - (curr -
    19)/10 when off); target: the temperature outside [20, 25]; initial states isOn = 0, 20.8 <= curr <= 23.5."""
    decl = "((on Real) (t Real))"
    target = "(or (< t 20.0) (> t 25.0))"
    lines = [
        "(set-logic HORN)",
        "(declare-fun r (Real Real) Bool)",
        "(declare-fun s (Real Real) Bool)",
        f"(assert (forall {decl} (=> {target} (r on t))))",
        f"(assert (forall {decl} (=> {target} (s on t))))",
        "(assert (forall ((on Real) (t Real) (on2 Real) (t2 Real)) (=> (and (= on2 on)"
        " (or (and (= on 1.0) (= t2 (- (+ t 1.0) (/ (- t 19.0) 10.0))))"
        " (and (not (= on 1.0)) (= t2 (- t (/ (- t 19.0) 10.0))))) (s on2 t2)) (r on t))))",
        "(assert (forall ((on Real) (t Real)) (=> (forall ((on2 Real) (t2 Real)) (=> (or (and (= on2 0.0) (= t2 t))"
        " (and (= on2 1.0) (= t2 t))) (r on2 t2))) (s on t))))",
        "(assert (forall ((on Real) (t Real)) (=> (and (= on 0.0) (<= (/ 208.0 10.0) t) (<= t (/ 235.0 10.0)) (s on t))"
        " false)))",
        "(check-sat)",
    ]
    head = HEADER.format(
        what="Example 3 (the thermostat)",
        detail=("The controller (SAFE, s) moves first and sets the heater on or off; the temperature then evolves"
                " (REACH, r); target: the temperature outside [20, 25]; initial states isOn = 0, 20.8 <= t <= 23.5"
                " (a set, as in SimSat's thermostat.rg; the paper does not print its initial condition)."),
        winner="SAFE (the paper's Example 3: Z3 proves safety)", table="Example 3", expected="sat")
    return "thermostat_safe_sat.smt2", head + "\n".join(lines) + "\n"


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else "benchmarks/UCHC/aaai2023_games"
    os.makedirs(out, exist_ok=True)
    games = [cinderella(n, d) for n, d in ((1, 1), (3, 2), (9, 5), (2, 1), (3, 1), (4, 1))]
    games += [nim(h) for h in ((1, 2, 3), (1, 4, 5), (3, 5, 6), (4, 4, 4), (5, 5, 5), (5, 5, 6))]
    games += [nim_total(h) for h in ((1, 2, 3), (1, 4, 5), (3, 5, 6), (4, 4, 4), (5, 5, 5), (5, 5, 6))]
    games.append(thermostat())
    for name, text in games:
        with open(os.path.join(out, name), "w") as f:
            f.write(text)
        print(os.path.join(out, name))


if __name__ == "__main__":
    main()
