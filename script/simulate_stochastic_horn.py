#!/usr/bin/env python3
"""Monte Carlo check of the exact values derived in the headers of the multivariate stochastic Horn
benchmarks (planar_race_*, planar_draw_*, three_var_adversarial_allocation_*, product_of_draws_closure_*).

Each system is simulated under the strategy its header derives (and, for an adversary, under alternative
constant strategies, which must not do better).  For every estimate it prints the sample mean, the 99 %
normal-approximation interval (z = 2.5758) and whether the exact value lies in it.

usage: python3 script/simulate_stochastic_horn.py [N] [SEED]   (default N = 4000000, SEED = 20261110)
"""
import sys
from fractions import Fraction as Fr

import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 4_000_000
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 20261110
rng = np.random.default_rng(SEED)
Z99 = 2.5758293035489


def lin_up(n):  # density 2u on [0, 1]
    return np.sqrt(rng.random(n))


def lin_down(n):  # density 2 - 2v on [0, 1]
    return 1.0 - np.sqrt(rng.random(n))


def unif(n):
    return rng.random(n)


def race(push):
    """planar_race_*: two steps; x += 1/2 + u/4 (u ~ 2u), y += push + v (v uniform); fail iff y >= x."""
    x = np.zeros(N)
    y = np.zeros(N)
    for _ in range(2):
        assert np.all(x < 1.0)
        x = x + 0.5 + 0.25 * lin_up(N)
        y = y + push + unif(N)
    assert np.all(x >= 1.0)
    return (y >= x).astype(float)


def draw_until_exit(shift, max_rounds=400):
    """planar_draw_*: from (1/4, 1/2), draw (u ~ 2u, v ~ 2 - 2v), state (u + shift, v), until the sum
    leaves (1/2, 1); fail iff it leaves below."""
    fail = np.zeros(N)
    active = np.ones(N, dtype=bool)
    s = np.full(N, 0.75)
    for _ in range(max_rounds):
        idx = np.nonzero(active)[0]
        if idx.size == 0:
            break
        s[idx] = lin_up(idx.size) + shift + lin_down(idx.size)
        lo = s[idx] <= 0.5
        hi = s[idx] >= 1.0
        fail[idx[lo]] = 1.0
        active[idx[lo | hi]] = False
    assert not active.any(), "runs left in the band after max_rounds"
    return fail


def allocation(first, adaptive):
    """three_var_adversarial_allocation_*: two uniform draws, each added to x or y; fail iff x >= 1 or
    y >= 1/2.  first: 'x' or 'y' for round 1; adaptive: round 2 chooses the better option given the state
    (by the closed forms of the header), otherwise round 2 repeats the first choice."""
    x = np.zeros(N)
    y = np.zeros(N)
    z1 = unif(N)
    if first == "x":
        x = x + z1
    else:
        y = y + z1
    z2 = unif(N)
    if adaptive:
        # failure probability of each option at the state, given z2 not yet drawn
        px = np.where((x >= 1) | (y >= 0.5), 1.0, np.clip(x, 0, 1))  # Pr(x + z >= 1) = x for x in [0, 1]
        py = np.where((x >= 1) | (y >= 0.5), 1.0, np.clip(0.5 + y, 0, 1))  # Pr(y + z >= 1/2)
        to_x = px >= py
    else:
        to_x = np.full(N, first == "x")
    x = x + np.where(to_x, z2, 0.0)
    y = y + np.where(to_x, 0.0, z2)
    return ((x >= 1.0) | (y >= 0.5)).astype(float)


def product():
    """product_of_draws_closure_*: u ~ 2u, v uniform, fail iff u v >= 1/4."""
    return (lin_up(N) * unif(N) >= 0.25).astype(float)


def report(name, exact, sample):
    m = sample.mean()
    half = Z99 * sample.std(ddof=1) / np.sqrt(sample.size)
    inside = (m - half) <= float(exact) <= (m + half)
    print(f"{name}\texact {exact} = {float(exact):.6f}\testimate {m:.6f}\t99% CI [{m - half:.6f}, {m + half:.6f}]"
          f"\t{'inside' if inside else 'OUTSIDE'}")
    return inside


def main():
    print(f"N = {N}, seed = {SEED}")
    ok = True
    ok &= report("planar_race_linear_density", Fr(65, 288), race(0.0))
    ok &= report("planar_race_adversarial_push (w = 1/4)", Fr(187, 288), race(0.25))
    for w in (0.0, 0.125):
        m = race(w).mean()
        print(f"  strategy w = {w}: estimate {m:.6f} (must be below 187/288)")
    ok &= report("planar_draw_until_exit", Fr(7, 55), draw_until_exit(0.0))
    ok &= report("planar_draw_adversarial_shift (s = -1/4)", Fr(1, 2), draw_until_exit(-0.25))
    for s in (0.0, -0.125):
        m = draw_until_exit(s).mean()
        print(f"  strategy s = {s}: estimate {m:.6f} (must be below 1/2)")
    ok &= report("three_var_adversarial_allocation (y first, adaptive)", Fr(7, 8), allocation("y", True))
    ok &= report("  x first, adaptive (exact 5/8)", Fr(5, 8), allocation("x", True))
    for first in ("x", "y"):
        m = allocation(first, False).mean()
        print(f"  strategy both on {first}: estimate {m:.6f} (must be below 7/8)")
    ok &= report("product_of_draws_closure", Fr(9, 16), product())
    print("ALL INSIDE" if ok else "SOME OUTSIDE")


if __name__ == "__main__":
    main()
