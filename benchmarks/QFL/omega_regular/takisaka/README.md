# A benchmark by Toru Takisaka

`Takisaka_given_inv.qhes`: "a benchmark by Toru Takisaka", contributed by Satoshi Kura on 2026-09-13.  No published
source is recorded for it.

**What it asks.** A deterministic system over two reals `(x, y)`, three regions, read from every state with
`x, y >= 0` (outside that domain the function `Y =nu Y` makes the value 1):

| region | step | priority |
| --- | --- | --- |
| `0 <= x < 1`, `0 <= y < 1` (`X0`) | stays | 2 (greatest fixpoint) |
| `x >= 0`, `y >= 1` (`X1`) | `y := y - 1` | 3 (least fixpoint) |
| `x >= 1`, `0 <= y < 1` (`X2`) | `x := x - 1`, `y := x` | 4 (greatest fixpoint) |

The query is `forall x y. X x y >= 1.0`: every run satisfies the parity condition.  It does: `y` counts down to
below 1 in finitely many steps, then `x` drops by 1 and `y` restarts at the old `x`, so after finitely many visits to
the priority-3 region every run stays in `X0` for ever (a nested loop, whose termination needs a lexicographic
argument on `(x, y)`).  Expected answer: `valid`.

The suffix `_given_inv` says the file is in the encoding of `../pldi2026/`'s `*_given_inv` files (guards
`if <region> then ... else Y` and a query from every state); it has no variant without them.
