# Reproducers

Small inputs written for this tool's own regression checks, each named for what it tests and ending in its expected
answer.

| file | what it asks | expected |
| --- | --- | --- |
| `split_gf_a_certificate_lb_valid` | One fair coin chooses, once, between a loop that emits only `a` and one that emits only `b`; `G F a` holds with probability 1/2.  The system of `pGCL/omega_regular/split_gf_a_lb_valid.pgcl` (a deterministic parity automaton of `G F a`), its state relaxed to the reals, with a lower-bound certificate on every equation (1 on the `a` side, -1 on the `b` side, 1/2 at the start), asking `>= 0.5`.  Checks that a certificate supplied by the input is used | `valid` |
| `split_gf_a_wrong_certificate_lb_invalid` | the same system asking `>= 0.6`, above the probability, with the wrong certificate 1 everywhere, a post-fixed point of the greatest-fixpoint reading only.  Checks that a supplied certificate cannot make a false bound valid | `invalid` |

Neither is what `-c ./config/solver/printer.json -p pgcl` prints from its `.pgcl` (the printed system has an integer
state and no certificates), so both are kept as written.
