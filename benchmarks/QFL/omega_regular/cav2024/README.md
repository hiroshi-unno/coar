# Benchmarks of Abate, Giacobbe and Roy, CAV 2024 (omega-regular control)

Alessandro Abate, Mirco Giacobbe and Diptarko Roy, *Stochastic Omega-Regular Verification and Control with
Supermartingales*, CAV 2024, LNCS, pp. 395-419, https://doi.org/10.1007/978-3-031-65633-0_18 (the systems and
automata are in Appendix B of the long version, arXiv 2405.17304v1); the authors' artifact,
https://doi.org/10.5281/zenodo.11354812, gives the noise, initial states, thresholds and parameter ranges the text
leaves out, and each file's header names the artifact script it follows.  Encoded by Satoshi Kura.

These are the source's benchmarks that need **parameter synthesis**: a controller (`exists` before the query, in the
range the source states) is chosen together with the certificate.  Kura and Unno's PLDI 2026 paper (`../pldi2026/`)
omits them for that reason ("benchmarks that require parameter synthesis", its § 7.2); its artifact shipped them.
The source's other programs (EvenOrNegative, PersistRW, RecurRW, GuaranteeRW, Temperature2) are in `../pldi2026/`,
because that paper's Table 1 ran them.

Every file asks a bound query `F e >= 1.0`: the property holds with probability 1.  The source reports a controller
and a certificate for each, so the expected answer is `valid`; a run that gives none says nothing against it.

## The source's question

| file | source | the question |
| --- | --- | --- |
| `SafeRWalk1` | App. B.2 | `x' = x + k ± 1`, `x0 = 50`, `G(x < 100)`; `k` unconstrained |
| `SafeRWalk2` | App. B.5 | `x' = x + k ± 10`, `x0 = 50`, `G(x >= 10)`; `k` unconstrained |
| `Temperature1` | Eq. (49), App. B.7 | `x' = x - 0.01 (x - 280) + (a x + b) ± 0.1`, `x0 = 280`, `FG(¬Hot ∧ ¬Cold)` with Hot `x >= 298`, Cold `x <= 292`; `-10 < a, b < 10` |
| `Temperature3` | Eq. (49), App. B.9 | the same dynamics, `G(Safe) ∧ (GF Cold → GF Hot)` with the artifact's Hot `x >= 300`, Cold `x <= 280`, Safe `x <= 310`; `x0 = 280`; `-5 < a, b < 5`; the invariant is the checker's to find, as in the source |
| `Temperature4` | Eq. (50), App. B.9 | Temperature3 with the shield (`-3` at `x >= 305`) and `305 a + b < 5.24`; the source's a-priori invariant is not encoded |
| `FinMemoryControl` | Eq. (51), App. B.10 | a one-bit memory choosing between two moves, noise `±0.1` (artifact), `x0 = 50`, memory 0, `GF(x <= 0) → GF(x >= 100)`; controller `(a, l, m, p, q)` unconstrained |

## Variants in the PLDI 2026 encoding (`*_given_inv`)

A `_given_inv` file is the benchmark in the encoding of the PLDI 2026 experiment (`../pldi2026/`): it asks the
property **from every state** and guards each function with a hand-given invariant where there is one.  SafeRWalk1,
SafeRWalk2 and Temperature3 have no such variant.

| file | what it adds to the source's question |
| --- | --- |
| `Temperature1_given_inv` | from every state; no invariant (none is given in the source) |
| `Temperature4_given_inv` | from every state, with the artifact's a-priori invariant per automaton state (`q0` `280 <= x <= 281`, `q1` `x <= 281`, `q2` `280.1 <= x <= 299`) and its inductiveness for the chosen controller as a constraint on `(a, b)` |
| `FinMemoryControl_given_inv` | from every state `(x, b)`; the guards are the priority partition, no invariant |

The expected answer of these copies is also `valid` only where the source's controller makes the property hold from
every state, which the source does not claim; it is not established here.
