# Angelic choice and total correctness: hand-written seed instances (POPL 2018 refinement types)

Three constraint problems in PCSat's input syntax, **written by hand** from the refinement type system of
Hiroshi Unno, Yuki Satake and Tachio Terauchi, "Relatively Complete Refinement Type System for Verification of
Higher-Order Non-deterministic Programs", Proc. ACM Program. Lang. 2(POPL), Article 12, 2018
(https://doi.org/10.1145/3158100). Each is the system that type system yields for a small OCaml program when every
refinement is an unknown. RCaml does not generate these yet; when it does, its output should replace these files.

The unknowns, by the typing rule that creates them:

| unknown | kind | rule | what it stands for |
| --- | --- | --- | --- |
| `Inv` | ordinary | the refinement of the recursive function's argument | the invariant at a call |
| `Sk` | `FN` (`declare-fnp`) | T-Rnd, then T-Skolem | the Skolemisation predicate of the existential binding `y :exists int` that T-Rnd makes when the body's first qualifier is `exists` (angelic choice) |
| `R` | `WF` (`declare-wfp`) | T-Total | the relation between the argument of a call and that of its recursive call, which must be well-founded (total correctness) |

T-Skolem has two premises: non-emptiness (under the context, some `y` satisfies the predicate) and the rest of the
derivation with `y` read universally under the predicate. Declaring `Sk` functional (total and single-valued in its
last argument) implies the non-emptiness premise, so these files keep only the second: `Sk` occurs only in clause
bodies.

## The files

**`angelic_choice_some_run_diverges_sat.smt2`** (angelic choice, partial correctness: `FN` only)

    let rec loop x = let y = * in if y > 0 then loop (x + y) else ()
    loop : (x :forall int) -> {u : unit | false}^{exists forall}      (some evaluation diverges)

| clause | rule |
| --- | --- |
| `Inv(x)` | the call with any integer |
| `Inv(x) /\ Sk(x, y) /\ y > 0 => Inv(x + y)` | T-Rnd/T-Skolem's body, the recursive call |
| `Inv(x) /\ Sk(x, y) /\ not (y > 0) => false` | the `else` branch returns `()`, which must satisfy `false` |

**`angelic_choice_some_run_terminates_sat.smt2`** (angelic choice, total correctness: `FN` and `WF`)

    let rec down x = if x <= 0 then () else let y = * in down (x - y)
    down : (x :forall int) -> {u : unit | true}^{exists exists}       (some evaluation terminates)

| clause | rule |
| --- | --- |
| `Inv(x)` | the call with any integer |
| `Inv(x) /\ x > 0 /\ Sk(x, y) => Inv(x - y)` | T-Rnd/T-Skolem's body, the recursive call |
| `Inv(x) /\ x > 0 /\ Sk(x, y) => R(x, x - y)` | T-Total, the recursive call |

**`angelic_choice_nonpositive_step_no_run_terminates_unsat.smt2`**: the twin of the previous file with the choice
restricted to `y <= 0` (the choice has type `{y | y <= 0}`), and the same claim, which is now false: from any
`x > 0` every choice gives `x - y >= x > 0`. Its clauses are the previous file's and
`Inv(x) /\ x > 0 /\ Sk(x, y) => y <= 0` (the chosen value has the choice's type).

## Labels and their evidence

| file | label | evidence |
| --- | --- | --- |
| `angelic_choice_some_run_diverges_sat.smt2` | sat | the solution `Inv := true`, `Sk(x, y) := (y = 1)`, checked: Z3 5.1.0 finds the negation of the clauses with this solution substituted, and of `Sk`'s totality and single-valuedness, unsatisfiable. PCSat's own `sat` is not used as evidence: on 2026-11-10 the model it printed gave `Sk` a placeholder, `Sk(x, y) := (y = 0)`, that violates the third clause, and its solution check said so |
| `angelic_choice_some_run_terminates_sat.smt2` | sat | PCSat's solution re-verified by its own solution check (`check_solution`: 7 passed, 0 failed, the `WF` and `FN` kinds included); and the solution `Inv := true`, `Sk(x, y) := (y = 1)`, `R(x, x') := x > x' /\ x' >= 0` checked by Z3 5.1.0 as above (`R` is well-founded: `x'` is bounded below by 0 and decreases strictly) |
| `angelic_choice_nonpositive_step_no_run_terminates_unsat.smt2` | unsat | by hand: the entry clause makes `Inv` hold everywhere; `Sk` is total, so at `x0 = 1` some `y0` has `Sk(1, y0)`, and `y0 <= 0`, so `R(1, x1)` with `x1 = 1 - y0 >= 1 > 0`; repeating from `x1` gives an infinite chain `R(x0, x1), R(x1, x2), ...`, so no well-founded `R` satisfies the clauses |

