# Minimal witness examples, one true and one false task per category

Each directory holds one SV-COMP property file, one very small C program per verdict, and a
hand-written witness in format 2.1 for each program. The programs are single-threaded, ILP32,
and include no headers.

| Category | Task | Expected verdict | Witness | What the witness says |
| --- | --- | --- | --- | --- |
| `unreach-call` | `unreach-call-true.c` | true | correctness | `loop_invariant` `0 <= x && x <= 10` at the `while` |
| | `unreach-call-false.c` | false | violation | assume `x == 42` at the `if`, then target `reach_error();` |
| `no-overflow` | `no-overflow-true.c` | true | correctness | `loop_invariant` `0 <= x && x <= 1000` at the `while` |
| | `no-overflow-false.c` | false | violation | assume `x == 1` at the `if`, then target the addition `x + 2147483647` (column 9, see the witness's comment) |
| `termination` | `termination-true.c` | true | correctness | `loop_transition_invariant` `\at(i, AnyPrev) > i` at the `while` |
| | `termination-false.c` | false | violation (non-termination) | stem assumes `i == 1` at the `while`; the cycle is its true branch |
| `valid-memsafety` | `valid-memsafety-true.c` | true | correctness | `location_invariant` `p != 0` before `*p = 1;` |
| | `valid-memsafety-false.c` | false (valid-deref) | violation | assume `i == 2` at the `if`, then target `a[i] = 0;` (writes past `a[1]`) |

To check one example:

```bash
script/svcomp/validation/validate.sh \
  script/svcomp/validation/examples/unreach-call/unreach-call-false.witness-2.1.yml \
  script/svcomp/validation/examples/unreach-call/unreach-call-false.c \
  script/svcomp/validation/examples/unreach-call/unreach-call.prp
```

Each witness pins its program by `input_file_hashes`. After editing a `.c` file, update that
hash (`sha256sum`), and update any `line`/`column` the edit moves. A location points at the first
character of the statement, or of the `while` for a loop invariant.

The witnesses are format 2.1 so that both installed validators read them. CPAchecker 4.2.2
rejects format 2.2 outright (see `../README.md`). To make a 2.2 version, set `format_version` to
`"2.2"`: nothing else in these witnesses differs between the two formats.

## Results (2026-09-29, UAutomizer svcomp26 and CPAchecker 4.2.2, 300 s)

witnesslint passes all eight witnesses.

| Witness | UAutomizer | CPAchecker |
| --- | --- | --- |
| `unreach-call-true` | TRUE (confirmed) | TRUE (confirmed) |
| `unreach-call-false` | FALSE (confirmed) | FALSE (confirmed) |
| `no-overflow-true` | TRUE (confirmed) | TRUE (confirmed) |
| `no-overflow-false` | FALSE(OVERFLOW) (confirmed) | FALSE (confirmed) |
| `termination-true` | not confirmed: cannot read `loop_transition_invariant` ("Invalid entry in content") | TRUE (confirmed) |
| `termination-false` | FALSE(TERM) (confirmed) | FALSE (confirmed) |
| `valid-memsafety-true` | TRUE (confirmed) | not run: 4.2.2 has no memory-safety correctness-validation configuration ("memorysafety.config is not specified") |
| `valid-memsafety-false` | FALSE(valid-deref) (confirmed) | FALSE (confirmed) |

So every witness is confirmed by at least one validator, and fourteen of the sixteen runs
confirm. The two that do not are features the validator release lacks, not wrong witnesses.

Placements found by trial:
- An `assumption` in its own segment on the very statement the target points at leaves
  UAutomizer no accepted trace, so each assumption sits on the preceding `if`.
- For the overflow target, UAutomizer wants the column of the overflowing expression, not of its
  statement.
- CPAchecker 4.2.2 rejected as "invalid invariant" every `location_invariant` mentioning `x`
  inside the `if`-branch of the first `no-overflow-true.c` (it accepted `1 == 1` and an empty
  set). That program was replaced by the loop above.
