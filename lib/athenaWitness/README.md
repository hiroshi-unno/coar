# athena-witness: SV-COMP witnesses for athena

Writes the SV-COMP verification witness (YAML exchange format 2.1,
https://gitlab.com/sosy-lab/benchmarking/sv-witnesses) for a result of athena
on one input file. Locations in the witness are positions in the input file
itself, read from the `source_map` of the transformation record that
Ptr2ArrFC writes beside its output (`lib/Ptr2ArrFC`, `src/record.ml`).

## Status

| result | property | witness |
| --- | --- | --- |
| TRUE | `unreach-call`, `no-overflow` | an `invariant_set` of the loop invariants and location invariants given by `--invariants`, none without it |
| TRUE | `termination` | an `invariant_set` of the loop transition invariants given by `--invariants` (else its loop invariants), none without it |
| TRUE | `valid-memsafety`, `valid-memcleanup` | none (exit 2): SV-COMP 2027 requires none |
| FALSE | `unreach-call` (of `reach_error`), `no-overflow`, `valid-deref`, `valid-free` | a `violation_sequence` of one `target` waypoint |
| FALSE, a program that creates threads (thread lines in `--invariants`) | `unreach-call`, `no-overflow` | a `violation_sequence` of format 2.2 (whatever `--format-version` says): a segment per move of the violating interleaving, each waypoint with its `thread_id`, then the violating thread's `target` (`src/threads.ml`) |
| FALSE, with thread lines | `no-data-race` | a `violation_sequence` of format 2.2 as above, whose last segment holds two `target` waypoints, the two conflicting accesses: the violating thread's (the thread that moved last when no line names it) and that of another thread standing with an access pending, past its check (`src/threads.ml`); none (exit 2) when no other thread has one |
| TRUE | `no-data-race` | none (exit 2): SV-COMP 2027 requires none |
| FALSE | `valid-memtrack`, `valid-memcleanup` | none (exit 2): needs format 2.3 |
| FALSE | `termination` | a `violation_sequence` of the stem's assumptions and one `cycle` segment per cycle line (at a loop statement, or before the statement a point of a goto loop, a do loop or a recursion stands before); none (exit 2) without a cycle line; when the cycle would be one waypoint `1`, the round as one `branching` cycle waypoint at the while loop of `main` that holds the round's loops, with no stem, or else the stem's while-loop evaluations (and the `if` right after each loop) as `branching` waypoints (`src/branching.ml`) |

A no-overflow target is placed at the first character of the operation the
check guards; when the path ends inside a check function, the targets that
call it are preferred.

## Build

Needs the opam packages `yaml`, `yojson` and `cmdliner`. It is a dune project of
its own, which the repository's build leaves out (`lib/dune`).

```sh
dune build --root lib/athenaWitness     # -> lib/athenaWitness/_build/default/bin/main.exe (the SV-COMP image installs it as athena-witness)
```

## Run

```sh
athena-witness --input IN.c --record OUT.p2a.json --property PROP.prp --result true|false
               [--task TASK.yml | --data-model ILP32|LP64]
               [--violated valid-deref|valid-free|valid-memtrack|valid-memcleanup]
               [--invariants LINES]
               --producer-version V [--producer-name MuVal] [--format-version 2.1] -o WITNESS.yml
```

- `--input` names the input file as the verifier was given it: that string is
  written as the witness's `input_files` entry and every location's
  `file_name`. Its SHA-256 must be the record's `input.sha256`.
- The data model is the task's `options.data_model`, else `--data-model`;
  there is no default, and when both are given they must agree. It must match
  the record's `input.machdep` (`gcc_x86_32` is ILP32, `gcc_x86_64` LP64).
- `--violated` names the sub-property of a `valid-memsafety` property file
  that was found violated, and the witness's `specification` is that
  sub-property's formula. Without it, the sub-property of the first target in
  the source map (by input line and column) is taken and named on stderr.
- For a program that creates threads, `--invariants` also holds the thread
  lines: `(thread (index K) (errors (L C) ...) [(created-by C (loc L C))])`
  for each thread, whatever the result, and after FALSE with a path
  `(thread-create (thread K) (child J) (loc L C))`,
  `(thread-step (thread K) (loc L C) (before (L C) ...))` and
  `(thread-error (thread K) [(loc L C)])`, in the interleaving's order, over
  debug locations of Ptr2ArrFC's output. A create becomes a `function_enter`
  waypoint at the `)` of the input's `pthread_create` call (which registers the
  created thread as the next `thread_id`), a step an `assumption` (constraint
  `1`) at the input statement it starts, unless it is inside a statement or at
  a loop, and the error line the `target`. Without an error line, the target is
  the first one the `reach_error` calls of some thread stand at, and that
  thread is registered by its chain of `pthread_create` calls.
- `--invariants` names the lines CoAR prints after its verdict on the direct
  LLVM route (`-p llvmsafe` with the LLVM frontend's `witness` setting), one
  per loop head of Ptr2ArrFC's output:
  `(invariant (loc LINE COLUMN) (function "F") (vars (X signed|unsigned WIDTH [global]) ...) EXPR)`
  or `(skipped [(loc LINE COLUMN)] (function "F") "REASON")`, EXPR an
  S-expression over the output's variables in linear integer arithmetic. Each
  top-level conjunct of EXPR is written as C over the input's names (the
  record's `names`, role `program`) with every variable and numeral a
  `long long`, or dropped, which only weakens the invariant: a conjunct with a
  name the input does not have, or with a subterm whose range, computed from
  the variables' types, may not fit a `long long`. Locations go back to the
  input through the source map's loop heads; an input loop that several output
  loops come from gets the disjunction of their invariants, and none unless
  every one of them has an invariant line. What was dropped is named on stderr.
- When the source map holds several targets for the property, the result
  does not say which one is reached; the first by input line and column is
  taken, and stderr says so, naming the candidates' lines
  (`guessed the target: N candidates for P on lines L1, L2, ...`).
  `--target-line L` keeps the candidates on line L (a caller that learnt the
  line from another run, such as the SV-COMP wrapper's per-line reruns of a
  no-overflow violation); a line with none of them leaves the guess.

Exit status: 0 the witness was written; 2 this result gets no witness (the
reason on stderr, nothing written); 1 an error (nothing written).

## Tests

```sh
test/athena_witness/run_tests.py [--ptr2arr PTR2ARR.exe] [--validate validate.sh] [--keep DIR]
```

Each case runs the executable on an input under `test/athena_witness/cases`, a property
file under `test/athena_witness/properties` and a record, and checks the exit status, the
witness's fields and stderr; every witness written is then checked by
witnesslint (`script/svcomp/validation/validate.sh --validator none`). The
records are the hand-written ones under `test/athena_witness/records`, or, with `--ptr2arr`,
made by running that Ptr2ArrFC on the inputs, with the same expectations.
