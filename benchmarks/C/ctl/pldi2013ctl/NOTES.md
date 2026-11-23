# Notes on the PLDI 2013 CTL benchmarks

**Source.** The CTL benchmarks of Byron Cook and Eric Koskinen, *Reasoning about nondeterminism in programs*,
PLDI 2013, pp. 219-230, https://doi.org/10.1145/2491956.2491969. `small/` holds the small benchmarks of the paper's
Figure 6 and `industrial/` the industrial ones of its Figure 7 (Windows OS fragments, PostgreSQL pgarch, Software
Updates), numbered as in that figure. The paper gives no download ("please contact the authors"); no public git
repository of these files is known. The files are kept as received and are not edited here.

**What a file name states.** The `-succeed` / `-fail` suffix is the authors' label. It is not an oracle: below are the
industrial files whose label is wrong for the program in the file, or disagrees with Figure 7's *expected* column.
Verdicts below are read from the program and its `__phi` under these semantics: the property must hold at **every**
initial state that `init()` allows, and `assume(e)` blocks (discards) a run on which `e` is false.

## A wrong name

- `industrial/28-pimpEF-succeed.c` -- **the property fails**, so the name should read `-fail`. Property:
  `c <= 5 \/ EF(resp > 5)`, with `c` any positive initial value. The body runs its loop only under `if (c <= 5)`;
  from the initial state `c = 6` the loop is skipped and `resp` stays 0 forever, so `c <= 5` is false and
  `EF(resp > 5)` is false. The file's own trailing comment traces a run from `c = 6`. Figure 7 (row 28, expected
  "fail") agrees with this verdict.
- `industrial/54-pandEG-succeed.c` and `industrial/56-pandAG-succeed.c` -- **the property fails** (`invalid`); as
  with 28, the name holds only at some initial states. The names are kept as received. Properties: `c > 5 /\ EG(resp <= 5)` and `c > 5 /\ AG(resp <= 5)`,
  with `c` any positive initial value and `servers = 4`. In 54, from `c > 5` the branch `assume(c < curr_serv)` is
  always blocked, so every run takes the other branch four times and ends with `resp = 4`. In 56, from `c > 5` the
  loop (under `if (c <= 5)`) is skipped and `resp` stays 0. So each property holds exactly from the initial states with
  `c > 5`, and fails from `c = 1..5` because of its first conjunct. Figure 7 (rows 54 and 56, expected "succeed")
  follows the "some initial state" reading. Under the semantics above both fail. FMCAD 2014 (Cook, Khlaaf and
  Piterman) reports the "succeed" of Cook and Koskinen's tool on these two properties as a bug of that tool.

## Names that match the program but not the paper

In these three the name gives the verdict of the program in this directory, but Figure 7 states the opposite
expected result. The likeliest reading is that the paper's programs differ from these copies (the authors' sources
were not available to compare). Use the verdict, not the figure, with these files.

- `industrial/12-AGimpEF-succeed.c` -- **holds**; Figure 7 row 12 (OS frag. 3, `AG(p => EF q)`) expects "fail".
  The file is version 2 of the OS frag. 3 program (`11-AGimpEF-succeed.c`) with the decrement of `k5` guarded by the
  same test twice, `if (__rho_56_ > 0) { if (__rho_56_ > 0) k5--; }`, which is the same transition relation as
  version 2. Every `keA = 1` state can reach `keR = 1`: in the last loop, taking `__rho_56_ > 0` at every iteration
  brings `k5` to 0, and the loop exits into `keR = 1`.
- `industrial/40-EFandAG-fail.c` -- **fails**; Figure 7 row 40 (OS frag. 3, `EF(p /\ AG !q)`) expects "succeed".
  Same program as 12, and its property `EF(keA = 1 /\ AG keR != 1)` is the negation of 12's, so it fails because 12
  holds.
- `industrial/27-pimpEF-fail.c` -- **fails**; Figure 7 row 27 (S/W Updates, `p => EF q`) expects "succeed". Property:
  `c <= 5 \/ EF(resp > 5)`. Here `servers = 4`, every loop iteration decrements `curr_serv` and increments `resp` by
  at most one, so `resp <= 4` on every path; from the initial state `c = 6` the property is false. (With
  `servers = 8`, as in `25-pimpAF-succeed.c`, it would hold, which may be the program the figure describes.)

No reading of the initial states makes the names of 27 and 28 right together: under "at every initial state" both
fail, and under "at some initial state" both hold (from `c = 1`).

## Related encodings

`benchmarks/muCLP/popl2023mod/pldi2013_industrial_*.c.hes` and `pldi2013_small_*.c.hes` are muCLP encodings of these
programs (`pldi2013_<dir>_<name>.c.hes` encodes `<dir>/<name>.c` here), so the notes above apply to them too.

## Three labels that assume "some initial state" (2026-11-02)

Under the semantics stated above (every initial state), three files labelled `-succeed` fail:

- `industrial/50-EFEG-succeed.c` (`EF EG(wakend != 1)`) and `industrial/52-EFAG-succeed.c` (`EF AG(wakend != 1)`):
  from an initial state with `got_SIGHUP > 0` and `__rho_1_ <= 0` (50) or `__rho_3_ <= 0` (52) the first loop
  iteration breaks out and `wakend` stays 1 for ever. The paper's Figure 7 expects both to hold. They would hold if
  each read of the never-assigned `__rho_*` names were a fresh nondeterministic value (`NONDET` already is one: the
  frontend reads it as a draw at each read); the files leave
  these names unassigned, so as written their values are fixed by the initial state.
- `small/neg-agafp-succeed.c` (`EF EG(p <= 0)`): from `x > 0`, `p` grows at every step. The file states the negation
  of `AG AF(p > 0)`, and the negation of "for every initial state" is not "for every initial state, the negation":
  both fail under this semantics.

`ctl.h` is the header the files include; it is a stub for a C compiler (`nondet()` is a read of `_NONDET`, the
temporal operators are functions returning 1) and carries no semantics of its own.

## How `__rho_<k>_` names are read (2026-11-03)

The files encode each nondeterministic choice as a "rho" variable, as the paper's Section 5.2 describes
(`if (read()) C1 else C2` becomes `rho := *; if (rho > 0) C1 else C2`), but keep only the reads: many `__rho_<k>_`
names are neither declared nor assigned. The C frontend reads such a name as a fresh nondeterministic value at each
statement that reads it; a `__rho_` name that `init()` draws once (`__rho_666_ = nondet();` in the OS fragment 4
programs) is one choice. 28 of the 100 files that use `__rho_` names read one that is neither declared nor assigned.
Under this reading `50-EFEG-succeed` and `52-EFAG-succeed` hold, as their names and the paper's Figure 7 say.

## A draw in `init()` is a value of the initial state (2026-11-11)

`small/neg-agafp-succeed.c` draws `x` in `init()` (`__rho_1_ = nondet(); x = __rho_1_;`). Read as a value of the
initial state, it is bound with the other initial values, every initial state must have the property, and from
`x > 0` the property `EF EG(p <= 0)` fails; read as a choice a path makes, `EF` could pick `x <= 0` and the property
would hold, as the label says. The first reading is the one the corpus needs elsewhere: `industrial/41-EGandEG-fail.c`
draws `__rho_666_` in `init()` and asks `EG(phi_io_compl != 1) && EG(phi_nSUC_ret != 1)`, where `__rho_666_ > 0`
forces `phi_io_compl = 1` and `__rho_666_ <= 0` forces `phi_nSUC_ret = 1`; read as a choice, each conjunct would pick
its own value and the property would hold, against its label and the paper's Figure 7. So the C frontend reads a draw
in `init()` as an initial value, `neg-agafp-succeed` fails, and its label is one more that assumes "some initial
state": the program is `agafp-fail.c`'s, and the label reads "the program does not satisfy `AG AF(p > 0)`" as "the
program satisfies `EF EG(p <= 0)`", which holds when there is one initial state and not when there are several.
