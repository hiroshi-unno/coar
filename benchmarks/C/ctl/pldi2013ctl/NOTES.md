# Notes on the PLDI 2013 CTL benchmarks

**Source.** The CTL benchmarks of Byron Cook and Eric Koskinen, *Reasoning about nondeterminism in programs*,
PLDI 2013, pp. 219-230, https://doi.org/10.1145/2491956.2491969. `small/` holds the small benchmarks of the paper's
Figure 6 and `industrial/` the industrial ones of its Figure 7 (Windows OS fragments, PostgreSQL pgarch, Software
Updates), numbered as in that figure. The paper gives no download ("please contact the authors"); no public git
repository of these files is known. The files are kept as received and are not edited here.

`ctl.h` is the header the files include; it is a stub for a C compiler (`nondet()` is a read of `_NONDET`, the
temporal operators are functions returning 1) and carries no semantics of its own.

## How the programs are read

CoAR answers these files with `-p cctl` under the following reading, which is also the one the verdicts below use.

- **Every initial state.** The property must hold at **every** initial state that `init()` allows, whatever the
  property's outermost operator; `assume(e)` blocks (discards) a run on which `e` is false.
- **A draw in `init()` is a value of the initial state.** A variable that `init()` assigns from `nondet()` (for
  example `__rho_666_ = nondet();` in the OS fragment 4 programs, or `__rho_1_ = nondet(); x = __rho_1_;` in
  `small/neg-agafp-succeed.c`) is bound with the other initial values; a path quantifier does not choose it. The corpus
  needs this reading: `industrial/41-EGandEG-fail.c` asks `EG(phi_io_compl != 1) && EG(phi_nSUC_ret != 1)`, where
  `__rho_666_ > 0` forces `phi_io_compl = 1` and `__rho_666_ <= 0` forces `phi_nSUC_ret = 1`; were the draw a choice,
  each conjunct would pick its own value and the property would hold, against its label and Figure 7.
- **A never-assigned `__rho_<k>_` name is a fresh draw at each read.** The files encode each nondeterministic choice
  as a "rho" variable, as the paper's Section 5.2 describes (`if (read()) C1 else C2` becomes
  `rho := *; if (rho > 0) C1 else C2`), but keep only the reads: 28 of the 100 files that use `__rho_` names read one
  that is neither declared nor assigned. The C frontend reads such a name as a fresh nondeterministic value at each
  statement that reads it, as `NONDET` is. Read instead as values fixed by the initial state,
  `industrial/50-EFEG-succeed.c` and `industrial/52-EFAG-succeed.c` would fail (from an initial state with
  `got_SIGHUP > 0` and `__rho_1_ <= 0`, resp. `__rho_3_ <= 0`, the first loop iteration breaks out and `wakend` stays 1
  for ever); under the fresh-draw reading both hold, as their names and Figure 7 say.

## What a file name states

The `-succeed` / `-fail` suffix is the authors' label. It is not an oracle. The files whose label is wrong for the
program in the file under the reading above (`industrial/28-pimpEF-succeed.c`, `industrial/54-pandEG-succeed.c`,
`industrial/56-pandAG-succeed.c`, `small/neg-agafp-succeed.c`) are rows of the register of known label errors,
`benchmarks/KNOWN_LABEL_ERRORS.tsv`, each with its argument; the files keep their names. Below are the files whose
name is right for the program but disagrees with Figure 7's *expected* column.

### Names that match the program but not the paper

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

## Related encodings

`benchmarks/muCLP/popl2023mod/pldi2013_industrial_*.c.hes` and `pldi2013_small_*.c.hes` are muCLP encodings of these
programs (`pldi2013_<dir>_<name>.c.hes` encodes `<dir>/<name>.c` here). The notes above apply to them, except where
that directory's `NOTES.md` says an encoding asks a different question from the program.
