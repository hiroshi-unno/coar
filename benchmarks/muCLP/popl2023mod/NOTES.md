# Notes on third-party programs in this corpus

Most files here are this repository's own muCLP encodings. Two groups encode other authors' benchmarks, and a user of
them should know the following. The encodings are kept as generated and are not edited here.

## `pldi2013_industrial_*`, `pldi2013_small_*`: PLDI 2013 CTL benchmarks

Encodings of the CTL benchmarks of Byron Cook and Eric Koskinen, *Reasoning about nondeterminism in programs*,
PLDI 2013, https://doi.org/10.1145/2491956.2491969. The `.c` programs are not here: `pldi2013_<dir>_<name>.c.hes`
encodes `benchmarks/C/ctl/pldi2013ctl/<dir>/<name>.c`, and each `.hes` states that the CTL property holds at every
initial state (the top formula quantifies the nondeterministic initial values universally). The `-succeed` / `-fail`
suffix is the original authors' label, not an oracle. `pldi2013_industrial_28-pimpEF-succeed.c.hes`,
`pldi2013_industrial_54-pandEG-succeed.c.hes` and `pldi2013_industrial_56-pandAG-succeed.c.hes` are `invalid`: their
labels are rows of the register of known label errors, `benchmarks/KNOWN_LABEL_ERRORS.tsv`, with the argument (the
names are kept as received). And:

- `pldi2013_industrial_12-AGimpEF-succeed` (holds), `pldi2013_industrial_27-pimpEF-fail` (fails) and
  `pldi2013_industrial_40-EFandAG-fail` (fails) -- the names give the verdict of the program, but the paper's
  Figure 7 states the opposite expected result for rows 12, 27 and 40. The programs here, not the names, are what
  differ from the paper: 12 and 40 are a version of OS fragment 3 whose last loop can always exit into `keR = 1`
  (40's property is the negation of 12's), and 27 has `servers = 4`, so `resp` never exceeds 4 and `EF(resp > 5)`
  fails from `c = 6`.

`benchmarks/C/ctl/pldi2013ctl/NOTES.md` gives the argument for each.

## `cav2015ltl-hes/`: CAV 2015 LTL benchmarks

Encodings of the `coolant/` and `decision-predicates/` programs of the LTL benchmarks of Dietsch, Heizmann,
Langenfeld and Podelski, *Fairness Modulo Theory: A New Approach to LTL Software Model Checking*, CAV 2015, https://doi.org/10.1007/978-3-319-21690-4_4 (the
programs are in `github.com/ultimate-pa/ultimate`, `trunk/examples/LTL/`; the decision-predicates set is Cook and
Koskinen's, *Making prophecies with decision predicates*, POPL 2011,
https://doi.org/10.1145/1926385.1926431). They were generated from the authors' 2015 benchmark archive with one local fix:

- `decision-predicates/13-windows_os_frag1.c.hes` -- encodes the program with `a = r = 0;` where the original
  writes `A = R = 0;`. The original's `A` and `R` are declared nowhere; its globals are `a` and `r`, which its property
  `[](AP(a != 0) ==> <>AP(r != 0))` reads, so the original does not compile and the fix is the evident intent.
  The same fix is applied when `benchmarks/C/ltl/cav2015ltl` is fetched.

## How the pldi2013 files relate to today's C frontend

These files are kept as generated and are not regenerated: each is a well-defined muCLP problem whose answer is fixed by
the file itself. Today's C frontend (`printer.json -p cctl`, on the C programs of `benchmarks/C/ctl/pldi2013ctl`)
prints 26 of them differently, and each difference is listed here:

- 25 differ only in the top-level binder of the initial values: these files bind them with `exists`, today's print
  with `forall` (a CTL property holds at every initial state, whatever its outermost operator). The 25 are
  `pldi2013_industrial_33-EFandEG-fail.c.hes`, `pldi2013_industrial_34-EFandEG-succeed.c.hes`, `pldi2013_industrial_35-EFandAG-fail.c.hes`, `pldi2013_industrial_36-EFandAG-succeed.c.hes`, `pldi2013_industrial_45-EFEG-fail.c.hes`, `pldi2013_industrial_46-EFEG-succeed.c.hes`, `pldi2013_industrial_47-EFAG-fail.c.hes`, `pldi2013_industrial_48-EFAG-succeed.c.hes`, `pldi2013_industrial_49-EFEG-fail.c.hes`, `pldi2013_industrial_50-EFEG-succeed.c.hes`, `pldi2013_industrial_51-EFAG-fail.c.hes`, `pldi2013_industrial_52-EFAG-succeed.c.hes`, `pldi2013_small_efafp-succeed.c.hes`, `pldi2013_small_efegp-fail.c.hes`, `pldi2013_small_efegp-succeed.c.hes`, `pldi2013_small_egefp-fail.c.hes`, `pldi2013_small_egefp-succeed.c.hes`, `pldi2013_small_egimpefp-succeed.c.hes`, `pldi2013_small_neg-afagp-fail.c.hes`, `pldi2013_small_neg-afagp-succeed.c.hes`, `pldi2013_small_neg-afp-fail.c.hes`, `pldi2013_small_neg-afp-succeed.c.hes`, `pldi2013_small_neg-agafp-fail.c.hes`, `pldi2013_small_neg-agafp-succeed.c.hes`, `pldi2013_small_neg-agimpefp-fail.c.hes`. These files therefore state "for some
  initial state" of an `E` property. Their verdict as C programs differs for one of them,
  `pldi2013_small_neg-agafp-succeed.c.hes` (`valid` here, `invalid` for the C program, three runs each): every initial
  state must have the property, the value `init()` draws for `x` included, and from `x > 0` it fails; this file's
  `exists` and its choice of `x` along the path give the other question. For
  `pldi2013_industrial_50-EFEG-succeed.c.hes` and `pldi2013_industrial_52-EFAG-succeed.c.hes` both readings give
  `valid`, because the never-assigned `__rho_*` names these programs read are fresh draws at each read; for the other
  22 the two binders give the same answer. `benchmarks/C/ctl/pldi2013ctl/NOTES.md` gives the argument for the C
  programs.
- `pldi2013_small_afp-succeed.c.hes` differs in its body: today's print has C's `(!y) > 0` (that is, `y == 0`), where
  this file has `not (y > 0)`; its verdict is the same either way.

A corrected set, if one is wanted, is generated under new names; these files stay as they are.

## How the cav2015ltl-hes files relate to today's C frontend

Also kept as generated. The C frontend's handling of three cases in its LTL-to-Büchi step (a parenthesised formula
handed to ltl3ba, an empty never claim, a state with no transition) changes the print (`printer.json -p cltl`) of four of the 41 C programs
(`script/fetch_benchmarks.sh cav2015ltl`, Ultimate commit `4636c345`): `04-toylinarith1`, `05-toylinarith2`,
`09-postgreSQL_dropbuf_prop1` and `11-apache_accept_liveness` get a different Büchi automaton, so different state names
and equations. MuVal answers the print with and without that handling of each of the four alike (`invalid`, `valid`,
`invalid`, `invalid`), the same as these files. `13-windows_os_frag1` needs the fetch's patch of `A`/`R` to `a`/`r`
(above) before the frontend reads it. How the other changes of the C frontend since these files were generated
bear on them is not measured.

The corpus's other 300 programs, RERS 2012's `P14`-`P19` (`benchmarks/C/ltl/cav2015ltl/res2012`), have no encoding
here. Their encodings by today's frontend are generated at fetch time, `script/fetch_benchmarks.sh
muclp-cav2015ltl`, into `benchmarks/muCLP/cav2015ltl`.
