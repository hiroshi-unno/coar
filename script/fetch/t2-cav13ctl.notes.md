# Notes on these files (written by script/fetch_benchmarks.sh)

**Source.** The 28 T2 transition systems `test/cav13-ctl-examples/P1.t2` ... `P28.t2` of `https://github.com/mmjb/T2` at
`master` = `10f137385078750799e28bbb441d2cdca00cb40e` (2018-02-12), upstream's bytes. By their variables and properties
they are the programs of rows 1-28 of Figure 7 of Byron Cook and Eric Koskinen, *Reasoning about nondeterminism in
programs*, PLDI 2013, https://doi.org/10.1145/2491956.2491969 (the C files are `benchmarks/C/ctl/pldi2013ctl/industrial/`),
and their comments are E-HSF's clause notation; T2 states neither, so the correspondence is read from the files.

**The properties.** A T2 file carries no property. T2 registers one for each file in `src/programTests.fs` (lines
320-347 at that commit): `register_CTL_SAT_test FILE PROPERTY None` (T2 must prove it at every target of `START`) or
`register_CTL_UNSAT_test` (T2 must refute it). Verbatim, in T2's CTL syntax:

| file | registration | property |
| --- | --- | --- |
| `P1.t2` | SAT | `[AG](varA != 1 \|\| [AF](varR == 1))` |
| `P2.t2` | SAT | `[EF](varA == 1 && [EG](varR != 5))` |
| `P3.t2` | SAT | `[AG](varA != 1 \|\| [EF](varR == 1))` |
| `P4.t2` | SAT | `[EF](varA == 1 && [AG](varR != 1))` |
| `P5.t2` | SAT | `[AG](varS != 1 \|\| [AF](varU == 1))` |
| `P6.t2` | SAT | `[EF](varS == 1 \|\| [EG](varU != 1))` |
| `P7.t2` | SAT | `[AG](varS != 1 \|\| [EF](varU == 1))` |
| `P8.t2` | SAT | `[EF](varS == 1 && [AG](varU != 1))` |
| `P9.t2` | SAT | `[AG](varA != 1 \|\| [AF](varR == 1))` |
| `P10.t2` | SAT | `[EF](varA == 1 && [EG](varR != 1))` |
| `P11.t2` | SAT | `[AG](varA != 1 \|\| [EF](varR == 1))` |
| `P12.t2` | SAT | `[EF](varA == 1 && [AG](varR != 1))` |
| `P13.t2` | SAT | `[EG](varP1 != 1) \|\| [EG](varP2 != 1)` |
| `P14.t2` | SAT | `[EG](varP1 != 1) \|\| [EG](varP2 != 1)` |
| `P15.t2` | SAT | `[EF](varP1 == 1) && [EF](varP2 == 1)` |
| `P16.t2` | SAT | `[AG](varP1 != 1) \|\| [AG](varP2 != 1)` |
| `P17.t2` | SAT | `[AG]([AF](varW >= 1))` |
| `P18.t2` | SAT | `[EF]([EG](varW < 1))` |
| `P19.t2` | SAT | `[AG]([EF](varW >=1))` |
| `P20.t2` | SAT | `[EF]([AG](varW < 1))` |
| `P21.t2` | SAT | `[AG]([AF](varW == 1))` |
| `P22.t2` | SAT | `[EF]([EG](varW != 1))` |
| `P23.t2` | SAT | `[AG]([EF](varW == 1))` |
| `P24.t2` | SAT | `[EF]([AG](varW != 1))` |
| `P25.t2` | SAT | `(varC <= 5) \|\| ([AF](varR > 5))` |
| `P26.t2` | UNSAT | `(varC > 5) && [EG](varR <= 5)` |
| `P27.t2` | UNSAT | `(varC <= 5) \|\| [EF](varR > 5)` |
| `P28.t2` | UNSAT | `(varC > 5) && [AG](varR <= 5)` |

These are the T2 authors' regression expectations, not an independent oracle. The tracked
`benchmarks/LTS/mucal/t2_cav13ctl/*.mucal` state each property for `-p ltsmucal`, one file per registration.
