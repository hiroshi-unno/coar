# UCHC forms of the POPL 2014 games, printed from their muCLP files

Beyene, Chaudhuri, Popeea and Rybalchenko, "A constraint-based approach to solving games on infinite graphs", POPL
2014, pp. 221-233, https://doi.org/10.1145/2535838.2535860 (Table 1).

Each file here is the UCHC form of one muCLP file of `benchmarks/muCLP/popl2014_games/` (same stem), printed by
main.exe's Printer with `muclp_format = UCHC`: a greatest-fixpoint (safety) query through its dual, a least-fixpoint
(reachability) query directly, so that the muCLP file is the single source of this form. The first line the printer
writes says which verdict of the query the system's `sat` stands for; the `expected:` line and the file name's
suffix carry the label. The two games whose muCLP query mixes least and greatest fixpoints (the Buchi game
`cinderella_cap1_4_buchi_no_overflow` and the parity game `cinderella_cap1_4_parity_win0_or_win2`, G4 and G5) have
no UCHC form, and the printer refuses them.

The hand-written UCHC files of `benchmarks/UCHC/popl2014_games/` stay beside these; which of the two is kept is
undecided. To regenerate:

```bash
printf '["Printer",{"muclp_format":["UCHC"]}]\n' > /tmp/uchc.json
./_build/default/main.exe -c /tmp/uchc.json -p muclp benchmarks/muCLP/popl2014_games/<stem>_valid.hes
```
