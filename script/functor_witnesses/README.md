# Witness bundles for unsafe functor programs

RCaml verifies a functor once against its parameters' signatures, so the problem it generates for the functor body
is satisfiable only if the body is safe for every bundle of modules that satisfies the signatures' contracts. One
bundle that satisfies the contracts and makes an assertion fail therefore shows the problem unsatisfiable. RCaml's
own evaluator cannot find such a run (the members of a functor parameter have no definitions), so the bundle is
written by hand, here.

For a program `<name>.ml` (its basename; the programs are under `benchmarks/OCaml/safety/functors/`):

- `<name>.ml` defines one module per functor parameter and applies the functor to them, calling its `main`;
- `<name>.smt2` defines the same members as `define-fun`s (an abstract type read as `Int`), asserts the negation
  of the conjunction of the parameters' contracts, and ends with `(check-sat)`.

`python3 -I script/functor_witness_replay.py <program> <name>.ml <name>.smt2` runs the program followed by the
bundle in the `ocaml` toplevel (an `Assert_failure` must escape) and asks Z3 for `unsat` on the contract file, and
`script/gen_rcaml_dq_corpus.py` uses its `CONFIRMED` as the evidence of an `unsat` label. Keep each member to
one line of arithmetic, so that the OCaml definition and the `define-fun` can be compared by eye: that
correspondence is not checked mechanically.
