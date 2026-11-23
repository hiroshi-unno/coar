#!/usr/bin/env python3
"""Confirm that a functor program is unsafe by running it natively on a concrete bundle of modules.

RCaml verifies a functor once against its parameters' refinement-typed signatures: the problem it generates asks
the body's assertions to hold for EVERY bundle of modules satisfying the signatures' contracts, and a solution of
that problem types the body for every such bundle (instance sat implies program safe).  So one bundle that
satisfies the contracts and makes an assertion fail shows the program unsafe, and by the contrapositive the
generated problem is unsat -- with the whole signature as every unknown's dependency set, and a fortiori with any
smaller sets (a solution over smaller sets is one over the whole signature).  RCaml's own evaluator does not run a
functor body (its members have no definitions), so this is the evidence for a functor's unsat label.

For PROGRAM.ml this reads WITNESS.ml (OCaml modules defining every member and a top-level application of the
functor to them that calls its `main`) and WITNESS.smt2 (the same members as `define-fun`s and the NEGATION of the
conjunction of the parameters' contracts, followed by `(check-sat)`), and checks:
  run       PROGRAM.ml followed by WITNESS.ml, run by the `ocaml` toplevel, ends with `Assert_failure` escaping;
  contract  z3 answers `unsat` on WITNESS.smt2, so the bundle satisfies every contract.
The correspondence between the OCaml members and their SMT-LIB2 definitions is written by hand and is not
checked here; keep both to one-line arithmetic so it can be read off.  Integer overflow is not an issue for the
small constants used, and the script does not check for it.

Usage: functor_witness_replay.py [--z3 Z3] PROGRAM.ml WITNESS.ml WITNESS.smt2
Prints one line, `CONFIRMED ...` (exit 0) or `NOT CONFIRMED ...` (exit 1).
"""

import os
import subprocess
import sys
import tempfile


def main(argv):
    # an opam switch named z351 holding Z3 5.1 when there is one, else z3 on the PATH
    z3 = os.path.expanduser("~/.opam/z351/bin/z3")
    if not os.path.exists(z3):
        z3 = "z3"
    if len(argv) >= 2 and argv[0] == "--z3":
        z3, argv = argv[1], argv[2:]
    if len(argv) != 3:
        print(__doc__)
        return 2
    prog, wit_ml, wit_smt = argv
    with tempfile.TemporaryDirectory() as d:
        src = os.path.join(d, "replay.ml")
        with open(src, "w") as f:
            f.write(open(prog).read() + "\n" + open(wit_ml).read())
        r = subprocess.run(["timeout", "60", "ocaml", src], capture_output=True, text=True)
    out = r.stdout + r.stderr
    # the toplevel prints an uncaught exception as `Exception:` followed by it, and exits 2
    run_ok = r.returncode == 2 and " ".join(out.split()).startswith("Exception: Assert_failure")
    c = subprocess.run(["timeout", "60", z3, wit_smt], capture_output=True, text=True)
    contract_ok = c.stdout.strip().split("\n")[-1:] == ["unsat"]
    ver = subprocess.run([z3, "--version"], capture_output=True, text=True).stdout.strip()
    what = "run: %s; contract check: %s (%s)" % (
        "Assert_failure escaped" if run_ok else "no Assert_failure (rc=%d: %s)" % (r.returncode, out.strip()[-160:]),
        c.stdout.strip() or "no answer", ver)
    print("%s %s: %s" % ("CONFIRMED" if run_ok and contract_ok else "NOT CONFIRMED", prog, what))
    return 0 if run_ok and contract_ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
