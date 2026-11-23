#!/usr/bin/env python3
"""Generate dependency-quantified instances from OCaml programs with RCaml, and label each one soundly.

RCaml's universal-interface encoding of predicate polymorphism (`pred_poly_encoding = Universal_interface`)
checks a predicate-polymorphic definition once, for every behaviour of its functional parameters, and emits a
problem in the dependency-quantified syntax (`set-logic DQHORN`, `declare-forall-fun`, `declare-dep-exists-fun`).
The encoding is sound: a solution types the program, so INSTANCE SAT IMPLIES PROGRAM SAFE.  It is not known to be
complete, so a safe program does not make its instance sat, and an instance is a benchmark only with a label that
rests on evidence about the instance itself.  Two kinds of evidence are accepted, and nothing else:

  unsat  RCaml's bounded concrete evaluator found a run of the program that violates the assertion (RCaml run with
         `report_counterexample`, default copying encoding), and that run REPLAYS in native OCaml
         (script/rcaml_replay.py, the same check as script/check_rcaml_runs.sh: an implementation sharing nothing
         with the evaluator).  The program is then unsafe, and by the contrapositive of the encoding's soundness
         the instance is unsat.  Used only when the program yields exactly one instance, so the run and the
         instance are about the same assertion.
  unsat  (a functor's witness bundle; accepted by the maintainer on 2026-11-10) RCaml's evaluator does not run a
         functor body, whose members have no definitions.  For a program FILE.ml with a bundle
         script/functor_witnesses/<basename of FILE>.{ml,smt2} (concrete modules for the parameters, applied to the
         functor, and the same members as define-funs under the negated contracts), script/functor_witness_replay.py
         must print CONFIRMED: the program fails natively under the bundle and Z3 finds the bundle satisfies every
         contract.  The instance asks the body to be safe for every bundle satisfying the contracts, so it is unsat
         (with any dependency sets).  Also used only when the program yields exactly one instance.
  sat    PCSat (config/solver/pcsat.json with `check_solution` and `singleton_fn_check_solution` on) answers sat on the instance FILE as printed,
         and its re-verification of the solution (WitnessChecker: every clause of the problem as read, with the
         solution substituted, is valid by Z3) reports passed >= 1, unchecked 0, failed 0.
  sat    (from the program) all of: (i) RCaml with the default (copying) encoding answers `valid` on the program,
         with its constraint solver's solution re-verified (`check_solution` on: at least one report on stderr, and
         every one says passed >= 1, unchecked 0, failed 0); `valid` means the copying problem (or the problem with
         one shared instance per use, whose solution is one of the copying problem) has a solution; and (ii) the
         printer run again with `verbose` (and the shared-instance attempt off) prints the same dump, and for every
         definition checked once whose universals the instance declares, its `[pred_poly] record` line and the
         `[pred_poly] copies` line say:
           rec    it is not `let rec`;
           heads  every clause it emits once has exactly one positive predicate atom, one of its renamed predicates
                  P' (Horn, its head a P', so its universals occur only in bodies: conditions H and E);
           use    each of its predicates has at most one copy that was not copied again and at most one copy among
                  the problem's constraints, and some has one (one use; a use inside a definition that is itself
                  copied per use is copied with it and counts again).
         Then the instance is satisfiable: checking a definition once is as satisfiable as copying it for Horn
         emitted clauses whose heads are the renamed predicates (take each P' to be the least model of those
         clauses with the universals as parameters, which is monotone in them, so it lies below the use's copy at
         every interpretation of the universals below the use's instance), and with one use the shared first-order
         argument refinement is that use's instance; RCaml's elimination and the skolemisation of the interface
         premise preserve satisfiability.  A safe program with two uses of a definition checked once can have an
         unsatisfiable instance, which is why `use` is checked.
         With `--encoding fu` (the full-universal encoding, `pred_poly_encoding = Full_universal`: a first-order
         argument's refinement is a universal that each use instantiates, not one predicate shared by all uses)
         `use` is checked only for a definition whose record names a shared refinement (one the encoding could not
         make universal); for the others any number of uses is admitted, since each use's copy of the type is
         that use's instance and the argument above applies to every use separately.  `rec` is not checked under
         fu: the encoding types a recursive call at the definition's own universals (monomorphic recursion),
         copying types it at the copy's own predicates, and the argument above needs only that the emitted clauses
         meet `heads`; a universal may occur in a head of the bound (a recursive call's requirement on its
         first-order argument), which the argument does not use.  A definition checked once with polymorphic
         recursion (`polymorphic_recursion_check_once`; the record says `recursive=poly`) fails `rec` under every
         encoding: its recursive calls are typed at other instances, and exactness is not claimed for it.
  unsat  (a refutation of SPEC; accepted by the maintainer on 2026-11-11, "verify the refutation and make it a rule")
         script/rcaml_dq_small.py --refute-spec FILE prints `unsat verified:N`: SPEC(FILE) (each dependent unknown
         specialised at the instances it is used with; the small instances' paragraph below) is unsat for Z3's Horn
         engine, run again with proofs on, and every step of the ground derivation of false that its proof gives is
         re-verified in the script's own terms: a ground instance of a clause of SPEC as the script built it, whose
         body atoms are earlier steps and whose arithmetic side condition Z3 checks VALID, an uninterpreted element
         read as a free constant.  Every solution of the instance gives a model of SPEC (each specialised
         predicate read as the dependent unknown at the instance's relations), so the instance is unsat.  Tried on every instance not already labelled unsat by
         a replayed run, except --encoding ghost (no universal); the transformation refuses some shapes (a chained
         interface, polymorphic recursion's dependent instances), and then this rule does not apply.
Anything else is published UNLABELLED with the reason.  Both kinds of evidence on one instance is a CONFLICT: the
encoding, the evaluator, the replay or the checker is wrong; it is printed, labelled `conflict`, and the exit
status is 1.  A solver's own `unsat` on an instance is recorded in the manifest and is not a label.

For each program FILE.ml:
  1. dump: main.exe -c config/solver/rcaml_ppuniv_printer.json -p ml FILE (RCaml's elimination on, no PCSat
     preprocessing); the dump is split into one instance per `(set-logic ...)`; a dump without a
     `declare-forall-fun` means the encoding copied every definition (the program is not generator input), and the
     reasons RCaml gives (`[pred_poly] ... copied per use: ...` under `verbose`) are recorded;
  2. class: script/witness_obligations.py --class (the corpus placement: DQpCSP / DQpfwCSP / ..., with
     the features D K E U) and script/dqpcsp_horn_class.py (the Horn shape of the asserts);
  3. labels as above (the program-verdict `sat` needs one more printer run, with `verbose`);
  4. the instance is written to OUT/<class>/rcaml_generated/<name>_<label>.smt2 (with OUT = benchmarks, the corpus
     directory of its class, as the least-class rule places files), where <name> is the program's path below
     benchmarks/OCaml (in the layout before 2026-11-09) with every character other than a letter, a digit or '_' turned into '_' (and __<k> for the
     k-th instance of a program with several), and a manifest row is written: instance, source, class, features,
     Horn shape, label, evidence, solver answer, and the program-verdict check (`prog`: `pass: ...` with the
     definitions checked, or `fail: <condition> ...`, or `-` when not reached).

Small instances (--small; off by default, so the corpus of whole-program instances is generated as before).  Each
instance is also turned into its SMALL form by script/rcaml_dq_small.py, run in a process of its own: the uses'
instantiations made explicit (each interface `(forall a. X(a) => K(c, a)) /\ P'(X, y) => Q(c, y)` becomes
`P'(lambda a. s(K)(c, a), y) => Q(c, y)`), the clients resolved into the assertions or replaced by s, and only the
clauses that mention a dependent unknown kept: a DQpCSP instance in the shape of the hand-made `DQpCSP/arm` files.
s is the least model of the clients' predicates (sigma=lfp) or, under --small-sigma auto (the default) when the least
model does not converge, and under --small-sigma spec always, the clients' part of a model of SPEC (the instance with
each dependent unknown specialised at the instances it is used with, a first-order Horn system) found by Z3's Horn
engine (sigma=spec); when SPEC has no model, of SPEC without the goals the small form keeps.  It is written to
OUT/<class>/rcaml_small/<name>_small_<label>.smt2, with a manifest row, and labelled by these rules only
(the conditions (a)-(c) proved for the small instances):
  unsat  the whole instance is labelled unsat (by any unsat rule above), and the small form says `he=ok` (every
         kept clause has at most one unknown in its head, a dependent one, and every universal in a body): then a
         solution of the small form gives one of the whole instance (its closed clauses were checked valid under s
         when it was built, whatever s is), so the whole instance's unsat makes it unsat;
  sat    the whole instance is labelled sat (either rule above), `he=ok` and sigma=lfp: the least model of the whole
         instance is then a solution, and its dependent part solves the small form; or PCSat answers sat on the small
         FILE with its solution re-verified, as for a whole instance; or sigma=spec from a model of SPEC itself (not
         the one without kept goals) that Z3 re-verifies clause by clause (`spec-model=verified:N`), with `he=ok` and
         no clause keeping a universal free outside a definition (`spec-free=0`): then the whole instance and the
         small form are both satisfiable.
A program whose instance the transformation refuses (a recursive client whose least model does not converge, a
chained interface, ...) gets a `SMALL-REFUSED` line with the reason and no file.
`--small-of MANIFEST INSTANCE.smt2 ...` builds the small forms of instances already generated (the tracked cache),
reading each one's source, label and evidence from its row in MANIFEST instead of running RCaml again; the small
form's own PCSat check is still run.

Usage:
  gen_rcaml_dq_corpus.py [--bin MAIN_EXE] [--out DIR] [--manifest FILE] [--run-secs S] [--solve-secs S]
                         [--check-budget-secs S] [--spec-secs S] [--encoding ui|fu|ghost|flowdeps|oppoly|oppolyrv]
                         [--no-label] [--small]
                         FILE.ml ...
  gen_rcaml_dq_corpus.py [--bin MAIN_EXE] [--out DIR] [--manifest FILE] [--solve-secs S] --small-of MANIFEST
                         INSTANCE.smt2 ...
--spec-secs S sets the time limit of the SPEC labelling run (rcaml_dq_small.py --sigma spec, 600 s by default); the
rule's answer is re-verified whatever the limit, so S changes how long the rule may search, never what a label rests on.
With DQSMALL_SPEC_CLI set in the environment, that run poses SPEC to the named z3 executable (rcaml_dq_small.py).
--check-budget-secs S sets the PCSat labelling run's `budget_s_check_solution` (the solution checker's wall clock for
all constraints of one solution, 240 s by default) to S; --solve-secs must leave room for it.
--encoding ghost dumps with config/solver/rcaml_ghost_printer.json: P13's ghost parameters (an integer parameter before
every function-typed parameter, instantiated at each call site by an FN unknown `ghost_inst<N>` over the integers in
scope), a pfwCSP rather than a DQ instance; it puts `_ghost` after the instance name and writes to OUT/<class>/rcaml_ghost/.  The rules above apply with one
exception: there is no program-verdict `sat` (the ghost encoding's relative completeness is argued, not proved), so a
ghost instance is `sat` only from PCSat's re-verified solution, and `unsat` from a natively replayed run (the
encoding is sound: a solution with total instantiations types the program with ghosts, whose erasure is the program).
The dump goes through printer_smt2_wopp.json (as the other encodings') and sets `ghost_effects`, so that an effectful
program's operations carry ghost arguments too (POPL 2024's hand-written ghosts, made by the translation).
--encoding fu dumps with config/solver/rcaml_ppfu_printer.json instead of rcaml_ppuniv_printer.json and puts `_fu`
after the instance name (before the label), so that the two encodings of one program do not share a name.
A program listed in script/fetch/rcaml-dq.sortpoly is dumped (all three printer runs) with the encoding's printer
configuration plus `sort_polymorphic_check_once`, so that its sort-polymorphic definition is checked once; one listed
in script/fetch/rcaml-dq.scopedcons, plus `function_field_refinement = Per_definition`; one listed in
script/fetch/rcaml-dq.fieldparams, plus `function_field_refinement = Field_parameters`; one listed in script/fetch/rcaml-dq.polyrec,
plus `polymorphic_recursion_check_once`; one listed in script/fetch/rcaml-dq.opscope, plus `op_poly_instances_in_scope`;
one listed in script/fetch/rcaml-dq.scope, plus `dependency_by_scope`; one listed in script/fetch/rcaml-dq.opbound, plus
`op_poly_bound_by_entry`.
--encoding flowdeps dumps with config/solver/rcaml_ppuniv_flowdeps_printer.json: the universal-interface encoding
with a functor body's unknowns given the flow scheme's dependency sets (`functor_dependency_sets = Flow`, the
members each unknown can need) instead of the whole signature, and puts `_flowdeps` after the instance name; it
changes nothing for a program without a functor.
--encoding oppoly dumps with config/solver/rcaml_ppuniv_oppoly_printer.json: the universal-interface encoding with
predicate-polymorphic operation signatures (`per_operation_polymorphism`: each operation's continuation answer is a
universal that every `perform` instantiates at its own continuation, and each handler clause is checked once over it),
and puts `_oppoly` after the instance name.  As for ghost there is no program-verdict `sat` (the encoding is sound, its
relative completeness is open), so an oppoly instance is `sat` only from PCSat's re-verified solution or, when
PCSat gives none, from a model of SPEC re-verified clause by clause (rcaml_dq_small.py --sigma spec: `spec=sat`,
`spec-model=verified:N`, `he=ok`, `spec-free=0`; Proposition S (c) of the small forms).  The SPEC rule is a theorem
about the instance, not about an encoding, so it is tried on every instance with universals that no other rule
labels sat (the universal-interface, full-universal and flowdeps ones too; a ghost instance has no universal and the
transformation refuses it).
--encoding oppolyrv dumps with config/solver/rcaml_ppuniv_oppoly_resumed_printer.json: oppoly with the resumed value's
type made in the operation universal's scope (`op_poly_resumed_value_in_scope`), so that a handler resuming with a
value refined by the instance is checked once per instance; puts `_oppolyrv` after the instance name; labelled as
oppoly.
Environment: COAR_RUNNER, a command prefix put before every main.exe call, with {secs} replaced by the call's
time limit (for example a wrapper that caps the call's memory and claims cores, `<wrapper> -t {secs}0 ...`);
without it each call runs under `timeout`.  COAR_RUNNER_SOLVE, the same for the PCSat call (its claim
weight differs).  Run from the repository root.  The last line is a count line; exit 0 unless a conflict was found
(1) or the usage is wrong (2).  A run that would use script/rcaml_dq_small.py (labelling under any encoding but ghost,
--small, --small-of) refuses to start, exit 2 with a DEPENDENCY-MISSING line naming the module, when this Python cannot
import z3 (pip package z3-solver); a SPEC run that crashes prints SPEC-FAILED and writes "SPEC rule failed: ..." into
the unlabelled row's evidence, which `rcaml_dq_cache.py merge` refuses to put in place of a labelled row.
"""

import json
import os
import re
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rcaml_replay  # noqa: E402
from smt_sexpr import symbol_key  # noqa: E402

PRINTERS = {"ui": "config/solver/rcaml_ppuniv_printer.json", "fu": "config/solver/rcaml_ppfu_printer.json",
            "ghost": "config/solver/rcaml_ghost_printer.json",
            "flowdeps": "config/solver/rcaml_ppuniv_flowdeps_printer.json",
            "oppoly": "config/solver/rcaml_ppuniv_oppoly_printer.json",
            "oppolyrv": "config/solver/rcaml_ppuniv_oppoly_resumed_printer.json"}
SUFFIX = {"ui": "", "fu": "_fu", "ghost": "_ghost", "flowdeps": "_flowdeps", "oppoly": "_oppoly",
          "oppolyrv": "_oppolyrv"}


def generated(text, encoding, ghosts=0):
    """Whether a dumped problem is generator output: under ui/fu, it declares a universal (a definition was checked
    once); under ghost, ghost parameters were inserted into the program (`ghosts`, read by ghost_count), whether or
    not a site's instantiation unknown (`ghost_inst<N>`, an FN predicate) survives RCaml's elimination into the dump
    (a site with one candidate is resolved there, and the problem is then Horn, the instantiation made)."""
    if encoding == "ghost":
        return ghosts > 0
    return "(declare-forall-fun " in text


def ghost_count(bin_path, src, secs):
    """The number of ghost parameters RCaml inserts into src under the printer configuration (its `[rcaml:ghost] N
    ghost parameter(s) inserted` line with `verbose`), 0 when none or the line is missing."""
    with tempfile.TemporaryDirectory() as d:
        cfg = os.path.join(d, "printer_verbose.json")
        with open(PRINTER) as f:
            c = json.load(f)
        c[1]["verbose"] = True
        with open(cfg, "w") as f:
            json.dump(c, f)
        _, out, err = call([bin_path, "-c", cfg, "-p", "ml", src], secs)
    m = re.search(r"\[rcaml:ghost\] (\d+) ghost parameter\(s\) inserted, (\d+) operation", out + err)
    return int(m.group(1)) + int(m.group(2)) if m else 0
PRINTER = PRINTERS["ui"]
# Programs dumped with `sort_polymorphic_check_once` set (in a copy of the encoding's printer configuration), one path
# per line: their checked-once definition is sort-polymorphic (a handler generic in its answer types), which every
# printer configuration copies per use by default, so without the field they yield no instance.  The field is off by
# default because checking such definitions once costs RCaml answers when the program is solved, not because the
# instance would be wrong: it is the same universal-interface (or full-universal) translation, applied at each
# ground sort instance of the definition.
SORT_POLY_LIST = "script/fetch/rcaml-dq.sortpoly"
# Programs dumped with `function_field_refinement = Per_definition`, one path per line: a datatype with a function-typed field
# local to the checked-once definition (a thunk stored in a constructor and taken out again in the same handler) keeps
# the stored closure's refinement; the field is Like_other_fields by default because Per_definition was built for
# these programs only.
SCOPED_CONS_LIST = "script/fetch/rcaml-dq.scopedcons"
# Programs dumped with `function_field_refinement = Field_parameters`, one path per line: a datatype with a
# function-typed field and no type parameter carries a refined type of each field in the value's type, so a stored
# closure keeps its refinement wherever the value goes (a continuation stored in a constructor and returned to the
# client); off by default because it changes the problems of every program it reaches.  A program is in at most one
# of this list and SCOPED_CONS_LIST (they set the same field).
FIELD_PARAMS_LIST = "script/fetch/rcaml-dq.fieldparams"
# Programs dumped with `polymorphic_recursion_check_once` set, one path per line: a recursive handler that re-installs
# itself around a new body is refused under monomorphic recursion and checked once with polymorphic recursion; the
# field is off by default because the other recursive definitions it reaches had instances PCSat solved before.
POLY_REC_LIST = "script/fetch/rcaml-dq.polyrec"
# Programs dumped with `op_poly_instances_in_scope` set, one path per line: a handler clause checked once over an
# operation's universal calls a predicate-polymorphic helper on a value refined in that universal's scope (a queue
# appended to), and the helper's copies must depend on the universal too; the field acts only under per-operation
# polymorphism (oppoly, oppolyrv) and is off by default because it was built for these programs.
OP_SCOPE_LIST = "script/fetch/rcaml-dq.opscope"
# Programs dumped with `dependency_by_scope` set, one path per line: a refinement template may depend on everything
# bound where it is made (a use's copies take the use's variables; a definition checked once gives its predicates every
# universal of the definition); off by default because it was built for these programs.
SCOPE_LIST = "script/fetch/rcaml-dq.scope"
# Programs dumped with `op_poly_bound_by_entry` set, one path per line: an operation's entry is bounded by a template
# made where the handled computation's signature is formed, so that a continuation stored in a cell made outside the
# handler clause can be described by it; acts only under per-operation polymorphism (oppoly, oppolyrv), off by default.
OP_BOUND_LIST = "script/fetch/rcaml-dq.opbound"
SOLVER = "config/solver/pcsat.json"
SUBDIR = "rcaml_generated"
# the small forms and the ghost instances live beside the cache, not in it: script/rcaml_dq_cache.py and
# script/check_rcaml_dq_cache.sh read <class>/rcaml_generated as the whole-instance cache of the ui/fu encodings
SMALL_SUBDIR = "rcaml_small"
SMALL_SIGMA = "auto"  # --small-sigma: the instantiation of the small forms (rcaml_dq_small.py --sigma)
GHOST_SUBDIR = "rcaml_ghost"


def listed_programs(path):
    if not os.path.exists(path):
        return set()
    return {os.path.normpath(p) for p in (l.split("#")[0].strip() for l in open(path)) if p}


def sort_poly_programs():
    return listed_programs(SORT_POLY_LIST)


def printer_for(src, encoding, tmpdir):
    """The printer configuration for src: the encoding's, or a copy with sort_polymorphic_check_once set when src is
    listed in SORT_POLY_LIST, function_field_refinement = Per_definition when it is listed in SCOPED_CONS_LIST,
    Field_parameters when it is listed in FIELD_PARAMS_LIST,
    polymorphic_recursion_check_once set when it is listed in POLY_REC_LIST, op_poly_instances_in_scope set when it
    is listed in OP_SCOPE_LIST, dependency_by_scope when it is listed in SCOPE_LIST and op_poly_bound_by_entry when it
    is listed in OP_BOUND_LIST (matched by its path from the repository root)."""
    base = PRINTERS[encoding]
    if encoding == "ghost":
        # The instance is dumped as the other encodings dump theirs, without PCSat's preprocessing, which answers
        # `invalid` on an unsafe pin before anything is printed.  rcaml_ghost_printer.json names printer_smt2.json,
        # which has not preprocessed since the printer's default became no preprocessing; the solver is still named
        # here, so that the dump does not rest on that default.  An effectful program gets its operations' ghost arguments too (`ghost_effects`): without them the
        # translation leaves every handler as it is and no site is made.
        with open(base) as f:
            c = json.load(f)
        c[1]["solver"] = ["Filename", "./config/solver/printer_smt2_wopp.json"]
        c[1]["ghost_effects"] = True
        path = os.path.join(tmpdir, "ghost_printer.json")
        with open(path, "w") as f:
            json.dump(c, f)
        return path
    fields = [(f, v) for f, v, lst in (("sort_polymorphic_check_once", True, SORT_POLY_LIST),
                                       ("function_field_refinement", ["Per_definition"], SCOPED_CONS_LIST),
                                       ("function_field_refinement", ["Field_parameters"], FIELD_PARAMS_LIST),
                                       ("polymorphic_recursion_check_once", True, POLY_REC_LIST),
                                       ("op_poly_instances_in_scope", True, OP_SCOPE_LIST),
                                       ("dependency_by_scope", True, SCOPE_LIST),
                                       ("op_poly_bound_by_entry", True, OP_BOUND_LIST))
              if os.path.normpath(src) in listed_programs(lst)]
    if not fields:
        return base
    with open(base) as f:
        c = json.load(f)
    for field, value in fields:
        c[1].setdefault("cgen_config", {})[field] = value
    path = os.path.join(tmpdir, "%s_%s.json" % (encoding, "_".join(f for f, _ in fields)))
    with open(path, "w") as f:
        json.dump(c, f)
    return path


def call(argv, secs, runner_env="COAR_RUNNER"):
    """(rc, stdout, stderr) of main.exe argv under the runner prefix or `timeout`."""
    runner = os.environ.get(runner_env) or os.environ.get("COAR_RUNNER")
    if runner:
        prefix = shlex.split(runner.replace("{secs}", str(secs)))
    else:
        prefix = ["timeout", "-s", "TERM", str(secs)]
    p = subprocess.run(prefix + argv, capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr


def split_instances(dump):
    """The problems of a printer dump: each from a `(set-logic` line to its `(exit)` line, continuation lines of a
    command printed over several lines included (the printer does so for a long formula); a line outside a problem
    (the verdict line, a message) is dropped."""
    insts, cur = [], None
    for line in dump.split("\n"):
        if line.startswith("(set-logic"):
            cur = [line]
            insts.append(cur)
        elif cur is not None:
            cur.append(line)
            if line.startswith("(exit)"):
                cur = None
    if cur is not None:
        # a problem printed without `(exit)`: keep only what can belong to a command
        cur[:] = [l for l in cur if l.startswith("(") or l.startswith(" ")]
    return ["\n".join(i) + "\n" for i in insts]


# The instance names are the program paths of the benchmark layout before 2026-11-09 (below benchmarks/OCaml/), so
# that a regenerated instance keeps the name of the tracked one; the directories that moved then are mapped back.
RENAMED = [("OCaml/safety/effects/", "effects/"), ("OCaml/safety/functors/", "functors/"),
           ("OCaml/safety/pred_poly/", "pred_poly/"), ("OCaml/safety/popl24/", "popl24/"),
           ("OCaml/temporal/oopsla24/", "oopsla24/"), ("OCaml/temporal/oopsla25/", "oopsla25/"),
           ("OCaml/relational/recheck/", "recheck/"), ("HFL/ocaml/", "hfl/"), ("QHFL/", "quantitative/")]


def instance_name(src):
    rel = src.split("benchmarks/", 1)[-1]
    for new, old in RENAMED:
        if rel.startswith(new):
            rel = old + rel[len(new):]
            break
    else:
        rel = rel[len("OCaml/"):] if rel.startswith("OCaml/") else rel
    rel = re.sub(r"\.ml$", "", rel)
    # The in-house OCaml programs' verdict suffixes `_sat`/`_unsat` became `_valid`/`_invalid` on 2026-11-19 (the
    # program-level answer RCaml prints); every OCaml program so suffixed is one of them, and its instance keeps the
    # earlier suffix, as the moved directories above keep their earlier names.
    if src.split("benchmarks/", 1)[-1].startswith("OCaml/"):
        rel = re.sub(r"_valid$", "_sat", rel)
        rel = re.sub(r"_invalid$", "_unsat", rel)
    return re.sub(r"[^A-Za-z0-9_]", "_", rel)


def classify(path):
    p = subprocess.run([sys.executable, "script/witness_obligations.py", "--class", path],
                       capture_output=True, text=True)
    fields = p.stdout.split()
    cls = fields[0] if fields else "?"
    feats = " ".join(fields[1:5]) if len(fields) >= 5 else "?"
    h = subprocess.run([sys.executable, "script/dqpcsp_horn_class.py", path], capture_output=True, text=True)
    m = re.search(r"asserts=\s*(\d+) horn=\s*(\d+) ext-only=\s*(\d+) non-ext=\s*(\d+)", h.stdout)
    horn = ("asserts=%s horn=%s ext-only=%s non-ext=%s" % m.groups()) if m else "?"
    return cls, feats, horn


def copy_reasons(bin_path, src, secs):
    with tempfile.TemporaryDirectory() as d:
        cfg = os.path.join(d, "printer_verbose.json")
        with open(PRINTER) as f:
            c = json.load(f)
        c[1]["verbose"] = True
        with open(cfg, "w") as f:
            json.dump(c, f)
        _, out, err = call([bin_path, "-c", cfg, "-p", "ml", src], secs)
    rs = sorted(set(re.findall(r"\[pred_poly\] (\S+) is copied per use: ([^\n]*)", out + err)))
    return "; ".join("%s: %s" % r for r in rs) or "no predicate-polymorphic definition"


CHECK_RE = r"\(sat-check \(passed (\d+)\) \(unchecked (\d+)\) \(failed (\d+)\)"


def program_run(bin_path, src, secs):
    """RCaml on the program with the default (copying) encoding, its solver's solutions re-verified.

    Returns (unsat evidence or None, note, verdict, clean): a natively replayed violating run, as before; the
    first word of the verdict line; and whether the run printed at least one solution check and every one it
    printed reports passed >= 1, unchecked 0, failed 0."""
    with tempfile.TemporaryDirectory() as d:
        pc = os.path.join(d, "pcsat_check.json")
        with open(SOLVER) as f:
            c = json.load(f)
        c[1]["check_solution"] = True
        with open(pc, "w") as f:
            json.dump(c, f)
        cfg = os.path.join(d, "rcaml_report.json")
        with open(cfg, "w") as f:
            json.dump(["RCaml", {"report_counterexample": True, "solver": ["Filename", pc]}], f)
        _, out, err = call([bin_path, "-c", cfg, "-p", "ml", src], secs)
    first = next((l for l in out.split("\n") if l and not l.startswith(" ")), "")
    # one verdict line per assertion; the program is safe only if every one says valid (a program with several
    # assertions yields one instance per assertion, and an invalid one makes its own instance unsat)
    verdicts = re.findall(r"^(\w+),[^\n]*@assert", out, re.M)
    if verdicts:
        bad = [v for v in verdicts if v != "valid"]
        verdict = "valid" if not bad else "%s (%d of %d assertions not valid)" % (bad[0], len(bad), len(verdicts))
    else:
        verdict = first.split(",")[0].strip() if first else "nothing"
    checks = re.findall(CHECK_RE, out + err)
    clean = bool(checks) and all(int(p) >= 1 and u == "0" and fl == "0" for p, u, fl in checks)
    runs = rcaml_replay.runs_of_output(out)
    if not runs:
        return None, "RCaml (copying) answered %s, no run" % verdict, verdict, clean
    status = "none"
    for run in runs:
        status, detail = rcaml_replay.replay(src, run, False)
        if status == "AGREES":
            return ("run `%s` (%s) replayed natively: %s" % (run["call"], run["outcome"], detail), "",
                    verdict, clean)
    return None, "run printed but not replayed: %s" % status, verdict, clean


def record_dump(bin_path, src, secs):
    """The dump of the printer run again with `verbose` on and the shared-instance attempt off (it runs in a forked
    copy whose output is discarded, so the dump is the same; off, its records are not printed twice), with the
    `[pred_poly] record` lines (one per checked-once definition) and the last `[pred_poly] copies` line."""
    with tempfile.TemporaryDirectory() as d:
        cfg = os.path.join(d, "printer_verbose.json")
        with open(PRINTER) as f:
            c = json.load(f)
        c[1]["verbose"] = True
        c[1]["merge_instantiation_copies"] = False
        with open(cfg, "w") as f:
            json.dump(c, f)
        rc, out, err = call([bin_path, "-c", cfg, "-p", "ml", src], secs)
    records = []
    for m in re.finditer(r"\[pred_poly\] record (\S+); recursive=(\w+); heads=(\S+); universals=([^;]*); "
                         r"primed=([^;]*); shared=([^\n]*)", err):
        primed = [tuple(item.split("=", 2)) for item in m.group(5).split()]
        # recursive=poly: checked once with polymorphic recursion (each recursive call instantiates the definition's
        # scheme afresh), which the program-verdict rule never rests on
        r = {"name": m.group(1), "recursive": m.group(2) in ("true", "poly"), "polyrec": m.group(2) == "poly",
             "heads": m.group(3),
             "universals": m.group(4).split(), "primed": primed, "shared": m.group(6).split()}
        if r not in records:
            records.append(r)
    copies = {}
    for m in re.finditer(r"\[pred_poly\] copies([^\n]*)", err):
        copies = {}
        for item in m.group(1).split():
            k, n = item.rsplit("=", 1)
            leaves, present = n.split("/")
            # the copies the uses left, and those in the problem: a use inside a definition whose
            # constraints are emitted as well as copied would show in the second
            copies[k] = max(int(leaves), int(present))
    return rc, split_instances(out), records, copies


def program_label_check(text, records, copies, encoding="ui"):
    """('pass: ...' or 'fail: <condition> ...') for the program-verdict sat label of the instance `text`.

    Conditions, per checked-once definition whose universals the instance declares, read from the generator's
    record: rec (not `let rec`; not checked under fu); heads (every clause the definition emits once has exactly one positive predicate
    atom, one of its renamed predicates P': H and E); use (each of its predicates was copied by instantiations at
    most once, and some was copied: one use, a copy inside a definition copied per use counting again)."""
    # a sort-polymorphic definition is checked once per ground sort instance, its universals named
    # `<universal>[<sorts>]`; the record names the generic universal, and its conditions are the same
    # at every instance (a sort substitution moves no atom between head and body)
    uni = {re.sub(r"\[[^:\]][^\]]*\]$", "", symbol_key(x))
           for x in re.findall(r"^\(declare-forall-fun (\S+|\|[^|]*\|) ", text, re.M)}
    defs = [r for r in records if set(r["universals"]) & uni]
    if not defs:
        return "fail: no checked-once definition recorded for the universals %s" % " ".join(sorted(uni))
    covered = set().union(*(set(r["universals"]) for r in defs))
    if uni - covered:
        return "fail: universals with no record: %s" % " ".join(sorted(uni - covered))
    notes = []
    for r in defs:
        name = r["name"]
        if r.get("polyrec"):
            # polymorphic recursion: exactness is not claimed (a call's canonical instance can need a quantifier),
            # so copying's verdict says nothing of this instance under any encoding
            return "fail: rec (%s is checked once with polymorphic recursion)" % name
        if r["recursive"] and encoding != "fu":
            # under fu a recursive definition checked once without polymorphic recursion is typed at its own
            # universals in its body (monomorphic recursion), and checking once against copying
            # does not depend on recursion when its emitted clauses meet `heads`
            return "fail: rec (%s is let rec)" % name
        if r["heads"] != "ok":
            return "fail: H/E (%s: emitted clauses whose only positive atom is not a P': %s)" % (name, r["heads"])
        if encoding == "fu" and not r["shared"]:
            # every first-order refinement is a universal renamed per use: any number of uses
            notes.append("%s (universals %d, P' %d, no shared refinement)" % (
                name, len(r["universals"]), len(r["primed"])))
            continue
        keys = [u.split(".", 1)[1] if u.startswith("!" + name + ".") else u for u in r["universals"]]
        keys += [p for _, p, _ in r["primed"]]
        counts = {k: copies.get(k, 0) for k in keys}
        many = sorted(k for k, n in counts.items() if n > 1)
        if many:
            return "fail: use (%s: copied more than once: %s)" % (
                name, " ".join("%s=%d" % (k, counts[k]) for k in many))
        if not any(counts.values()):
            return "fail: use (%s: no use)" % name
        notes.append("%s (universals %d, P' %d, one use)" % (name, len(r["universals"]), len(r["primed"])))
    return "pass: " + "; ".join(notes)


WITNESS_DIR = "script/functor_witnesses"


def witness_evidence(src):
    """The witness-bundle evidence for program src, or None (no bundle, or not confirmed)."""
    stem = os.path.join(WITNESS_DIR, os.path.basename(src)[:-len(".ml")])
    if not (os.path.exists(stem + ".ml") and os.path.exists(stem + ".smt2")):
        return None
    r = subprocess.run([sys.executable, "-I", "script/functor_witness_replay.py", src, stem + ".ml", stem + ".smt2"],
                       capture_output=True, text=True)
    line = (r.stdout.strip().split("\n") or [""])[-1]
    if r.returncode == 0 and line.startswith("CONFIRMED"):
        return "witness bundle %s.{ml,smt2} confirmed by script/functor_witness_replay.py (%s)" % (
            stem, line.split(": ", 1)[-1])
    return None


def sat_evidence(bin_path, inst, secs):
    """(evidence or None, solver answer)."""
    with tempfile.TemporaryDirectory() as d:
        cfg = os.path.join(d, "pcsat_check.json")
        with open(SOLVER) as f:
            c = json.load(f)
        c[1]["check_solution"] = True
        # an FN predicate into a one-value sort (unit) has one interpretation, which the checker supplies when the
        # solution lacks it (it is simplified away before solving)
        c[1]["singleton_fn_check_solution"] = True
        if CHECK_BUDGET_SECS is not None:
            # the checker's wall clock for the whole solution (240 s by default): a solution of a few hundred
            # constraints, each slow to decide, can leave many unasked when it is spent
            c[1]["budget_s_check_solution"] = float(CHECK_BUDGET_SECS)
        with open(cfg, "w") as f:
            json.dump(c, f)
        rc, out, err = call([bin_path, "-c", cfg, "-p", "pcsp", inst], secs, "COAR_RUNNER_SOLVE")
    first = next((l for l in out.split("\n") if l.strip()), "")
    answer = first.split(",")[0].strip() if first else ("rc=%d" % rc)
    m = re.search(r"\(sat-check \(passed (\d+)\) \(unchecked (\d+)\) \(failed (\d+)\)", out + err)
    if answer == "sat" and m and int(m.group(1)) >= 1 and m.group(2) == "0" and m.group(3) == "0":
        return "PCSat sat, solution re-verified (passed %s, unchecked 0, failed 0)" % m.group(1), answer
    if answer == "sat":
        return None, "sat (check: %s)" % (m.group(0) + ")" if m else "no report")
    return None, answer


SPEC_SECS = 600  # the time limit of the SPEC labelling run (spec_sat_evidence)
CHECK_BUDGET_SECS = None  # --check-budget-secs: the solution checker's budget_s_check_solution, None = its default


def z3_module_missing():
    """None when this Python imports the z3 module (pip package z3-solver), which script/rcaml_dq_small.py needs, else
    the import error's last line.  Asked in a process of its own, as the transformation runs."""
    r = subprocess.run([sys.executable, "-c", "import z3"], capture_output=True, text=True)
    if r.returncode == 0:
        return None
    return (r.stderr.strip().split("\n") or [""])[-1] or "rc=%d" % r.returncode


SPEC_FAILED = "SPEC rule failed"  # in an unlabelled row's evidence: the rule did not run to an answer


def spec_sat_evidence(src, text):
    """(evidence, note): evidence that the whole instance `text` is satisfiable from a model of SPEC
    (rcaml_dq_small.py --sigma spec: every dependent unknown copied at each instance assignment it is used with),
    found by Z3's Horn engine and re-verified clause by clause (`spec-model=verified:N`), with H/E holding (`he=ok`)
    and no clause keeping a universal free outside a definition (`spec-free=0`), or None (no model, a refusal, a
    timeout).  note is "" unless the rule could not run at all (the transformation crashed, or it refused because
    the Python z3 module is missing): then it starts with SPEC_FAILED, a SPEC-FAILED line is printed, and
    rcaml_dq_cache.py merge refuses to let the row replace a labelled one, since the missing answer says nothing
    about the instance."""
    with tempfile.TemporaryDirectory() as d:
        src_f, dst_f = os.path.join(d, "in.smt2"), os.path.join(d, "out.smt2")
        with open(src_f, "w") as f:
            f.write(text)
        try:
            r = subprocess.run([sys.executable,
                                os.path.join(os.path.dirname(os.path.abspath(__file__)), "rcaml_dq_small.py"),
                                "--sigma", "spec", src_f, dst_f], capture_output=True, text=True, timeout=SPEC_SECS,
                               env=dict(os.environ, DQSMALL_INFO_JSON=os.path.join(d, "info.json")))
        except subprocess.TimeoutExpired:
            return None, ""
        last = (r.stdout.strip().split("\n") or [""])[-1]
        if (r.returncode == 3 and "module is missing" in last) or r.returncode not in (0, 3):
            why = last.split("\t")[-1] if r.returncode == 3 else "rc=%d %s" % (
                r.returncode, (r.stderr.strip().split("\n") or [""])[-1][:160])
            note = "%s: %s" % (SPEC_FAILED, why)
            print("SPEC-FAILED\t%s\t%s" % (src, why))
            return None, note
        if r.returncode != 0 or not last.startswith("SMALL\t"):
            return None, ""
        with open(os.path.join(d, "info.json")) as f:
            info = json.load(f)
    if info.get("he") == "ok" and info.get("sigma") == "spec" and info.get("spec") == "sat" \
            and info.get("spec-model", "").startswith("verified:") and info.get("spec-free") == 0:
        return "SPEC model re-verified (passed %s, failed 0), he=ok, spec-free=0" % info["spec-model"].split(":")[1], ""
    return None, ""


SPEC_REFUTE_SECS = 1800  # rcaml_dq_small.py --refute-spec: two Horn-engine runs of up to 120 s and the step checks


def spec_refutation_evidence(inst):
    """(evidence or None, note): the unsat rule from SPEC, rcaml_dq_small.py --refute-spec on the instance FILE."""
    try:
        r = subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                         "rcaml_dq_small.py"), "--refute-spec", inst],
                           capture_output=True, text=True, timeout=SPEC_REFUTE_SECS)
    except subprocess.TimeoutExpired:
        return None, "SPEC refutation: no answer in %d s" % SPEC_REFUTE_SECS
    last = (r.stdout.strip().split("\n") or [""])[-1]
    f = last.split("\t")
    if r.returncode == 0 and f[0] == "SPEC" and len(f) >= 3:
        m = re.match(r"unsat verified:(\d+)$", f[2])
        if m:
            return ("SPEC(PHI) unsat, Z3's refutation re-verified step by step (%s ground steps, each a valid instance "
                    "of a SPEC clause)" % m.group(1)), "SPEC: " + f[2]
        return None, "SPEC: " + f[2]
    return None, "SPEC: " + (f[-1] if last.startswith("REFUSED") else "rc=%d" % r.returncode)


def emit_small(bin_path, text, stem, src, full_label, full_ev, out_dir, mf, counts, solve_secs, label):
    """Write the small form of the whole instance `text` (labelled full_label by full_ev) and its manifest row."""
    # the transformation runs in a process of its own, as script/check_rcaml_dq_derived.sh runs it: Z3's simplifier
    # orders a result's disjuncts by what its context saw before, so one process transforming several instances
    # prints each differently from a fresh one, and the staleness check could not compare the files
    with tempfile.TemporaryDirectory() as d:
        src_f, dst_f = os.path.join(d, "in.smt2"), os.path.join(d, "out.smt2")
        with open(src_f, "w") as f:
            f.write(text)
        r = subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), "rcaml_dq_small.py"),
                            "--sigma", SMALL_SIGMA, src_f, dst_f], capture_output=True, text=True,
                           env=dict(os.environ, DQSMALL_INFO_JSON=os.path.join(d, "info.json")))
        last = (r.stdout.strip().split("\n") or [""])[-1]
        if r.returncode != 0 or not last.startswith("SMALL\t"):
            counts["small-refused"] += 1
            why = last.split("\t")[-1] if last.startswith("REFUSED") else "rc=%d %s" % (
                r.returncode, (r.stderr.strip().split("\n") or [""])[-1][:160])
            print("SMALL-REFUSED\t%s\t%s" % (src, why))
            return
        small_text = open(dst_f).read()
        with open(os.path.join(d, "info.json")) as f:
            info = json.load(f)
    counts["small"] += 1
    tmp = os.path.join(out_dir, stem + "_small.tmp.smt2")
    with open(tmp, "w") as f:
        f.write(small_text)
    cls, feats, horn = classify(tmp)
    shape = " ".join("%s=%s" % kv for kv in info.items())
    ev_sat, answer, ev_unsat = None, "-", None
    if label:
        ev_sat, answer = sat_evidence(bin_path, tmp, solve_secs)
        spec_ok = info.get("spec-model", "").startswith("verified:")
        if info["he"] == "ok" and info.get("sigma") == "spec" and info.get("spec") == "sat" and spec_ok \
                and info.get("spec-free") == 0:
            proved = ("SPEC model re-verified (passed %s, failed 0), so the whole instance and this form are sat"
                      % info["spec-model"].split(":")[1])
            ev_sat = proved if not ev_sat else "%s; and %s" % (ev_sat, proved)
        if info["he"] == "ok" and full_label == "sat" and info.get("sigma") == "lfp":
            carried = "whole instance labelled sat (%s), so its least model's dependent part solves this form" % full_ev
            ev_sat = carried if not ev_sat else "%s; and %s" % (ev_sat, carried)
        if info["he"] == "ok" and full_label == "unsat":
            ev_unsat = ("whole instance labelled unsat (%s); closed clauses valid and H/E hold, so a solution of this "
                        "form would give one of the whole instance" % full_ev)
    if ev_sat and ev_unsat:
        lab, ev = "conflict", "SAT: %s | UNSAT: %s" % (ev_sat, ev_unsat)
        print("CONFLICT\t%s\t%s" % (src, ev))
    elif ev_sat:
        lab, ev = "sat", ev_sat
    elif ev_unsat:
        lab, ev = "unsat", ev_unsat
    else:
        lab, ev = "unlabelled", "no checked solution (solver: %s); whole instance %s; he=%s" % (
            answer, full_label, info["he"])
    counts["small-" + lab] += 1
    sub = os.path.join(out_dir, cls if re.match(r"^[A-Za-z]+$", cls) else "unclassified", SMALL_SUBDIR)
    os.makedirs(sub, exist_ok=True)
    path = os.path.join(sub, "%s_small_%s.smt2" % (stem, lab))
    os.replace(tmp, path)
    mf.write("\t".join([path, src, cls, feats, horn, lab, ev, answer, "small: " + shape]) + "\n")
    mf.flush()
    print("SMALL-%s\t%s\t%s\t%s" % (lab.upper(), path, cls, ev))


def small_of(bin_path, out_dir, manifest, cache_manifest, files, solve_secs):
    """--small-of: the small forms of instances already generated, their rows read from cache_manifest."""
    rows = {}
    for line in open(cache_manifest).read().split("\n")[1:]:
        f = line.split("\t")
        if len(f) >= 7:
            rows[os.path.normpath(f[0])] = f
    os.makedirs(out_dir, exist_ok=True)
    new = not os.path.exists(manifest)
    mf = open(manifest, "a")
    if new:
        mf.write("instance\tsource\tclass\tfeatures\thorn\tlabel\tevidence\tsolver\tprog\n")
    counts = {"instances": 0, "small": 0, "small-refused": 0, "small-sat": 0, "small-unsat": 0,
              "small-unlabelled": 0, "small-conflict": 0}
    for inst in files:
        row = rows.get(os.path.normpath(inst))
        if row is None:
            print("NO-ROW\t%s" % inst)
            continue
        counts["instances"] += 1
        stem = re.sub(r"_(sat|unsat|unlabelled|conflict)$", "", os.path.basename(inst)[:-len(".smt2")])
        emit_small(bin_path, open(inst).read(), stem, row[1], row[5], row[6], out_dir, mf, counts, solve_secs, True)
    mf.close()
    print(" ".join("%s=%d" % kv for kv in counts.items()))
    return 1 if counts["small-conflict"] else 0


def main(argv):
    bin_path, out_dir, manifest = "./_build/default/main.exe", "rcaml_dq_out", None
    run_secs, solve_secs, label, encoding = 60, 120, True, "ui"
    small, cache_manifest = False, None
    files = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in ("--bin", "--out", "--manifest", "--run-secs", "--solve-secs", "--encoding",
                 "--small-of", "--small-sigma", "--check-budget-secs", "--spec-secs") and i + 1 < len(argv):
            v = argv[i + 1]
            if a == "--spec-secs":
                global SPEC_SECS
                SPEC_SECS = int(v)
            elif a == "--check-budget-secs":
                global CHECK_BUDGET_SECS
                CHECK_BUDGET_SECS = int(v)
            elif a == "--small-sigma":
                if v not in ("lfp", "spec", "auto"):
                    print(__doc__)
                    return 2
                global SMALL_SIGMA
                SMALL_SIGMA = v
            elif a == "--bin":
                bin_path = v
            elif a == "--out":
                out_dir = v
            elif a == "--manifest":
                manifest = v
            elif a == "--run-secs":
                run_secs = int(v)
            elif a == "--small-of":
                cache_manifest = v
            elif a == "--encoding":
                if v not in PRINTERS:
                    print(__doc__)
                    return 2
                encoding = v
            else:
                solve_secs = int(v)
            i += 2
        elif a == "--no-label":
            label = False
            i += 1
        elif a == "--small":
            small = True
            i += 1
        elif a.startswith("-"):
            print(__doc__)
            return 2
        else:
            files.append(a)
            i += 1
    if not files:
        print(__doc__)
        return 2
    # the SPEC rule and the small forms run script/rcaml_dq_small.py, which needs the Python z3 module; without it the
    # rule is skipped and an instance that only it labels comes out unlabelled, which a merge into the cache would
    # take as the instance losing its label (a host without the module dropped two SPEC labels that way).  So a
    # run that would use it refuses to start without it
    if (label and encoding != "ghost") or small or cache_manifest:
        missing = z3_module_missing()
        if missing:
            msg = ("gen_rcaml_dq_corpus: the SPEC labelling rule and the small forms (script/rcaml_dq_small.py) need "
                   "the Python module z3 (pip package z3-solver; under Python < 3.9 also importlib_resources), which "
                   "%s cannot import (%s); install it (python3 -m pip install --user z3-solver importlib_resources) "
                   "or run where it is installed" % (sys.executable, missing))
            print("DEPENDENCY-MISSING\t" + msg)
            print(msg, file=sys.stderr)
            return 2
    if cache_manifest:
        os.makedirs(out_dir, exist_ok=True)
        return small_of(bin_path, out_dir, manifest or os.path.join(out_dir, "manifest.tsv"), cache_manifest, files,
                        solve_secs)
    global PRINTER
    PRINTER = PRINTERS[encoding]
    cfg_tmp = tempfile.TemporaryDirectory()  # removed when main returns
    cfg_dir = cfg_tmp.name
    os.makedirs(out_dir, exist_ok=True)
    manifest = manifest or os.path.join(out_dir, "manifest.tsv")
    new = not os.path.exists(manifest)
    mf = open(manifest, "a")
    if new:
        mf.write("instance\tsource\tclass\tfeatures\thorn\tlabel\tevidence\tsolver\tprog\n")
    counts = {"programs": 0, "not-generated": 0, "dump-failed": 0, "instances": 0,
              "sat": 0, "unsat": 0, "unlabelled": 0, "conflict": 0}
    if small:
        counts.update({"small": 0, "small-refused": 0, "small-sat": 0, "small-unsat": 0, "small-unlabelled": 0,
                       "small-conflict": 0})
    for src in files:
        counts["programs"] += 1
        PRINTER = printer_for(src, encoding, cfg_dir)
        rc, out, err = call([bin_path, "-c", PRINTER, "-p", "ml", src], run_secs)
        insts = split_instances(out)
        if rc != 0 or not insts:
            counts["dump-failed"] += 1
            tail = (err.strip().split("\n") or [""])[-1][:160]
            print("DUMP-FAILED\t%s\trc=%d\t%s" % (src, rc, tail))
            continue
        ghosts = ghost_count(bin_path, src, run_secs) if encoding == "ghost" else 0
        gen = [t for t in insts if generated(t, encoding, ghosts)]
        if not gen:
            counts["not-generated"] += 1
            print("NOT-GENERATED\t%s\t%s" % (src, "no ghost parameter inserted"
                                               if encoding == "ghost" else copy_reasons(bin_path, src, run_secs)))
            continue
        ev_unsat, note_unsat = (None, "not labelled (--no-label)")
        verdict, clean, rdump, records, copies, rnote = "-", False, None, [], {}, ""
        if label:
            ev_unsat, note_unsat, verdict, clean = program_run(bin_path, src, run_secs)
            if not ev_unsat:
                ev_unsat = witness_evidence(src)
            if len(insts) != 1:
                ev_unsat = None
                note_unsat = "%d instances in one program: a run is not matched to an assertion" % len(insts)
            if encoding == "ghost":
                rnote = "fail: no program-verdict rule for ghost instances (relative completeness argued, not proved)"
            elif encoding in ("oppoly", "oppolyrv"):
                rnote = ("fail: no program-verdict rule for per-operation polymorphic instances (relative completeness "
                         "open)")
            elif verdict == "valid" and clean:
                wrc, rdump, records, copies = record_dump(bin_path, src, run_secs)
                if wrc != 0 or rdump != insts:
                    rnote = "fail: the dump with verbose on differs from the published one (rc=%d)" % wrc
                    rdump = None
            elif verdict == "valid":
                rnote = "fail: RCaml (copying) valid, but its solution checks were not all clean"
            else:
                rnote = "fail: RCaml (copying) answered %s" % verdict
        base = instance_name(src) + SUFFIX[encoding]
        for k, text in enumerate(insts):
            if not generated(text, encoding, ghosts):
                continue
            counts["instances"] += 1
            stem = base if len(insts) == 1 else "%s__%d" % (base, k + 1)
            tmp = os.path.join(out_dir, stem + ".tmp.smt2")
            with open(tmp, "w") as f:
                f.write(text)
            cls, feats, horn = classify(tmp)
            ev_sat, answer, prog = (None, "-", "-")
            if label:
                ev_sat, answer = sat_evidence(bin_path, tmp, solve_secs)
                prog = program_label_check(text, records, copies, encoding) if rdump else rnote
                if prog.startswith("pass"):
                    ev_prog = ("program safe: RCaml (copying) valid, solutions re-verified; checked once as "
                               "satisfiable as copied (generator record: %s, heads P' only, %s)"
                               % (("monomorphic recursion", "one use or no shared refinement") if encoding == "fu"
                                  else ("not rec", "one use")))
                    ev_sat = ev_prog if not ev_sat else "%s; and %s" % (ev_sat, ev_prog)
                    if answer == "unsat":
                        # not a label conflict (a solver's unsat is never a label), but either the solver or
                        # the argument behind the program-verdict label is wrong on this instance
                        print("DISAGREE\t%s\tPCSat unsat on an instance labelled sat from the program" % src)
            spec_note, spec_sat = "", False
            if label and not ev_sat and encoding != "ghost":
                # PCSat may run out on the whole instance, and the program-verdict rule may not apply (oppoly has
                # none): Proposition S (c)'s SPEC model, re-verified clause by clause, shows the whole instance
                # satisfiable, whatever the encoding that printed it
                ev_sat, spec_note = spec_sat_evidence(src, text)
                spec_sat = bool(ev_sat)
            ev_unsat_i, note_spec = ev_unsat, ""
            if label and not ev_unsat and not spec_sat and encoding != "ghost":
                # SPEC has a model when spec_sat holds, so it has no refutation; otherwise a re-verified refutation
                # of SPEC labels the instance unsat (and, with sat evidence from PCSat or the program, conflicts)
                ev_unsat_i, note_spec = spec_refutation_evidence(tmp)
            if ev_sat and ev_unsat_i:
                lab, ev = "conflict", "SAT: %s | UNSAT: %s" % (ev_sat, ev_unsat_i)
                print("CONFLICT\t%s\t%s" % (src, ev))
            elif ev_sat:
                lab, ev = "sat", ev_sat
            elif ev_unsat_i:
                lab, ev = "unsat", ev_unsat_i
            else:
                lab, ev = "unlabelled", "no checked solution (solver: %s); no replayed run (%s)%s" % (
                    answer, note_unsat, "".join("; " + n for n in (spec_note, note_spec) if n))
            counts[lab] += 1
            sub = os.path.join(out_dir, cls if re.match(r"^[A-Za-z]+$", cls) else "unclassified",
                               GHOST_SUBDIR if encoding == "ghost" else SUBDIR)
            os.makedirs(sub, exist_ok=True)
            path = os.path.join(sub, "%s_%s.smt2" % (stem, lab))
            os.replace(tmp, path)
            mf.write("\t".join([path, src, cls, feats, horn, lab, ev, answer, prog]) + "\n")
            mf.flush()
            print("%s\t%s\t%s\t%s" % (lab.upper(), path, cls, ev))
            if small:
                emit_small(bin_path, text, stem, src, lab, ev, out_dir, mf, counts, solve_secs, label)
    mf.close()
    print(" ".join("%s=%d" % kv for kv in counts.items()))
    return 1 if counts["conflict"] or counts.get("small-conflict") else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
