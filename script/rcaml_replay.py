#!/usr/bin/env python3
"""Replay the failing runs RCaml prints with its `invalid` verdicts in native OCaml.

RCaml answers `invalid` outside its first-order fragment only with a run of the program that violates the
assertion, found by its own evaluator of OCaml programs, and prints the run after the verdict line when
`report_counterexample` is on:

    invalid,0   	@assert type_of(main) <: ... [#1]
    counterexample (a run of the program): main 0
      outcome: the result is outside the asserted result type
      result: 1

This script checks each such run independently of that evaluator: it turns the source file into a native OCaml 5
program (the effect interface RCaml programs declare as `external perform/continue/try_with/match_with/raise : ... =
"unknown"` is replaced by definitions over OCaml's own `Effect` module; every other line is kept), appends the
printed call, runs it with the `ocaml` toplevel and compares what happens with the printed outcome:
  - "the result is outside the asserted result type": the native result must equal the printed result (OCaml's
    structural equality), and the predicate RCaml prints with the run (`refinement: fun coar_r -> ...`, the result
    type's refinement with the argument values substituted, rendered in OCaml) must be false of the native result:
    so whether the result violates the refinement is decided by OCaml, not by RCaml's evaluation of the formula.
    A predicate printed as `refinement (weakened):` is implied by the refinement (parts it could not render were
    replaced by `true` where positive and `false` where negative), so it being false still shows the violation, and
    it being true leaves the run unconfirmed rather than contradicted; a run with no predicate is unconfirmed;
  - "an assertion failed": `Assert_failure` must escape;
  - "the exception Division_by_zero escaped": `Division_by_zero` must escape;
  - "the exception Invalid_argument "Random.int" escaped": that exception must escape (OCaml's `Random.int n` raises
    it for a bound outside 0 < n <= 2^30 - 1, before any draw);
  - "the operation C was performed and not handled": `Effect.Unhandled` must escape;
  - "the exception C escaped": the program's own exception must escape (a declared `exn` value, or a native
    exception of an `exception C` item whose constructor is `C`; for `C` one of Assert_failure, Division_by_zero and
    Invalid_argument, which the exception syntax rewrites into the declared `exn` where a handler can catch them, the
    native built-in exception itself);
  - "an assertion failed during the top-level evaluation" (printed with the call `()`), "the exception
    Division_by_zero escaped during the top-level evaluation" and its `Invalid_argument "Random.int"` twin: the
    source's own top level must end with that exception uncaught, so that the appended call never runs (the `ocaml` toplevel's `Exception: ...` line).
Every replayed run is also checked for integer overflow: the native program's `+ - * / ~- abs succ pred incr decr`
are replaced by versions that record when the mathematical result leaves OCaml's native range (the run itself goes
on wrapping, as native code does).  RCaml's integers are mathematical, so a native run that overflowed is not a run
of the program in RCaml's semantics and is listed as UNCONFIRMED whatever its outcome.
Nondeterminism is replayed from the run's record: the values its `choices:` line lists, in the order the run made
them (none when it printed no such line), are the answers of the native program's nondeterministic sources in turn --
an external with no other meaning whose declared result is `int` or `bool` (RCaml's evaluator reads such an external
as a nondeterministic input; one returning `unit` makes no choice and returns `()`), and `Random.int n`, whose draw
must lie in [0, n).  The replay follows the recorded choices exactly or fails: a draw past the end of the record, a
draw of the other type, a `Random.int` draw outside its bound or a record not used up by the end of the run makes the
run a DISAGREEMENT ("does not follow the recorded choices"), whatever its outcome, and a mismatch is kept outside the
exception it raises so that a program catching every exception cannot hide it.
A run is NOT REPLAYABLE natively, and is listed as such with the reason, when it resumes a continuation twice and
either the program declares no effect interface (RCaml's continuations are multi-shot, OCaml's raise
`Continuation_already_resumed`; with the interface it is replayed by re-execution, below) or the run made choices
(re-execution would take them again), and when the program declares an external this script gives no native meaning
(one whose result is not `int`, `bool` or `unit` and that is not part of the effect interface).  A native program that
does not compile is listed as NOT REPLAYED with the compiler's first error line.

Usage:
  rcaml_replay.py [--bin MAIN_EXE] [--timeout SECS] FILE.ml ...   run RCaml (report_counterexample on) on each file
  rcaml_replay.py --outputs LIST                                   LIST: lines `SOURCE<TAB>STDOUT_FILE` of earlier runs
  rcaml_replay.py --self-test                                      the checks' negative controls (below)
Environment: RCAML_REPLAY_TAMPER=1 replaces every expectation by a wrong one (the check's negative control: every
replayable run must then be reported as a DISAGREEMENT); RCAML_REPLAY_TAMPER=refinement negates every printed
predicate (every run of a result outside its type must then be a DISAGREEMENT or, weakened, UNCONFIRMED).
--self-test replays hand-written runs of the regression inputs of the two extra checks, as an evaluator without them
would print them: a run whose native arithmetic overflows must be UNCONFIRMED, and a run whose printed predicate is
true of its result must be a DISAGREEMENT; and runs of a program with a nondeterministic external: the recorded run
must AGREE, and the same run with a choice too few, one too many, one of the wrong type or a record taking another path
must be a DISAGREEMENT; it prints PASS or FAIL per run.
Exit status: 0 when every replayed run agrees (or is not replayable or not replayed), 1 when one disagrees or is
unconfirmed, 2 on usage errors.  The last line is a count line.
"""

import os
import re
import subprocess
import sys
import tempfile

PRELUDE_TOP = (
    "exception Coar_replay_exn of Obj.t\n"
    "type _ Effect.t += Coar_replay_shift : bool * Obj.t -> Obj.t Effect.t\n"
    # integer operations that record an overflow (a mathematical result outside [min_int, max_int]) and return the
    # wrapped result as native code does; the program's own uses of the operators are rebound to them
    "let coar_overflowed = ref false\n"
    "let coar_add (a : int) (b : int) : int = let r = Stdlib.( + ) a b in\n"
    "  if Stdlib.( && ) (Stdlib.( = ) (a >= 0) (b >= 0)) (Stdlib.( <> ) (r >= 0) (a >= 0))\n"
    "  then coar_overflowed := true; r\n"
    "let coar_sub (a : int) (b : int) : int = let r = Stdlib.( - ) a b in\n"
    "  if Stdlib.( && ) (Stdlib.( <> ) (a >= 0) (b >= 0)) (Stdlib.( <> ) (r >= 0) (a >= 0))\n"
    "  then coar_overflowed := true; r\n"
    "let coar_mul (a : int) (b : int) : int = let r = Stdlib.( * ) a b in\n"
    "  if Stdlib.( && ) (a <> 0)\n"
    "       (Stdlib.( || ) (Stdlib.( <> ) (Stdlib.( / ) r a) b)\n"
    "          (Stdlib.( && ) (a = -1) (b = Stdlib.min_int)))\n"
    "  then coar_overflowed := true; r\n"
    "let coar_div (a : int) (b : int) : int =\n"
    "  if Stdlib.( && ) (a = Stdlib.min_int) (b = -1) then coar_overflowed := true; Stdlib.( / ) a b\n"
    "let coar_neg (a : int) : int = if a = Stdlib.min_int then coar_overflowed := true; Stdlib.( ~- ) a\n"
    "let coar_abs (a : int) : int = if a = Stdlib.min_int then coar_overflowed := true; Stdlib.abs a\n"
    "let ( + ) = coar_add\nlet ( - ) = coar_sub\nlet ( * ) = coar_mul\nlet ( / ) = coar_div\n"
    "let ( ~- ) = coar_neg\nlet abs = coar_abs\n"
    "let succ a = coar_add a 1\nlet pred a = coar_sub a 1\n"
    "let incr r = r := coar_add !r 1\nlet decr r = r := coar_sub !r 1\n"
)

# needs the program's [eff] type, so placed before the first replaced external
PRELUDE_EFF = "type _ Effect.t += Coar_replay_op : 'a eff -> 'a Effect.t\n"

SHIMS = {
    "perform": "let perform (e : 'a eff) : 'a = Effect.perform (Coar_replay_op e)\n",
    "continue": (
        "let continue (k : ('a, 'b) continuation) (v : 'a) : 'b =\n"
        "  Effect.Deep.continue (Obj.magic k : ('a, 'b) Effect.Deep.continuation) v\n"
    ),
    "try_with": (
        "let try_with (f : 'a -> 'b) (x : 'a) (h : 'b effect_handler) : 'b =\n"
        "  Effect.Deep.try_with f x\n"
        "    { Effect.Deep.effc = (fun (type c) (e : c Effect.t) ->\n"
        "        match e with\n"
        "        | Coar_replay_op op -> (match h.effc op with\n"
        "            | None -> None\n"
        "            | Some g -> Some (fun (k : (c, 'b) Effect.Deep.continuation) -> g (Obj.magic k)))\n"
        "        | _ -> None) }\n"
    ),
    "match_with": (
        "let match_with (f : 'a -> 'b) (x : 'a) (h : ('b, 'c) handler) : 'c =\n"
        "  Effect.Deep.match_with f x\n"
        "    { Effect.Deep.retc = h.retc;\n"
        "      exnc = (fun e -> match e with\n"
        "        | Coar_replay_exn r -> h.exnc (Obj.obj r)\n"
        "        | e -> h.exnc (Obj.magic e));\n"
        "      effc = (fun (type d) (e : d Effect.t) ->\n"
        "        match e with\n"
        "        | Coar_replay_op op -> (match h.effc op with\n"
        "            | None -> None\n"
        "            | Some g -> Some (fun (k : (d, 'c) Effect.Deep.continuation) -> g (Obj.magic k)))\n"
        "        | _ -> None) }\n"
    ),
    # a value of OCaml's own exception type (an extension constructor, tag Object_tag, or a block whose first field
    # is one) is raised as it is; a value of a variant the program calls [exn] is wrapped
    # RCaml's delimited control: [shift f] and [shift0 f] capture up to the nearest [reset]; the body of [shift]
    # runs inside the delimiter again, that of [shift0] outside; a captured continuation reinstates the delimiter
    # (deep handler).  Values cross the effect untyped.
    "shift": "let shift (f : ('a -> 'b) -> 'c) : 'd = Obj.obj (Effect.perform (Coar_replay_shift (false, Obj.repr f)))\n",
    "shift0": "let shift0 (f : ('a -> 'b) -> 'c) : 'd = Obj.obj (Effect.perform (Coar_replay_shift (true, Obj.repr f)))\n",
    "reset": (
        "let reset (th : unit -> 'a) : 'b =\n"
        "  let rec delimit (thunk : unit -> Obj.t) : Obj.t =\n"
        "    Effect.Deep.match_with thunk ()\n"
        "      { Effect.Deep.retc = (fun v -> v);\n"
        "        exnc = Stdlib.raise;\n"
        "        effc = (fun (type c) (e : c Effect.t) ->\n"
        "          match e with\n"
        "          | Coar_replay_shift (zero, f) -> Some (fun (k : (c, Obj.t) Effect.Deep.continuation) ->\n"
        "              let kf v = Effect.Deep.continue k (Obj.obj v) in\n"
        "              let body () = (Obj.obj f : (Obj.t -> Obj.t) -> Obj.t) kf in\n"
        "              if zero then body () else delimit body)\n"
        "          | _ -> None) }\n"
        "  in\n"
        "  Obj.obj (delimit (fun () -> Obj.repr (th ())))\n"
    ),
    "raise": (
        "let raise (e : exn) : 'a =\n"
        "  let r = Obj.repr e in\n"
        "  let is_ext v = Obj.is_block v && Obj.tag v = Obj.object_tag in\n"
        "  if is_ext r || (Obj.is_block r && Obj.size r > 0 && is_ext (Obj.field r 0))\n"
        "  then Stdlib.raise (Obj.obj r : Printexc.t)\n"
        "  else Stdlib.raise (Coar_replay_exn r)\n"
    ),
}

# The same interface with multi-shot continuations by re-execution: a continuation is a function that runs the
# handled computation again from its start, answering the operations this handler handled before from the record
# of their answers (without calling the handler again: those clauses already ran) and the next one with the value
# given.  This is exact for a handled computation whose only effects are the operations it performs (a computation
# that also writes a reference would write it again); a run replayed this way is reported as such.
MULTI_SHOT_SHIMS = dict(SHIMS)
MULTI_SHOT_SHIMS["continue"] = (
    "let continue (k : ('a, 'b) continuation) (v : 'a) : 'b = (Obj.magic k : 'a -> 'b) v\n"
)
_REEXEC_EFFC = (
    "        effc = (fun (type d) (e : d Effect.t) ->\n"
    "          match e with\n"
    "          | Coar_replay_op op -> (match h.effc op with\n"
    "              | None -> None\n"
    "              | Some g -> Some (fun (k : (d, %s) Effect.Deep.continuation) ->\n"
    "                  match !pending with\n"
    "                  | a :: rest -> pending := rest; Effect.Deep.continue k (Obj.obj a)\n"
    "                  | [] -> g (Obj.magic (fun (v : d) -> run (answers @ [Obj.repr v])))))\n"
    "          | _ -> None) }\n"
)
MULTI_SHOT_SHIMS["try_with"] = (
    "let try_with (f : 'a -> 'b) (x : 'a) (h : 'b effect_handler) : 'b =\n"
    "  let rec run (answers : Obj.t list) : 'b =\n"
    "    let pending = ref answers in\n"
    "    Effect.Deep.match_with f x\n"
    "      { Effect.Deep.retc = (fun v -> v);\n"
    "        exnc = Stdlib.raise;\n" + (_REEXEC_EFFC % "'b") +
    "  in\n"
    "  run []\n"
)
MULTI_SHOT_SHIMS["match_with"] = (
    "let match_with (f : 'a -> 'b) (x : 'a) (h : ('b, 'c) handler) : 'c =\n"
    "  let rec run (answers : Obj.t list) : 'c =\n"
    "    let pending = ref answers in\n"
    "    Effect.Deep.match_with f x\n"
    "      { Effect.Deep.retc = h.retc;\n"
    "        exnc = (fun e -> match e with\n"
    "          | Coar_replay_exn r -> h.exnc (Obj.obj r)\n"
    "          | e -> h.exnc (Obj.magic e));\n" + (_REEXEC_EFFC % "'c") +
    "  in\n"
    "  run []\n"
)

EXTERNAL = re.compile(r'^\s*external\s+([A-Za-z_][A-Za-z0-9_\']*)\s*:(.*)=\s*"[^"]*"\s*$')


def nondet_signature(type_text):
    """(arity, result) of an external whose declared type is `t1 -> ... -> tn -> r` with n >= 1 and r one of int, bool
    and unit, else None.  RCaml's evaluator reads exactly such an external with no known meaning as a nondeterministic
    input: an int or bool result is a choice it records in the run's `choices:` line, a unit result is no choice."""
    parts, depth, cur, i = [], 0, "", 0
    while i < len(type_text):
        c = type_text[i]
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
        if depth == 0 and type_text.startswith("->", i):
            parts.append(cur)
            cur, i = "", i + 2
            continue
        cur += c
        i += 1
    parts.append(cur)
    result = parts[-1].strip()
    if len(parts) < 2 or result not in ("int", "bool", "unit"):
        return None
    return len(parts) - 1, result


def nondet_shim(name, arity, result):
    """A native definition of a nondeterministic external that takes the run's next recorded choice."""
    body = {"int": "coar_choose_int ()", "bool": "coar_choose_bool ()", "unit": "()"}[result]
    return "let %s %s : %s = %s\n" % (name, " ".join(["_"] * arity), result, body)


def choices_prelude(choices):
    """The run's recorded choices, as a queue every nondeterministic source of the native program takes from in order:
    a nondeterministic external of int or bool result, and [Random.int n] (a [Random] module shadowing the library's,
    whose draw must lie in [0, n); a bound outside 0 < n <= 2^30 - 1 raises Invalid_argument "Random.int" before any
    draw, as the library's does).  A draw past the end of the record, a draw of the other type, a [Random.int] draw
    outside its bound and a record not used up at the end are mismatches: the native run does not follow the recorded
    one, and the replay says so (`REPLAY choices-mismatch ...`) rather than going on with a value the run never chose.
    The first mismatch is also kept in a reference, so a program that catches every exception cannot hide it."""
    vals = []
    for c in choices:
        if c in ("true", "false"):
            vals.append("Coar_bool %s" % c)
        elif re.match(r"^\(?-?[0-9]+\)?$", c):
            vals.append("Coar_int %s" % c)
        else:
            return None
    return (
        "type coar_choice = Coar_int of int | Coar_bool of bool\n"
        "let coar_choices = ref [%s]\n"
        "let coar_choice_mismatch : string option ref = ref None\n"
        "let coar_mismatch (s : string) = (if !coar_choice_mismatch = None then coar_choice_mismatch := Some s);\n"
        "  failwith (\"coar replay: \" ^ s)\n"
        "let coar_next () = match !coar_choices with\n"
        "  | c :: rest -> coar_choices := rest; c\n"
        "  | [] -> coar_mismatch \"more choices than the run made\"\n"
        "let coar_choose_int () = match coar_next () with\n"
        "  | Coar_int n -> n | Coar_bool _ -> coar_mismatch \"an int choice where the run chose a bool\"\n"
        "let coar_choose_bool () = match coar_next () with\n"
        "  | Coar_bool b -> b | Coar_int _ -> coar_mismatch \"a bool choice where the run chose an int\"\n"
        "module Random = struct\n"
        "  let int (n : int) =\n"
        "    if Stdlib.( || ) (Stdlib.( <= ) n 0) (Stdlib.( > ) n 0x3FFFFFFF) then Stdlib.invalid_arg \"Random.int\" else\n"
        "    let v = coar_choose_int () in\n"
        "    if Stdlib.( || ) (v < 0) (v >= n) then coar_mismatch \"a Random.int draw outside its bound\" else v\n"
        "end\n" % "; ".join(vals))


def native_program(source, call, expect_result, shims=SHIMS, choices=(), refinement=None):
    """The native program, or (None, reason) when the source has an external without a native meaning.  [choices]:
    the values the run's nondeterministic choices took, in order (its `choices:` line, empty when it printed none),
    which the native program's nondeterministic externals and [Random.int] draws take in turn (choices_prelude).
    [refinement]: the printed predicate, applied to the native result.  The program prints the outcome first, then
    `REPLAY choices-mismatch <why>` when it did not follow the recorded choices exactly, `REPLAY overflow` when its
    arithmetic overflowed, and `REPLAY refinement-true` or `-false` for a predicate."""
    prelude = choices_prelude(choices)
    if prelude is None:
        return None, "a recorded choice that is neither an int nor a bool: %s" % " ".join(choices)
    out = [PRELUDE_TOP, prelude]
    eff_done = False
    for line in source.split("\n"):
        m = EXTERNAL.match(line)
        if m:
            name = m.group(1)
            if name not in shims:
                sig = nondet_signature(m.group(2))
                if sig is None:
                    return None, "the external %s has no native meaning here" % name
                out.append(nondet_shim(name, *sig))
                continue
            if not eff_done and name in ("perform", "continue", "try_with", "match_with"):
                out.append(PRELUDE_EFF)
                eff_done = True
            out.append(shims[name])
        else:
            out.append(line + "\n")
    if expect_result is not None:
        ret = '(if coar_replay_r = (%s) then "result-equal" else "result-different")' % expect_result
    else:
        ret = '"returned"'
    if refinement is not None:
        # evaluated after the outcome is printed, so an exception it raises does not hide the outcome; its integer
        # operations are the overflow-checked ones, and an overflow there counts as the run's
        ret += ('; report (match (try Some ((%s) coar_replay_r) with _ -> None) with\n'
                '      | Some true -> "refinement-true" | Some false -> "refinement-false"\n'
                '      | None -> "refinement-raised")' % refinement)
    out.append(
        "\nlet () =\n"
        '  let report s = print_endline ("REPLAY " ^ s) in\n'
        "  (match (try Stdlib.Ok (%s) with e -> Stdlib.Error e) with\n"
        "  | Stdlib.Ok coar_replay_r -> report %s\n"
        "  | Stdlib.Error e -> (match e with\n"
        '    | Assert_failure _ -> report "assertion-failure"\n'
        '    | Division_by_zero -> report "division-by-zero"\n'
        '    | Invalid_argument "Random.int" -> report "random-int-invalid-argument"\n'
        '    | Effect.Unhandled _ -> report "unhandled-operation"\n'
        '    | Effect.Continuation_already_resumed -> report "multi-shot"\n'
        '    | Coar_replay_exn _ -> report "exception"\n'
        '    | e -> report ("other " ^ Printexc.to_string e)));\n'
        '  (match !coar_choice_mismatch with\n'
        '   | Some s -> report ("choices-mismatch " ^ s)\n'
        '   | None -> if !coar_choices <> [] then report "choices-mismatch fewer choices than the run made");\n'
        '  if !coar_overflowed then report "overflow"\n' % (call, ret)
    )
    return "".join(out), None


def expectation(outcome):
    if outcome == "an assertion failed during the top-level evaluation":
        return "toplevel-assertion-failure"
    if outcome == "the exception Division_by_zero escaped during the top-level evaluation":
        return "toplevel-division-by-zero"
    if outcome == 'the exception Invalid_argument "Random.int" escaped during the top-level evaluation':
        return "toplevel-random-int-invalid-argument"
    if outcome.startswith("the result is outside"):
        return "result-equal"
    if outcome == "an assertion failed":
        return "assertion-failure"
    if outcome == "the exception Division_by_zero escaped":
        return "division-by-zero"
    if outcome == 'the exception Invalid_argument "Random.int" escaped':
        return "random-int-invalid-argument"
    if outcome.startswith("the operation ") and outcome.endswith("was performed and not handled"):
        return "unhandled-operation"
    if outcome.startswith("the exception ") and outcome.endswith(" escaped"):
        return "exception"
    return None


def runs_of_output(text):
    """The runs printed after `invalid` lines: dicts with call, outcome, result, choices, refinement (the predicate)
    and exact (whether it was printed as exact rather than weakened)."""
    runs = []
    cur = None
    for line in text.split("\n"):
        if line.startswith("counterexample (a run of the program): "):
            cur = {"call": line[len("counterexample (a run of the program): "):], "outcome": None,
                   "result": None, "choices": None, "refinement": None, "exact": False}
            runs.append(cur)
        elif cur is not None and line.startswith("  outcome: "):
            cur["outcome"] = line[len("  outcome: "):]
        elif cur is not None and line.startswith("  result: "):
            cur["result"] = line[len("  result: "):]
        elif cur is not None and line.startswith("  choices: "):
            cur["choices"] = line[len("  choices: "):]
        elif cur is not None and line.startswith("  refinement: "):
            cur["refinement"] = line[len("  refinement: "):]
            cur["exact"] = True
        elif cur is not None and line.startswith("  refinement (weakened): "):
            cur["refinement"] = line[len("  refinement (weakened): "):]
            cur["exact"] = False
        elif not line.startswith("  "):
            cur = None
    return runs


def replay(source_path, run, tamper):
    """(status, detail): status AGREES, DISAGREES, UNCONFIRMED, NOT-REPLAYABLE or NOT-REPLAYED.  [tamper]: False, True
    (a wrong expected outcome) or "refinement" (the printed predicate negated)."""
    with open(source_path) as f:
        source = f.read()
    # every run is replayed against its recorded choices, none when it printed none, so that a native draw the run
    # did not make is a mismatch rather than a fresh random value
    choices = run["choices"].split() if run["choices"] else []
    want = expectation(run["outcome"] or "")
    if want is None:
        return "NOT-REPLAYED", "an outcome this script does not know: %r" % run["outcome"]
    result = run["result"] if want == "result-equal" else None
    refinement = run.get("refinement") if want == "result-equal" else None
    if refinement is not None and tamper == "refinement":
        refinement = "(fun coar_x -> Stdlib.not ((%s) coar_x))" % refinement
    if tamper is True:
        # a wrong expectation: a result no run of these programs returns, or a result where a failure was printed
        result = "Obj.magic 1234567"
        want = "result-equal"
    def attempt(shims):
        program, why = native_program(source, run["call"], result, shims, choices, refinement)
        if program is None:
            return None, why
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "replay.ml")
            with open(path, "w") as f:
                f.write(program)
            p = subprocess.run(["ocaml", path], capture_output=True, text=True, timeout=120)
        got = [l[len("REPLAY "):] for l in p.stdout.split("\n") if l.startswith("REPLAY ")]
        if not got:
            # the source's own top level raised before the appended call ran: every exception the call raises is
            # caught and reported above, so an uncaught one comes from the top level
            # (compiler warnings may come first, so the toplevel's own `Exception:` line is looked for)
            uncaught = [l for l in p.stderr.split("\n") if l.startswith("Exception: ")]
            if uncaught and uncaught[-1].startswith("Exception: Assert_failure"):
                return "toplevel-assertion-failure", None
            if uncaught and uncaught[-1].startswith("Exception: Division_by_zero"):
                return "toplevel-division-by-zero", None
            if uncaught and uncaught[-1].startswith('Exception: Invalid_argument "Random.int"'):
                return "toplevel-random-int-invalid-argument", None
            err = [l for l in p.stderr.split("\n") if "Error" in l or "rror:" in l]
            return None, "the native program did not run: %s" % (err[0] if err else p.stderr.strip()[:200])
        extra["overflow"] = "overflow" in got[1:]
        extra["choices"] = next((g[len("choices-mismatch "):] for g in got[1:] if g.startswith("choices-mismatch ")),
                                None)
        extra["refinement"] = next((g for g in got[1:] if g.startswith("refinement-")), None)
        return got[0], None

    extra = {"overflow": False, "refinement": None, "choices": None}

    got, why = attempt(SHIMS)
    mode = "one-shot"
    if got == "multi-shot":
        if not any(EXTERNAL.match(l) for l in source.split("\n")):
            return "NOT-REPLAYABLE", "a native effect program that resumes a continuation twice"
        if choices:
            # re-execution runs the handled computation again from its start, so it would take the choices made
            # inside it a second time
            return "NOT-REPLAYABLE", "a run with choices that resumes a continuation twice"
        got, why = attempt(MULTI_SHOT_SHIMS)
        mode = "multi-shot by re-execution"
    if got is None:
        return ("NOT-REPLAYABLE" if why.startswith(("the external", "a recorded choice")) else "NOT-REPLAYED"), why
    if extra["choices"] is not None:
        # the native run did not follow the recorded choices: whatever its outcome, it is not the printed run
        return "DISAGREES", "the native run does not follow the recorded choices: %s (%s)" % (extra["choices"], mode)
    if want == "exception" and got.startswith("other ") and tamper is not True:
        # a program with OCaml's own `exception` items raises a native exception rather than the declared `exn`
        # value the interface shim wraps: it agrees when its constructor is the one printed (Printexc's module path
        # and arguments dropped on both sides)
        native = got[len("other "):].split("(")[0].strip().split(".")[-1]
        printed = run["outcome"][len("the exception "):-len(" escaped")].split("(")[0].strip()
        if native and native == printed:
            got = "exception"
    if want == "exception" and tamper is not True:
        # a built-in exception the exception syntax rewrote into the declared `exn` (a handler elsewhere can catch it)
        # is printed by its constructor, and the native run reports it under its own outcome: the same exception
        printed = run["outcome"][len("the exception "):-len(" escaped")].split("(")[0].split(" ")[0].strip()
        if (got, printed) in (("assertion-failure", "Assert_failure"), ("division-by-zero", "Division_by_zero"),
                              ("random-int-invalid-argument", "Invalid_argument")):
            got = "exception"
    if got != want:
        return "DISAGREES", "native %s, printed %s (%s)" % (got, want, mode)
    if extra["overflow"]:
        # the outcome agrees, but the native run is not a run on mathematical integers
        return "UNCONFIRMED", "%s, but the native arithmetic overflowed (%s)" % (got, mode)
    if want == "result-equal" and not tamper is True:
        r = extra["refinement"]
        if refinement is None:
            return "UNCONFIRMED", "%s, but no refinement predicate was printed to evaluate (%s)" % (got, mode)
        if r == "refinement-true":
            if run.get("exact"):
                return "DISAGREES", "native result satisfies the printed refinement (%s)" % mode
            return "UNCONFIRMED", "native result satisfies the weakened refinement (%s)" % mode
        if r != "refinement-false":
            return "UNCONFIRMED", "%s, the refinement predicate gave %s (%s)" % (got, r, mode)
        return "AGREES", "%s, refinement false natively (%s)" % (got, mode)
    return "AGREES", "%s (%s)" % (got, mode)


# Runs as an evaluator without the two extra checks would print them, on the regression inputs, with the status the
# replay must give.  The overflow file's run fails natively too, so only the overflow check stops it; the refinement
# file's run reproduces its printed result, so only the native evaluation of the refinement stops it.
SELF_TESTS = [
    ("benchmarks/OCaml/safety/simple/overflow_dependent_failing_run_invalid.ml",
     {"call": "main (fun x -> x) 2", "outcome": "an assertion failed", "result": None, "choices": None,
      "refinement": None, "exact": False}, "UNCONFIRMED"),
    ("benchmarks/OCaml/safety/simple/result_refinement_universal_pattern_valid.ml",
     {"call": "main 0", "outcome": "the result is outside the asserted result type", "result": "((), [0])",
      "choices": None, "exact": True,
      "refinement": "fun coar_r -> (match coar_r with (coar_u1, coar_u2) -> (Stdlib.( <> ) coar_u2 []) | _ -> true)"},
     "DISAGREES"),
    ("benchmarks/OCaml/safety/simple/result_refinement_universal_pattern_valid.ml",
     {"call": "main 0", "outcome": "the result is outside the asserted result type", "result": "((), [0])",
      "choices": None, "exact": False,
      "refinement": "fun coar_r -> (match coar_r with (coar_u1, coar_u2) -> (Stdlib.( <> ) coar_u2 []) | _ -> true)"},
     "UNCONFIRMED"),
    ("benchmarks/OCaml/safety/simple/result_refinement_universal_pattern_valid.ml",
     {"call": "main 0", "outcome": "the result is outside the asserted result type", "result": "((), [0])",
      "choices": None, "exact": True, "refinement": None}, "UNCONFIRMED"),
    # the positive control: the same run with a refinement the result violates
    ("benchmarks/OCaml/safety/simple/result_refinement_universal_pattern_valid.ml",
     {"call": "main 0", "outcome": "the result is outside the asserted result type", "result": "((), [0])",
      "choices": None, "exact": True,
      "refinement": "fun coar_r -> (match coar_r with (coar_u1, coar_u2) -> (Stdlib.( = ) coar_u2 []) | _ -> true)"},
     "AGREES"),
    # a failing top level, and the same printed run against the file whose top level returns
    ("benchmarks/QHFL/simple/recursive_identity_group_eager_assert_false_unsat.ml",
     {"call": "()", "outcome": "an assertion failed during the top-level evaluation", "result": None,
      "choices": None, "refinement": None, "exact": False}, "AGREES"),
    ("benchmarks/QHFL/simple/recursive_identity_group_eager_assert_true_sat.ml",
     {"call": "()", "outcome": "an assertion failed during the top-level evaluation", "result": None,
      "choices": None, "refinement": None, "exact": False}, "DISAGREES"),
    # a nondeterministic external (`nondet_bool : unit -> bool`): the run that stops at once fails the assertion and
    # agrees; the same outcome with a record the native run does not follow exactly -- a choice too few, one too
    # many, one of the other type -- disagrees, and so does a record that makes the run take another path
    ("benchmarks/OCaml/safety/simple/ghost_app_swapped_args_invalid.ml",
     {"call": "main 0", "outcome": "an assertion failed", "result": None, "choices": "false",
      "refinement": None, "exact": False}, "AGREES"),
    ("benchmarks/OCaml/safety/simple/ghost_app_swapped_args_invalid.ml",
     {"call": "main 0", "outcome": "an assertion failed", "result": None, "choices": None,
      "refinement": None, "exact": False}, "DISAGREES"),
    ("benchmarks/OCaml/safety/simple/ghost_app_swapped_args_invalid.ml",
     {"call": "main 0", "outcome": "an assertion failed", "result": None, "choices": "false false",
      "refinement": None, "exact": False}, "DISAGREES"),
    ("benchmarks/OCaml/safety/simple/ghost_app_swapped_args_invalid.ml",
     {"call": "main 0", "outcome": "an assertion failed", "result": None, "choices": "0",
      "refinement": None, "exact": False}, "DISAGREES"),
    ("benchmarks/OCaml/safety/simple/ghost_app_swapped_args_invalid.ml",
     {"call": "main 0", "outcome": "an assertion failed", "result": None, "choices": "true false",
      "refinement": None, "exact": False}, "DISAGREES"),
    # a native `exception` item: the run whose list holds one drawn 0 escapes with that exception and agrees; the
    # same run printed with another constructor disagrees
    ("benchmarks/OCaml/safety/tacas2015/fold_div-e.ml",
     {"call": "main 1 0", "outcome": "the exception DivisionByZero escaped", "result": None, "choices": "0",
      "refinement": None, "exact": False}, "AGREES"),
    ("benchmarks/OCaml/safety/tacas2015/fold_div-e.ml",
     {"call": "main 1 0", "outcome": "the exception Not_found escaped", "result": None, "choices": "0",
      "refinement": None, "exact": False}, "DISAGREES"),
]


def self_test():
    failed = 0
    for src, run, expected in SELF_TESTS:
        status, detail = replay(src, run, False)
        ok = status == expected
        failed += 0 if ok else 1
        print("%s\t%s\t%s\texpected %s, got %s: %s" % ("PASS" if ok else "FAIL", src, run["call"], expected, status,
                                                      detail))
    print("self-test %d: pass %d, fail %d" % (len(SELF_TESTS), len(SELF_TESTS) - failed, failed))
    return 1 if failed else 0


def main(argv):
    bin_path = "./_build/default/main.exe"
    timeout = 60
    pairs = []
    files = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--bin":
            bin_path = argv[i + 1]
            i += 2
        elif a == "--timeout":
            timeout = int(argv[i + 1])
            i += 2
        elif a == "--outputs":
            with open(argv[i + 1]) as f:
                for line in f:
                    line = line.rstrip("\n")
                    if line:
                        src, out = line.split("\t")
                        pairs.append((src, out))
            i += 2
        elif a == "--self-test":
            return self_test()
        elif a.startswith("-"):
            print(__doc__)
            return 2
        else:
            files.append(a)
            i += 1
    if not pairs and not files:
        print(__doc__)
        return 2
    tamper = {"1": True, "refinement": "refinement"}.get(os.environ.get("RCAML_REPLAY_TAMPER", ""), False)
    texts = []
    for src, out in pairs:
        with open(out) as f:
            texts.append((src, f.read()))
    if files:
        with tempfile.TemporaryDirectory() as d:
            cfg = os.path.join(d, "rcaml_report.json")
            with open(cfg, "w") as f:
                f.write('["RCaml", {"report_counterexample": true}]\n')
            for src in files:
                try:
                    p = subprocess.run(["timeout", str(timeout), bin_path, "-c", cfg, "-p", "ml", src],
                                       capture_output=True, text=True)
                    texts.append((src, p.stdout))
                except OSError as e:
                    print("RUN-FAILED %s: %s" % (src, e))
    counts = {"AGREES": 0, "DISAGREES": 0, "UNCONFIRMED": 0, "NOT-REPLAYABLE": 0, "NOT-REPLAYED": 0}
    for src, text in texts:
        for run in runs_of_output(text):
            status, detail = replay(src, run, tamper)
            counts[status] += 1
            print("%s\t%s\t%s\t%s" % (status, src, run["call"], detail))
    print("runs %d: agree %d, disagree %d, unconfirmed %d, not replayable %d, not replayed %d"
          % (sum(counts.values()), counts["AGREES"], counts["DISAGREES"], counts["UNCONFIRMED"],
             counts["NOT-REPLAYABLE"], counts["NOT-REPLAYED"]))
    return 1 if counts["DISAGREES"] or counts["UNCONFIRMED"] else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
