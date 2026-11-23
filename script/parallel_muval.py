#!/usr/bin/env python3
"""Race solver configurations on one input, owning only their process groups.

The first configuration to give a conclusive verdict wins; an `unknown` or `MAYBE` answer is
reported only when every configuration gives one.  A mode names the configurations raced; the
one mode races MuVal's prove-only and disprove-only entry points (`muval_prove`, `muval_disprove`,
MuVal's default with only `task` set), which shows which side answers an input.

Paths to main, configurations and input retain the caller's repository-root cwd
contract.  The timeout/options environment interface is shared with old callers.
"""

import csv
import math
import os
import re
import shlex
import signal
import subprocess
import sys
import tempfile
import time


CONFIGS = {
    "muval": ("muval_prove", "muval_disprove"),
}
VERDICT = re.compile(
    r"(valid|invalid|sat|unsat|YES|NO|infeasible|unknown|MAYBE|timeout)"
    r"(?:,([0-9]+(?:,[0-9]+\|[0-9]+)?|))?"
)
SIGNALS = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)


class Interrupted(Exception):
    def __init__(self, signum):
        self.signum = signum


def group_exists(pgid):
    try:
        os.killpg(pgid, 0)
        return True
    except ProcessLookupError:
        return False


def stop_owned(children):
    # A leader may already have exited while its descendants still own the group.
    # Never gate killpg on Popen.poll(), and never use process-name-wide killing.
    for signum in SIGNALS:
        signal.signal(signum, signal.SIG_IGN)
    errors = []
    for child, _ in children:
        try:
            os.killpg(child.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        except OSError as exc:
            errors.append(exc)
    deadline = time.monotonic() + 0.25
    while time.monotonic() < deadline:
        for child, _ in children:
            child.poll()
        try:
            if not any(group_exists(child.pid) for child, _ in children):
                break
        except OSError as exc:
            errors.append(exc)
            break
        time.sleep(0.01)
    for child, _ in children:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        except OSError as exc:
            errors.append(exc)
    for child, _ in children:
        try:
            child.wait(timeout=1)
        except subprocess.TimeoutExpired:
            errors.append(OSError(f"owned child {child.pid} did not exit after KILL"))
        except OSError as exc:
            errors.append(exc)
    if errors:
        raise errors[0]


def run(mode, filename):
    started = time.monotonic()
    children = []
    received_signal = None

    def interrupted(signum, _frame):
        nonlocal received_signal
        # Record cancellation rather than raising between spawn and registration.
        # Do not block the signals: the spawned backend must inherit an unblocked
        # mask so that TERM can run its own shutdown handling before forced KILL.
        if received_signal is None:
            received_signal = signum

    def check_signal():
        if received_signal is not None:
            raise Interrupted(received_signal)

    result, iterations, status = "abort", "", 2
    try:
        budget = float(os.environ.get("timeout", ""))
        if not math.isfinite(budget) or budget <= 0:
            raise ValueError("timeout must be positive and finite")
        options = shlex.split(os.environ.get("options", ""))
        configs = [f"./config/solver/{name}.json" for name in CONFIGS[mode]]
        if not all(os.path.isfile(config) for config in configs):
            raise ValueError("a selected solver configuration is missing")
        for signum in SIGNALS:
            signal.signal(signum, interrupted)
        with tempfile.TemporaryDirectory(prefix="coar-parallel-") as directory:
            try:
                for index, config in enumerate(configs):
                    check_signal()
                    output = open(os.path.join(directory, str(index)), "w+b")
                    try:
                        child = subprocess.Popen(
                            ["./_build/default/main.exe", "-c", config, *options, filename],
                            stdout=output,
                            start_new_session=True,
                        )
                        children.append((child, output))
                        check_signal()
                    except BaseException:
                        if not any(stream is output for _, stream in children):
                            output.close()
                        raise
                pending = set(range(len(children)))
                inconclusive = []
                deadline = started + budget
                while pending:
                    check_signal()
                    if time.monotonic() >= deadline:
                        result, status = "timeout", 124
                        break
                    winner = None
                    for index in sorted(pending):
                        child, output = children[index]
                        code = child.poll()
                        if code is None:
                            continue
                        pending.remove(index)
                        if code != 0:
                            continue
                        output.seek(0)
                        raw = output.read(1024 * 1024 + 1)
                        if len(raw) > 1024 * 1024:
                            continue
                        text = raw.decode("utf-8", errors="replace").strip()
                        match = VERDICT.fullmatch(text)
                        if match is None:
                            continue
                        verdict, count = match.group(1), match.group(2) or ""
                        if verdict in ("unknown", "MAYBE", "timeout"):
                            inconclusive.append((verdict, count))
                        elif winner is None:
                            winner = (verdict, count)
                    check_signal()
                    if time.monotonic() >= deadline:
                        result, status = "timeout", 124
                        break
                    if winner is not None:
                        result, iterations = winner
                        status = 0
                        break
                    if not pending:
                        if len(inconclusive) == len(children):
                            iterations = inconclusive[0][1]
                            if any(verdict == "timeout" for verdict, _ in inconclusive):
                                result, status = "timeout", 124
                            else:
                                result, status = "unknown", 0
                        else:
                            result, status = "abort", 1
                        break
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        result, status = "timeout", 124
                        break
                    time.sleep(min(0.01, remaining))
            finally:
                try:
                    stop_owned(children)
                finally:
                    for _, output in children:
                        output.close()
    except Interrupted as exc:
        result, status = "abort", 128 + exc.signum
    except (ValueError, OSError) as exc:
        print(f"parallel_muval: {exc}", file=sys.stderr)
        result, status = "abort", 2
    csv.writer(sys.stdout, lineterminator="\n").writerow(
        [filename, result, f"{time.monotonic() - started:.9f}", *iterations.split(",")]
    )
    return status


def main():
    if len(sys.argv) != 3 or sys.argv[1] not in CONFIGS:
        print("usage: parallel_muval.py MODE FILE", file=sys.stderr)
        return 2
    return run(sys.argv[1], sys.argv[2])


if __name__ == "__main__":
    sys.exit(main())
