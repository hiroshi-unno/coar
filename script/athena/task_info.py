#!/usr/bin/env python3
"""Reads an SV-COMP task definition (format 2.0 .yml) for run.sh and batch.sh.

Prints, one per line, tab-separated:
  input<TAB><absolute path of the input file>
  data_model<TAB><ILP32 or LP64>
  property<TAB><name><TAB><expected verdict: true, false or ->TAB><subproperty or ->
one property line per property of the task, named after its .prp file (unreach-call, termination,
valid-memsafety, ...).  A task with several input files is refused (exit status 2), since the wrapper
takes one.  Needs PyYAML.
"""

import os
import sys

import yaml


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: task_info.py TASK.yml", file=sys.stderr)
        return 2
    path = sys.argv[1]
    with open(path, encoding="utf-8") as f:
        task = yaml.safe_load(f)
    base = os.path.dirname(os.path.abspath(path))
    inputs = task.get("input_files")
    if isinstance(inputs, list):
        if len(inputs) != 1:
            print(f"error: {path}: {len(inputs)} input files; one is supported", file=sys.stderr)
            return 2
        inputs = inputs[0]
    if not isinstance(inputs, str):
        print(f"error: {path}: no input_files", file=sys.stderr)
        return 2
    print(f"input\t{os.path.normpath(os.path.join(base, inputs))}")
    options = task.get("options") or {}
    print(f"data_model\t{options.get('data_model', 'ILP32')}")
    for prop in task.get("properties") or []:
        name = os.path.basename(prop.get("property_file", ""))
        if name.endswith(".prp"):
            name = name[: -len(".prp")]
        expected = prop.get("expected_verdict")
        expected = "-" if expected is None else ("true" if expected else "false")
        sub = prop.get("subproperty") or "-"
        print(f"property\t{name}\t{expected}\t{sub}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
