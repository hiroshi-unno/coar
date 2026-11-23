# Checking an SV-COMP witness locally

`validate.sh` takes a witness file that already exists and checks it against its program and
property the way SV-COMP's validation does. Nothing here produces a witness.

## Setup (once)

```bash
git submodule update --init script/svcomp/sv-witness   # witnesslint
script/svcomp/validation/setup.sh
```

`setup.sh` needs no root, apt or docker. It installs into `~/.cache/coar-witness-validation`
(override with `WITNESS_TOOLS_DIR`):
- a Python venv with witnesslint's requirements;
- a Temurin JRE 21;
- the validator releases listed in `versions.sh`, taken from fm-tools as of 2026-08-06:

| Validator | Version | Zenodo record | Registered for |
| --- | --- | --- | --- |
| CPAchecker | 4.2.2 | 17777566 | SV-COMP 2027 |
| UAutomizer, correctness | `svcomp26-correctness` | 17735224 | SV-COMP 2026 |
| UAutomizer, violation | `svcomp26-violation` | 17749227 | SV-COMP 2026 |

UAutomizer has no SV-COMP 2027 entry in fm-tools yet. When its 2027 release appears, edit
`versions.sh` (version, URL, md5) and re-run `setup.sh`: releases are installed in directories
named by version, so the new one is installed beside the old one rather than being skipped.

It is about 0.9 GB on disk.

## Use

```bash
script/svcomp/validation/validate.sh witness.yml program.c unreach-call.prp
```

| Option | Meaning |
| --- | --- |
| `--validator uautomizer\|cpachecker\|all\|none` | `none` runs witnesslint only |
| `--timelimit SEC` | default 900, as in SV-COMP |
| `--arch 32bit\|64bit` | default 32bit, i.e. ILP32 |
| `--type correctness\|violation` | default: read from `entry_type` (YAML) or `witness-type` (GraphML) |
| `--out DIR` | where full logs go |

The output has one line per tool, then `DONE`. A validator confirms a correctness witness with
`TRUE` and a violation witness with `FALSE`. `UNKNOWN`, `TIMEOUT` and `ERROR` do not confirm.

The exit status is 0 only when witnesslint passes and every validator that ran confirmed the
witness.

## Witness format 2.2

witnesslint handles format 2.2: the `sv-witness` submodule is pinned at the sv-witnesses
release tag `2.2`. `validate.sh` prints each witness's `format_version`.

The released validators support 2.2 unevenly (checked 2026-09-29 on the sv-witnesses 2.2
examples, all concurrent violation witnesses):

| Validator | Format 2.2 |
| --- | --- |
| UAutomizer `svcomp26-violation` | Reads it: `concurrent-unreach` gives `FALSE`, `concurrent-data-race` gives `FALSE(DATA-RACE)` (both confirmed), `concurrent-no-overflow` gives `TRUE` (rejected). |
| CPAchecker 4.2.2 | Does not read it. The version string is not in its list, so it fails with a `NoSuchElementException`, which `validate.sh` reports as "witness format 2.2 not supported". With the version relabelled to 2.1 it reads further and then refuses the function-enter waypoints. |

No CPAchecker release newer than 4.2.2 exists on Zenodo (2025-12-01). When one appears, update
`versions.sh`.

## Known limits (checked 2026-09-29 against the sv-witnesses examples)

- `function_contract` entries (format 2.1+) are read by neither UAutomizer svcomp26 nor
  CPAchecker 4.2.2.
- UAutomizer rejects the examples' `loop_invariant` locations that point at the loop condition
  ("witness entry could not be matched").
- CPAchecker answers UNKNOWN within 300 s on the correctness examples. SV-COMP's limit is 900 s.
- The property file must name the error function the program actually calls. Current SV-COMP uses
  `reach_error()`. The sv-witnesses example `PropertyUnreachCall.prp` still says
  `__VERIFIER_error()`.
- CPAchecker preprocesses 32-bit tasks with `cpp -m32`, which needs the i386 libc headers. When the
  system lacks `gcc-multilib`, `setup.sh` unpacks `libc6-dev-i386` without root (`apt-get download`)
  and `validate.sh` puts it on `C_INCLUDE_PATH`.
- For GraphML (v1) correctness witnesses, SV-COMP 2027 still uses CPAchecker 4.0, which is not
  installed.
- The `bench-defs` submodule is still pinned at SV-COMP 2025. `versions.sh` was read from upstream
  fm-tools instead.
