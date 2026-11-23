# SV-COMP 2026 Submission Files

This directory contains the submission files required to participate in SV-COMP 2026.

## 📁 File Structure

```
submissions/
├── benchexec/
│   └── muval.py                    # BenchExec tool-info module
├── fm-tools/
│   └── muval.yml                   # Tool information definition
├── benchmark-defs/
│   └── muval.xml                   # Benchmark definition
└── category-structure.yml          # Category structure definition
```

## 📝 Description of Each File

### 1. muval.py (BenchExec Tool-Info Module)

**Submission destination:** [https://github.com/sosy-lab/benchexec/tree/main/benchexec/tools](https://github.com/sosy-lab/benchexec/tree/main/benchexec/tools)

**Purpose:** Interface for BenchExec to run MuVal

**Main features:**
- `executable()`: Returns the path to the solver command
- `cmdline()`: Constructs command-line arguments
- `determine_result()`: Parses the output and determines the result

**Result mapping:**
- `YES` / `TRUE` → `RESULT_TRUE_PROP`
- `NO` → `RESULT_FALSE_TERMINATION`
- `FALSE` → `RESULT_FALSE_REACH`
- `UNKNOWN` / `TIMEOUT` → Corresponding results

### 2. muval.yml (FM-Tools Data)

**Submission destination:** [https://gitlab.com/sosy-lab/benchmarking/fm-tools](https://gitlab.com/sosy-lab/benchmarking/fm-tools) (Pull Request)

**Purpose:** Tool metadata and competition participation information

**Included information:**
- Tool ID, name, and description
- Supported language: C
- License information
- Required Ubuntu packages: clang-14, python3, python3-yaml
- Base container image: ubuntu:24.04
- Competition participation information: SV-COMP 2026, Verification track

**Items to update:**
- `maintainers.orcid`: Actual ORCID
- `maintainers.name`: Actual name
- `maintainers.institution`: Affiliation
- `versions.doi`: Zenodo DOI after uploading the archive

### 3. muval.xml (Benchmark Definition)

**Submission destination:** [https://gitlab.com/sosy-lab/sv-comp/bench-defs/benchmark-defs](https://gitlab.com/sosy-lab/sv-comp/bench-defs/benchmark-defs)

**Purpose:** Execution settings for BenchExec

**Included definitions:**
- **Termination track**:
  - BitVectors, MainControlFlow, MainHeap, Other, SoftwareSystems
- **ReachSafety track**:
  - Arrays, BitVectors, ControlFlow, Loops (major categories only)

**Resource limits:**
- Time limit: 15 minutes
- Memory limit: 15 GB
- Number of CPU cores: 4

### 4. category-structure.yml

**Purpose:** Configuration for the automatic generation script (for local use)

## 🚀 Submission Procedure

### Step 1: Upload the archive to Zenodo

```bash
# Upload coar.zip to Zenodo
# Obtain the DOI and update muval.yml
```

### Step 2: Submit the BenchExec Tool-Info Module

```bash
# GitHub Pull Request
# Submit to https://github.com/sosy-lab/benchexec
cp submissions/benchexec/muval.py <benchexec-repo>/benchexec/tools/
```

### Step 3: Submit the FM-Tools Data

```bash
# GitLab Merge Request
# Submit to https://gitlab.com/sosy-lab/benchmarking/fm-tools
cp submissions/fm-tools/muval.yml <fm-tools-repo>/data/
```

### Step 4: Submit the Benchmark Definition

```bash
# GitLab Merge Request
# Submit to https://gitlab.com/sosy-lab/sv-comp/bench-defs
cp submissions/benchmark-defs/muval.xml <bench-defs-repo>/benchmark-defs/
```

## ✅ Checklist

Items to check before submission:

- [ ] Update the maintainer information in muval.yml (ORCID, name, affiliation)
- [ ] Obtain the Zenodo DOI and update muval.yml
- [ ] Test that muval.py works correctly with BenchExec
- [ ] Check whether the category selection in muval.xml is appropriate
- [ ] Upload the tool archive to Zenodo
- [ ] Create Pull/Merge Requests for each repository

## 📚 References

- BenchExec Documentation: [https://github.com/sosy-lab/benchexec/blob/main/doc/tool-integration.md](https://github.com/sosy-lab/benchexec/blob/main/doc/tool-integration.md)
- FM-Tools Schema: ../bench-defs/fm-tools/data/schema.yml
- SV-COMP Rules: ../bench-defs/doc/rules.php

## SV-COMP 2027: version 2.0

Version 2.0 answers the termination and unreach-call tasks of the category C through the new Ptr2Arr
(`lib/Ptr2ArrFC`, on Frama-C 33.0) and llvm2lts; the other properties keep the llvm2kittel route.
`fm-tools/muval.yml` here is a copy of the FM-Tools entry as merged upstream: version 2.0
(10.5281/zenodo.23407881, 2026-10-16), 2.1 (10.5281/zenodo.24302198, 2026-11-17) and 2.3
(10.5281/zenodo.24339154, 2026-11-18), the last being SV-COMP 2027's `tool_version`; 2.1 and 2.3 pass
`--witness` to the tool-info module.

1. Build the archive: `docker build -t coar:latest .` (or the same with a context filter leaving
   out `benchmarks/`), `docker build -f script/svcomp/Dockerfile -t coar:svcomp .`, then
   `docker run --rm -v "$PWD:/output" -w /opt coar:svcomp zip -q -r /output/coar.zip coar`.
2. Check it as the FM-Tools CI would, on the CI's system and on the competition's:
   ```bash
   script/svcomp/submissions/check_smoketest.sh --image docker.io/ubuntu:24.04 --zip coar.zip \
       --packages "gcc libc6-dev python3 python3-yaml"
   script/svcomp/submissions/check_smoketest.sh --image docker.io/ubuntu:26.04 --zip coar.zip \
       --packages "gcc libc6-dev python3 python3-yaml"
   ```
   After publication, `check_smoketest.sh --yml <fm-tools>/data/muval.yml --year 2027` runs what the CI
   runs (fm-weck downloads the archive by its DOI). The CI's smoke-test job takes the version of the
   participation in the year its `YEAR` variable names, which was 2026 on 2026-10-16.
3. Publish `coar.zip` on Zenodo, then add version 2.0 with its DOI to the FM-Tools entry and make it
   SV-COMP 2027's `tool_version`.

Requirements that changed in 2.0: `gcc` and `libc6-dev` (the new Ptr2Arr preprocesses with gcc and
reads the system's headers); `clang-14` is dropped, because Ubuntu 26.04, the competition's system,
does not have it. The archive's CoAR is built on Ubuntu 24.04 (`coar-builder-2404` in the Dockerfile):
a CoAR built on 25.10 needs GLIBC_2.42 and does not start on the CI's Ubuntu 24.04.
