#!/usr/bin/env python3
"""Generate the muCLP (`.hes`) inputs of the infinite-state reactive-synthesis benchmarks.

The games of github.com/phheim/infinite-state-reactive-synthesis-benchmarks are kept as sources
(`.rpg`, `.issy`, `.tslmt`) in the submodule benchmarks/upstream/infinite-state-reactive-synthesis-benchmarks;
this repository stores no `.hes` made from them.  This script makes one `.hes` per source in an
ignored directory (default benchmarks/muCLP/issy), with the generator the source's format asks for:

  .rpg    rpgencode muclp < SRC                (rpglib 2ddb0a8: the tool that made the POPL 2024
                                                artifact's .hes files, reproduced byte for byte);
          issy --encode-muclp --rpg SRC         only when rpgencode is absent or fails
  .issy   issy --encode-muclp --caller-aut LTL2TGBA SRC
  .tslmt  issy --encode-muclp --tslmt --caller-aut LTL2TGBA SRC

issy is pinned at commit c59b2ac09 (2026-11-02), the first that prints its MuCLP encoding in a form
this tree reads without edits and lists fixpoint equations outermost first (the v3.0 release does
neither), with two printer patches applied in order: script/fetch/issy-qvar-sort.patch (c59b2ac09
prints a Boolean variable bound under nested quantifiers bare as a formula, which the reader rejects)
and script/fetch/issy-muclp-mod-toreal.patch (it stops at `mod`/`div` after printing part of the
encoding, and prints an integer term in a real context without the conversion this format needs);
each is to be dropped when issy fixes it upstream.  The pin (commit, patches, known binaries) is
script/fetch/issy.pin, the one place it is written, and --build reads its patch list from there.
`script/gen_issy_hes.py --build DIR` clones the pinned commit into DIR, applies the patches and builds it with stack (ISSY_STACK_ARGS adds options,
e.g. `--system-ghc --no-install-ghc`); link DIR/issy into the repository root.  issy's `--version`
prints only the major number, so the record below carries a hash of each tool's binary.
The other two tools are built from their public sources and linked into the root the same way:
rpgencode from github.com/phheim/rpglib at 2ddb0a8cf29c97943a5f0e8f51d68ad2103ac747 (`stack build` there; its
stack.yaml pins resolver lts-13.17 and folhs 2f8c10e8), and ltl2tgba from the Spot 2.12.2 release tarball (sha256
36130e536dc6a87fadc2c44b4ab2f6b417d5a4ff3cefd199cbe4ea51ba207724; `./configure --disable-python --disable-static`).
Without rpgencode a .rpg source falls back to issy, whose encoding is the same game in other text, so the corpus
differs from one made with rpgencode.  Builds of all three from these sources on a fresh host, with binaries whose
hashes differ from an earlier build's, gave every generated file byte for byte the same.

A source whose generation took up to an hour is not generated twice from the same inputs: each `generated` output is
stored in the local generation cache of script/gen_cache.py (set `issy-hes`; untracked, $COAR_GEN_CACHE, else
~/.cache/coar/gen_cache; COAR_GEN_CACHE=off turns it off), keyed by the source's content, each generator command
with its tools named by their binaries' sha256, and the post-processor's content, and a later run with the same key
copies it (`gen_cache: HIT issy-hes <key>` on stderr; the row's detail says "from the generation cache").  A timeout,
a refusal or a failure is not stored, so it is retried.

Every output then goes through script/issy_hes_postprocess.py, given the generator's exit status.
That pass writes the file unchanged and refuses -- writing nothing -- a partial output (issy
prints its encoding lazily and fails after printing part of it when its printer meets a function
it does not support, `mod` for one), a text that is not a complete equation list, a parity
encoding not listed highest colour first and a co-Buchi encoding in the order issy printed before
the pinned commit (both read, but mean another game than the source).  A file is kept only when
the post-processor writes it.

The record, OUT/STATUS.tsv, starts with a `# tools:` line (each tool's path and the first 16 hex
digits of its binary's sha256), then a `# issy:` line naming the issy that ran -- its binary's hash and
the commit and patches the build record beside the binary states (DIR/SOURCE, written by --build, or a
BUILD.txt that says `issy at commit <sha>`), `unknown` where there is none -- which
script/check_generated_corpus.sh compares with the pin, and has one line per source:

  source  family  generator  gen_status  outcome  expected  seconds  bytes  detail

where `outcome` is one of
  generated          OUT/<name>.hes exists
  refused-parity     the parity encoding lists a lower colour first (issy v3.0 always did)
  refused-cobuechi   a co-Buchi encoding in issy v3.0's order
  refused-truncated  the generator exited non-zero after writing part of an encoding
  refused-other      the post-processor refused for another reason (named in `detail`)
  gen-failed         the generator exited non-zero and wrote nothing
  gen-timeout        the generator ran past --timeout (killed, with its process group)
  gen-killed         the generator was killed by a signal from outside (a memory cap, typically)
  check-killed       the post-processor was killed by a signal from outside, or raised MemoryError under an
                     address-space cap (its parse of a very large output outgrew a memory cap); the output stays
                     under OUT/raw/ unchecked
  no-generator       a tool the source needs is not installed
`expected` is REAL (realizable: a correct MuVal answer is `valid`), UNREAL (`invalid`), `-` when
no artifact or paper annotates the source, and `disputed` when two of the annotations disagree
(script/issy_expected.txt holds the two artifacts' columns and, for sources no artifact annotates, the source paper's; --expected names another file in its columns, for the
sources of script/gen_sweap_hes.py, gen_temos_tslmt.py and gen_ltlt_issy.py).  `gen_status` is the generator's exit status (124 on a
timeout).  Raw generator outputs and their stderr are kept under OUT/raw/ for diagnosis.

Tools are looked up in the repository root first (the names are in .gitignore, linked in as the
solvers are) and then on PATH.  Run from the repository root:

  script/gen_issy_hes.py [--out DIR] [--jobs N] [--timeout SECONDS] [--only NAME ...] [--src DIR]
                         [--expected FILE]
  script/gen_issy_hes.py --build DIR

--src reads the sources from DIR instead of the submodule: the twelve `thesis-heim-*.issy` games of
Heim's thesis artifact (Zenodo 21706885), which the benchmark repository does not carry, are placed by
`script/fetch_benchmarks.sh heim-thesis` and generated with
`--src benchmarks/upstream/heim-thesis --out benchmarks/muCLP/issy-thesis`.
The tracked in-house hand encodings in benchmarks/Issy (each file's header states the paper it encodes and
every reading choice) are generated with `--src benchmarks/Issy --out benchmarks/muCLP/issy-inhouse`.

Nothing outside OUT is written.  An existing OUT/<name>.hes is regenerated, so re-running the script
gives the record of the run that wrote it.  Exit status 0 when every source has a record (whatever
its outcome), 2 on a usage error.
"""

import argparse
import concurrent.futures
import fcntl
import hashlib
import os
import re
import shutil
import signal
import subprocess
import sys
import time

SUBMODULE = 'benchmarks/upstream/infinite-state-reactive-synthesis-benchmarks/benchmarks'
ISSY_REPO = 'https://github.com/phheim/issy'
ISSY_PIN = 'script/fetch/issy.pin'
EXPECTED = 'script/issy_expected.txt'
POSTPROCESS = 'script/issy_hes_postprocess.py'
GEN_CACHE = 'script/gen_cache.py'
CACHE_SET = 'issy-hes'


def find_tool(name):
    local = os.path.join('.', name)
    if os.path.isfile(local) and os.access(local, os.X_OK):
        return os.path.abspath(local)
    return shutil.which(name)


def tool_hash(path):
    if not path:
        return 'absent'
    with open(path, 'rb') as f:
        return 'sha256:' + hashlib.sha256(f.read()).hexdigest()[:16]


def read_pin(path=ISSY_PIN):
    """The pinned commit and the patch paths of script/fetch/issy.pin (tab-separated `commit SHA`,
    `patch PATH HASH` lines; `#` comments)."""
    commit, patches = None, []
    with open(path, encoding='utf-8') as f:
        for line in f:
            cols = line.split('#', 1)[0].split()
            if cols[:1] == ['commit']:
                commit = cols[1]
            elif cols[:1] == ['patch']:
                patches.append(cols[1])
    return commit, patches


def issy_identity(path):
    """The `# issy:` record line: the binary's path and hash, and the commit and patch hashes stated by
    the build record beside the real binary (SOURCE as build_issy writes it, else BUILD.txt), each
    `unknown` when no record states it.  issy's --version prints only the major number."""
    if not path:
        return '# issy: absent'
    real = os.path.realpath(path)
    d = os.path.dirname(real)
    commit, patches, record = 'unknown', 'unknown', 'none'
    src, build = os.path.join(d, 'SOURCE'), os.path.join(d, 'BUILD.txt')
    if os.path.isfile(src):
        record = 'SOURCE'
        with open(src, encoding='utf-8') as f:
            lines = f.read().splitlines()
        first = lines[0].split() if lines else []
        if len(first) == 2:
            commit = first[1]
        ps = [l.split()[2].replace('sha256:', '') for l in lines if l.startswith('patch ') and len(l.split()) == 3]
        patches = ','.join(ps) if ps else 'none'
    elif os.path.isfile(build):
        record = 'BUILD.txt'
        with open(build, encoding='utf-8') as f:
            text = f.read()
        m = re.search(r'issy at commit ([0-9a-f]{40})', text)
        if m:
            commit = m.group(1)
        ps = re.findall(r'\.patch \(sha256 ([0-9a-f]{64})\)', text)
        if ps:
            patches = ','.join(h[:16] for h in ps)
    return (f'# issy: path={real} binary={tool_hash(real)} commit={commit} patches={patches} '
            f'record={record}')


def build_issy(d):
    """Clone the pinned issy into d, apply the pin's patches, build it with stack, copy the binary to d/issy."""
    if os.path.exists(d):
        print(f'gen_issy_hes: refusing: {d} exists', file=sys.stderr)
        return 2
    issy_commit, issy_patches = read_pin()
    patches = [os.path.abspath(p) for p in issy_patches]
    steps = [(['git', 'clone', '--quiet', ISSY_REPO, d], None),
             (['git', 'checkout', '--quiet', issy_commit], d)]
    steps += [(['patch', '-p1', '-i', p], d) for p in patches]
    steps += [(['stack', 'build'] + os.environ.get('ISSY_STACK_ARGS', '').split(), d)]
    for cmd, cwd in steps:
        if subprocess.run(cmd, cwd=cwd).returncode != 0:
            print(f'gen_issy_hes: --build failed at: {" ".join(cmd)}', file=sys.stderr)
            return 1
    root = subprocess.run(['stack', 'path', '--local-install-root'] + os.environ.get('ISSY_STACK_ARGS', '').split(),
                          cwd=d, capture_output=True, text=True).stdout.strip()
    shutil.copy2(os.path.join(root, 'bin', 'issy'), os.path.join(d, 'issy'))
    with open(os.path.join(d, 'SOURCE'), 'w', encoding='utf-8') as f:
        f.write(f'{ISSY_REPO} {issy_commit}\n')
        for p in issy_patches:
            f.write(f'patch {p} {tool_hash(p)}\n')
        f.write(f'binary {tool_hash(os.path.join(d, "issy"))}\n')
    print(f'gen_issy_hes: built {os.path.join(d, "issy")} (link it into the repository root as issy)')
    return 0


def read_expected(path):
    table = {}
    with open(path, encoding='utf-8') as f:
        for line in f:
            if line.startswith('#') or not line.strip():
                continue
            # source, then one label per column (two artifacts, then optionally the source paper's own table).
            # Only REAL, UNREAL and disputed are labels: the --expected files of the sweap, Temos and LTLt routes end
            # each line with a free-text column saying how the labels are known, and counting that text as a third
            # label made every annotated source of theirs read `disputed`.
            src, *cols = line.rstrip('\n').split('\t')
            labels = {v for v in cols if v in ('REAL', 'UNREAL', 'disputed')}
            table[src] = labels.pop() if len(labels) == 1 else ('disputed' if labels else '-')
    return table


def run(cmd, stdin_path, out_path, err_path, timeout):
    """Run cmd with stdout/stderr to files; kill its whole process group on a timeout.
    Returns (status, seconds), status 124 for a timeout as timeout(1) reports it."""
    t0 = time.monotonic()
    with open(out_path, 'wb') as out, open(err_path, 'wb') as err:
        stdin = open(stdin_path, 'rb') if stdin_path else subprocess.DEVNULL
        try:
            p = subprocess.Popen(cmd, stdin=stdin, stdout=out, stderr=err, start_new_session=True)
            try:
                status = p.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                p.wait()
                status = 124
        finally:
            if stdin_path:
                stdin.close()
    return status, time.monotonic() - t0


def classify_refusal(msg):
    if 'parity equations listed lower colour first' in msg:
        return 'refused-parity'
    if 'co-Buchi' in msg:
        return 'refused-cobuechi'
    if 'partial encoding' in msg:
        return 'refused-truncated'
    return 'refused-other'


def sha256_of(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def cache_inputs(path, attempts, tool_ids):
    """The inputs of one source's generation, for script/gen_cache.py: the source's content, each generator command
    with every tool named by its binary's sha256 and the source by its extension (never by a path, so the key does not
    depend on where the checkout or the tools are), and the post-processor's content.  Everything the output depends on
    and nothing else: the timeout and the job count only decide whether a generation finishes, and only a
    `generated` outcome is stored."""
    lines = ['format\tgen_issy_hes.py source 1',
             f'source\t{os.path.splitext(path)[1]}\t{sha256_of(path)}']
    for gen, cmd, stdin_path in attempts:
        words = [tool_ids.get(w, 'SRC' if w == path else w) for w in cmd]
        lines.append(f'attempt\t{gen}\t{" ".join(words)}\tstdin={"SRC" if stdin_path else "-"}')
    lines.append(f'postprocess\t{POSTPROCESS}\t{sha256_of(POSTPROCESS)}')
    return '\n'.join(lines) + '\n'


def cache_call(*args):
    """Run script/gen_cache.py with args; its exit status (2 when it cannot be run).  Its HIT/MISS/STORED line goes
    to stderr, which is the run's log."""
    if os.environ.get('COAR_GEN_CACHE') == 'off':
        return 1
    try:
        return subprocess.run([sys.executable, '-I', GEN_CACHE] + list(args)).returncode
    except OSError:
        return 2


def generate(src, tools, out_dir, timeout, src_dir=SUBMODULE, tool_ids=None):
    name, ext = os.path.splitext(src)
    path = os.path.join(src_dir, src)
    raw = os.path.join(out_dir, 'raw', name + '.raw.hes')
    err = os.path.join(out_dir, 'raw', name + '.err')
    final = os.path.join(out_dir, name + '.hes')
    if os.path.exists(final):
        os.unlink(final)
    issy, ltl2tgba, rpgencode = tools['issy'], tools['ltl2tgba'], tools['rpgencode']
    attempts = []
    if ext == '.rpg':
        if rpgencode:
            attempts.append(('rpgencode', [rpgencode, 'muclp'], path))
        if issy:
            attempts.append(('issy-rpg', [issy, '--quiet', '--encode-muclp', '--rpg', path], None))
    elif ext in ('.issy', '.tslmt') and issy and ltl2tgba:
        cmd = [issy, '--quiet', '--encode-muclp'] + (['--tslmt'] if ext == '.tslmt' else [])
        attempts.append(('issy', cmd + ['--caller-aut', ltl2tgba, path], None))
    if not attempts:
        return name, 'none', '-', 'no-generator', 0.0, 0, f'no tool for {ext}'
    # the generation cache: a source generated before from the same inputs is copied, with the row it had then
    inputs = os.path.join(out_dir, 'raw', name + '.cache_inputs.tsv')
    with open(inputs, 'w', encoding='utf-8') as f:
        f.write(cache_inputs(path, attempts, tool_ids or {}))
    hit = os.path.join(out_dir, 'raw', name + '.cache_hit')
    if os.path.isdir(hit):
        shutil.rmtree(hit)
    if cache_call('get', CACHE_SET, inputs, hit) == 0:
        with open(os.path.join(hit, 'row.tsv'), encoding='utf-8') as f:
            gen, status, secs, detail = f.read().rstrip('\n').split('\t')
        shutil.copyfile(os.path.join(hit, name + '.hes'), final)
        shutil.rmtree(hit)
        return (name, gen, int(status), 'generated', 0.0, os.path.getsize(final),
                f'from the generation cache (generated in {secs} s): {detail}')
    seconds = 0.0
    for gen, cmd, stdin_path in attempts:
        status, dt = run(cmd, stdin_path, raw, err, timeout)
        seconds += dt
        # rpgencode is tried first for .rpg; issy is the fallback only when rpgencode fails.
        if status == 0 or gen != 'rpgencode':
            break
    size = os.path.getsize(raw)
    if status == 124:
        return name, gen, status, 'gen-timeout', seconds, size, f'killed after {timeout} s'
    reason = ''
    if status != 0:
        # issy reports an unsupported construct as `issy: <message>` followed by a Haskell call
        # stack, so that line is the reason; otherwise the last line of stderr.
        with open(err, encoding='utf-8', errors='replace') as f:
            lines = [l.strip() for l in f.read().splitlines() if l.strip()]
        reason = next((l for l in lines if l.startswith('issy:')), lines[-1] if lines else '(no stderr)')
    if status < 0:
        # killed by a signal from outside, typically a memory cap around the run (SIGKILL)
        return name, gen, status, 'gen-killed', seconds, size, f'signal {-status}'
    if status != 0 and size == 0:
        return name, gen, status, 'gen-failed', seconds, size, reason
    pp = subprocess.run([sys.executable, '-I', POSTPROCESS, '--issy-status', str(status), '--report',
                         '-o', final, raw], capture_output=True, text=True)
    msg = ' '.join(pp.stderr.split())
    msg = msg.split(raw + ': ', 1)[-1]
    if pp.returncode == 0:
        store = os.path.join(out_dir, 'raw', name + '.cache_store')
        if os.path.isdir(store):
            shutil.rmtree(store)
        os.makedirs(store)
        shutil.copyfile(final, os.path.join(store, name + '.hes'))
        with open(os.path.join(store, 'row.tsv'), 'w', encoding='utf-8') as f:
            f.write(f'{gen}\t{status}\t{seconds:.1f}\t{msg}\n')
        cache_call('put', CACHE_SET, inputs, store, '--note', f'script/gen_issy_hes.py {src}')
        shutil.rmtree(store)
        return name, gen, status, 'generated', seconds, os.path.getsize(final), msg
    if pp.returncode < 0:
        # the check itself was killed (a memory cap around the run, typically on an output of tens of MB):
        # nothing is known against the file, so it is not reported as a refusal
        return name, gen, status, 'check-killed', seconds, size, f'post-processor killed by signal {-pp.returncode}'
    if pp.stderr.rstrip().endswith('MemoryError'):
        # the same under an address-space cap (prlimit --as): the parse's allocation fails and Python exits 1 with a
        # MemoryError traceback instead of being killed; a 36 MB output needs more than 5 GB of address space
        return name, gen, status, 'check-killed', seconds, size, 'post-processor ran out of memory (MemoryError)'
    return name, gen, status, classify_refusal(msg), seconds, size, msg + (f' ({reason})' if reason else '')


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--out', default='benchmarks/muCLP/issy')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--timeout', type=float, default=1800.0,
                    help='seconds per generator call (a .tslmt source can take over ten minutes)')
    ap.add_argument('--only', nargs='*', help='source file names (with extension) to generate')
    ap.add_argument('--src', default=SUBMODULE,
                    help='directory of the sources (default: the submodule; the thesis-only sources '
                         'that script/fetch_benchmarks.sh heim-thesis places are another)')
    ap.add_argument('--expected', default=EXPECTED,
                    help='label file in script/issy_expected.txt\'s columns (default that file; the corpora '
                         'translated from other sources keep theirs beside it, e.g. script/sweap_expected.txt)')
    ap.add_argument('--build', metavar='DIR', help='build the pinned, patched issy in DIR and stop')
    a = ap.parse_args(argv)
    if a.build:
        return build_issy(a.build)
    if not os.path.isdir(a.src):
        hint = (f'git submodule update --init {os.path.dirname(SUBMODULE)}' if a.src == SUBMODULE
                else 'fetch it first (script/fetch_benchmarks.sh)')
        print(f'gen_issy_hes: {a.src} is missing: {hint}', file=sys.stderr)
        return 2
    tools = {t: find_tool(t) for t in ('issy', 'ltl2tgba', 'rpgencode')}
    for t, p in tools.items():
        print(f'gen_issy_hes: {t} = {p or "(absent)"} {tool_hash(p)}', file=sys.stderr)
    tools_line = '# tools: ' + ' '.join(f'{t}={p or "absent"} {tool_hash(p)}' for t, p in tools.items())
    tool_ids = {p: f'{t}@sha256:{sha256_of(p)}' for t, p in tools.items() if p}
    expected = read_expected(a.expected)
    sources = sorted(f for f in os.listdir(a.src) if f.endswith(('.rpg', '.issy', '.tslmt')))
    if a.only:
        missing = sorted(set(a.only) - set(sources))
        if missing:
            print(f'gen_issy_hes: not sources: {" ".join(missing)}', file=sys.stderr)
            return 2
        sources = [s for s in sources if s in a.only]
    os.makedirs(os.path.join(a.out, 'raw'), exist_ok=True)
    rows = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futs = {ex.submit(generate, s, tools, a.out, a.timeout, a.src, tool_ids): s for s in sources}
        for fut in concurrent.futures.as_completed(futs):
            src = futs[fut]
            name, gen, status, outcome, secs, size, detail = fut.result()
            rows[src] = (src, src.split('-', 1)[0], gen, str(status), outcome, expected.get(src, '-'),
                         f'{secs:.1f}', str(size), detail)
            print(f'gen_issy_hes: {src}\t{outcome}', file=sys.stderr, flush=True)
    status_path = os.path.join(a.out, 'STATUS.tsv')
    issy_lines = [issy_identity(tools['issy'])]
    # Several --only runs may write one OUT at once (a driver that caps each source's run separately): the
    # read-merge-write of STATUS.tsv holds an exclusive lock, so no run's rows are lost to another's rewrite.
    lock = open(status_path + '.lock', 'w')
    fcntl.flock(lock, fcntl.LOCK_EX)
    if a.only and os.path.exists(status_path):
        with open(status_path, encoding='utf-8') as f:
            for line in f:
                # rows kept from an earlier run keep the issy that made them: a corpus with two
                # issy lines is a mixture, and the corpus check refuses it unless both are pinned
                if line.startswith('# issy:') and line.rstrip('\n') not in issy_lines:
                    issy_lines.append(line.rstrip('\n'))
                if not line.startswith('#'):
                    cols = line.rstrip('\n').split('\t')
                    rows.setdefault(cols[0], tuple(cols))
    tmp = f'{status_path}.{os.getpid()}.tmp'
    with open(tmp, 'w', encoding='utf-8') as f:
        f.write(tools_line + '\n')
        for line in issy_lines:
            f.write(line + '\n')
        f.write('# source\tfamily\tgenerator\tgen_status\toutcome\texpected\tseconds\tbytes\tdetail\n')
        for src in sorted(rows):
            f.write('\t'.join(rows[src]) + '\n')
    os.replace(tmp, status_path)
    lock.close()
    counts = {}
    for r in rows.values():
        counts[r[4]] = counts.get(r[4], 0) + 1
    print('gen_issy_hes: ' + ', '.join(f'{k} {v}' for k, v in sorted(counts.items())) + f', total {len(rows)}')
    print('DONE')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
