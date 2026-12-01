#!/usr/bin/env python3
"""A local, untracked cache of generated benchmark sets, keyed by everything the generation read.

A generated set (a converter's, a printer's or a generator's output) is written by a script from inputs that are
pinned: tracked sources, source corpora pinned by a manifest or a commit, the generator scripts, and a binary.  Some
generations take hours (one issy-route source took close to an hour; a converter took four hours under an old Python),
so a regeneration whose inputs have not changed copies the earlier output instead of running again.  Nothing here is
tracked: the cache lives outside the repository, one per machine.

  gen_cache.py root                          print the cache root (an empty line when the cache is off)
  gen_cache.py key INPUTS                    print the key of an inputs file (its sha256)
  gen_cache.py get SET INPUTS DEST           copy the cached tree of INPUTS into DEST (which must be absent or empty)
  gen_cache.py put SET INPUTS SRC [--note N] [--replace]
                                             store SRC's tree under INPUTS' key (a no-op when that key is present,
                                             unless --replace: then the new entry takes the old one's place)
  gen_cache.py list [SET]                    one line per entry: set, key, files, bytes, created

INPUTS is a text file the caller writes: one line per input, `kind<TAB>name<TAB>content hash` (any text; the key is
the sha256 of the whole file, so two callers agree on a key exactly when they write the same text).  What goes into
it is the caller's contract: every input whose change can change the output, and nothing that does not.

The root is $COAR_GEN_CACHE when set, else ${XDG_CACHE_HOME:-~/.cache}/coar/gen_cache; COAR_GEN_CACHE=off turns
the cache off (get misses, put does nothing).  Layout: ROOT/SET/KEY/ holds inputs.tsv (the inputs file, verbatim),
MANIFEST.tsv (relative path, sha256 and size of every file stored), META (date, host, note) and files/ (the tree).

Guarantees: an entry is filled under a temporary name and renamed into place, so a reader sees a whole entry or none,
and two writers of one key leave one entry.  `get` refuses an entry whose inputs.tsv does not hash to its key or
whose files do not match its MANIFEST.tsv (a damaged entry is a miss, reported), and copies into DEST only after the
check.  `put --replace` is for a caller that refused a hit on a check of its own (a manifest edited since the entry
was stored, which the key does not cover) and has generated the set afresh: the old entry is renamed aside before the
new one is renamed in, and removed after, so a reader still sees a whole entry or none.  Symbolic links in SRC are
stored as the files they point to.  `get` prints `gen_cache: HIT SET KEY` or
`gen_cache: MISS SET KEY` on stderr; exit 0 for a hit, 1 for a miss, 2 for a usage error.
"""
import datetime
import hashlib
import os
import shutil
import socket
import sys
import tempfile


def root():
    r = os.environ.get('COAR_GEN_CACHE')
    if r == 'off':
        return None
    if r:
        return os.path.expanduser(r)
    base = os.environ.get('XDG_CACHE_HOME') or os.path.join(os.path.expanduser('~'), '.cache')
    return os.path.join(base, 'coar', 'gen_cache')


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def tree_files(top):
    """Relative paths of the regular files under top (following links), sorted."""
    out = []
    for d, dirs, files in os.walk(top, followlinks=True):
        dirs.sort()
        for f in files:
            p = os.path.join(d, f)
            if os.path.isfile(p):
                out.append(os.path.relpath(p, top))
    return sorted(out)


def check_set(name):
    if not name or name.startswith('.') or '/' in name:
        sys.exit(f'gen_cache: bad set name {name!r}')
    return name


def entry_ok(e, key):
    """None when the entry at e is whole and matches key, else the reason."""
    try:
        if sha256_file(os.path.join(e, 'inputs.tsv')) != key:
            return 'inputs.tsv does not hash to the key'
        listed = {}
        with open(os.path.join(e, 'MANIFEST.tsv'), encoding='utf-8') as f:
            for line in f:
                if line.startswith('#') or not line.strip():
                    continue
                path, digest, size = line.rstrip('\n').split('\t')
                listed[path] = (digest, int(size))
        files = os.path.join(e, 'files')
        have = tree_files(files)
        if sorted(listed) != have:
            return 'files/ differs from MANIFEST.tsv in its file list'
        for p in have:
            full = os.path.join(files, p)
            if os.path.getsize(full) != listed[p][1] or sha256_file(full) != listed[p][0]:
                return f'{p} differs from MANIFEST.tsv'
    except (OSError, ValueError) as exn:
        return f'unreadable ({exn})'
    return None


def cmd_get(name, inputs, dest):
    r = root()
    key = sha256_file(inputs)
    e = os.path.join(r, name, key) if r else None
    if not e or not os.path.isdir(e):
        print(f'gen_cache: MISS {name} {key}', file=sys.stderr)
        return 1
    bad = entry_ok(e, key)
    if bad:
        print(f'gen_cache: MISS {name} {key} (entry at {e} refused: {bad})', file=sys.stderr)
        return 1
    if os.path.isdir(dest) and os.listdir(dest):
        print(f'gen_cache: {dest} is not empty', file=sys.stderr)
        return 2
    src = os.path.join(e, 'files')
    os.makedirs(dest, exist_ok=True)
    for p in tree_files(src):
        os.makedirs(os.path.dirname(os.path.join(dest, p)) or dest, exist_ok=True)
        shutil.copyfile(os.path.join(src, p), os.path.join(dest, p))
    print(f'gen_cache: HIT {name} {key} ({len(tree_files(src))} files from {e})', file=sys.stderr)
    return 0


def cmd_put(name, inputs, src, note, replace=False):
    r = root()
    if not r:
        return 0
    key = sha256_file(inputs)
    d = os.path.join(r, name)
    e = os.path.join(d, key)
    if os.path.isdir(e) and not replace:
        print(f'gen_cache: {name} {key} already present', file=sys.stderr)
        return 0
    if not os.path.isdir(src):
        print(f'gen_cache: no directory {src}', file=sys.stderr)
        return 2
    os.makedirs(d, exist_ok=True)
    tmp = tempfile.mkdtemp(prefix='.tmp.', dir=d)
    try:
        shutil.copyfile(inputs, os.path.join(tmp, 'inputs.tsv'))
        rows = []
        for p in tree_files(src):
            t = os.path.join(tmp, 'files', p)
            os.makedirs(os.path.dirname(t), exist_ok=True)
            shutil.copyfile(os.path.join(src, p), t)
            rows.append(f'{p}\t{sha256_file(t)}\t{os.path.getsize(t)}\n')
        with open(os.path.join(tmp, 'MANIFEST.tsv'), 'w', encoding='utf-8') as f:
            f.write('# path\tsha256\tbytes\n')
            f.writelines(rows)
        with open(os.path.join(tmp, 'META'), 'w', encoding='utf-8') as f:
            f.write(f'created\t{datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}\n')
            f.write(f'host\t{socket.gethostname()}\n')
            f.write(f'note\t{note}\n')
        os.chmod(tmp, 0o755)
        if replace and os.path.isdir(e):
            old = tempfile.mkdtemp(prefix='.old.', dir=d)
            os.rename(e, os.path.join(old, 'entry'))
            try:
                os.rename(tmp, e)
            finally:
                shutil.rmtree(old, ignore_errors=True)
            print(f'gen_cache: REPLACED {name} {key} ({len(rows)} files in {e})', file=sys.stderr)
            return 0
        try:
            os.rename(tmp, e)
        except OSError:
            # another writer filled the key first: its entry stands
            if not os.path.isdir(e):
                raise
            shutil.rmtree(tmp, ignore_errors=True)
            return 0
    except BaseException:
        shutil.rmtree(tmp, ignore_errors=True)
        raise
    print(f'gen_cache: STORED {name} {key} ({len(rows)} files in {e})', file=sys.stderr)
    return 0


def cmd_list(name):
    r = root()
    if not r or not os.path.isdir(r):
        return 0
    for s in sorted(os.listdir(r)) if not name else [name]:
        sd = os.path.join(r, s)
        if s.startswith('.') or not os.path.isdir(sd):
            continue
        for k in sorted(os.listdir(sd)):
            e = os.path.join(sd, k)
            if k.startswith('.'):
                continue
            n = b = 0
            try:
                with open(os.path.join(e, 'MANIFEST.tsv'), encoding='utf-8') as f:
                    for line in f:
                        if not line.startswith('#') and line.strip():
                            n += 1
                            b += int(line.rstrip('\n').split('\t')[2])
                with open(os.path.join(e, 'META'), encoding='utf-8') as f:
                    created = dict(l.rstrip('\n').split('\t', 1) for l in f if '\t' in l).get('created', '-')
            except (OSError, ValueError, IndexError):
                created = 'unreadable'
            print(f'{s}\t{k}\t{n}\t{b}\t{created}')
    return 0


def main(argv):
    if not argv:
        print(__doc__, file=sys.stderr)
        return 2
    c, args = argv[0], argv[1:]
    if c == 'root' and not args:
        print(root() or '')
        return 0
    if c == 'key' and len(args) == 1:
        print(sha256_file(args[0]))
        return 0
    if c == 'get' and len(args) == 3:
        return cmd_get(check_set(args[0]), args[1], args[2])
    if c == 'put' and len(args) >= 3:
        note, replace, rest = '', False, args[3:]
        while rest:
            if rest[0] == '--note' and len(rest) >= 2:
                note, rest = rest[1], rest[2:]
            elif rest[0] == '--replace':
                replace, rest = True, rest[1:]
            else:
                print(__doc__, file=sys.stderr)
                return 2
        return cmd_put(check_set(args[0]), args[1], args[2], note, replace)
    if c == 'list' and len(args) <= 1:
        return cmd_list(check_set(args[0]) if args else None)
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
