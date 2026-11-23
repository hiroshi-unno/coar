#!/usr/bin/env python3
"""Print the file list of an experiment over several corpus directories, duplicates left out.

  script/dedup_corpus_list.py [--map FILE]... [--keep-reencoded] [--ext .hes] DIR...
  script/dedup_corpus_list.py [--map FILE]... --check [DIR...]
  script/dedup_corpus_list.py --self-test

The corpora are ingested whole, duplicates included, and duplicate maps say which file repeats which: each lane
keeps one, script/fetch/<name>_dups.tsv (`file <TAB> duplicate_of <TAB> how_decided`, paths from the repository root,
`#` comments, an optional header row), and by default every such file is read, so a corpus added later with its own
map is covered without restating its rows.  The list is every file with the extension directly in each DIR, minus each file
that the map makes a duplicate of a file also in the list, directly or through a chain of rows (a duplicate of a
duplicate).  So the outcome depends on the set of directories asked for: a file whose original is not in the set is
kept, and of a group of duplicates exactly the file(s) with no row towards another listed file stay.
how_decided starts with a class: equal files or copies (`byte-identical`, `same source`, `same contract` -- a Lustre
contract equal once comments are deleted, or one whose generated query is identical) or the same game in another
encoding (`same game re-encoded`, `same as another corpus`).  --keep-reencoded ignores the rows of the second class and
so leaves out only equal files and copies.

The list goes to stdout, one path per line; per directory `files, left out, kept` goes to stderr.
--check refuses a map with a cycle or a malformed row and, given DIRs, reports pairs of byte-identical files in
them that no chain of rows relates (the map may be missing a row).  Exit 0, 1 when --check finds a problem, 2 on a usage
error.  Run from the repository root.
"""

import argparse
import glob
import hashlib
import os
import sys

MAPS = 'script/fetch/*_dups.tsv'
COPIES = ('byte-identical', 'same source', 'same contract')
REENCODED = ('same game re-encoded', 'same as another corpus')


def read_map(paths, keep_reencoded):
    edges, bad = {}, []
    for path in paths:
        with open(path, encoding='utf-8') as f:
            for k, line in enumerate(f, 1):
                if line.startswith('#') or not line.strip():
                    continue
                cols = line.rstrip('\n').split('\t')
                if cols == ['file', 'duplicate_of', 'how_decided']:
                    continue
                if len(cols) != 3 or not cols[2].startswith(COPIES + REENCODED) or cols[0] == cols[1]:
                    bad.append(f'{path}:{k}: malformed row')
                    continue
                if keep_reencoded and cols[2].startswith(REENCODED):
                    continue
                edges.setdefault(os.path.normpath(cols[0]), set()).add(os.path.normpath(cols[1]))
    return edges, bad


def find_cycle(edges):
    state = {}
    for start in edges:
        stack = [(start, iter(edges.get(start, ())))]
        if state.get(start):
            continue
        state[start] = 1
        while stack:
            node, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                state[node] = 2
                stack.pop()
            elif state.get(nxt) == 1:
                return [n for n, _ in stack] + [nxt]
            elif not state.get(nxt):
                state[nxt] = 1
                stack.append((nxt, iter(edges.get(nxt, ()))))
    return None


def listed(dirs, ext):
    out = {}
    for d in dirs:
        d = os.path.normpath(d)
        if not os.path.isdir(d):
            print(f'dedup_corpus_list: {d} is not a directory', file=sys.stderr)
            sys.exit(2)
        out[d] = sorted(os.path.join(d, f) for f in os.listdir(d)
                        if f.endswith(ext) and os.path.isfile(os.path.join(d, f)))
    return out


def reaches(f, edges, chosen, memo):
    """Whether a chain of rows leads from f to a file in chosen."""
    if f in memo:
        return memo[f]
    memo[f] = False
    r = any(d in chosen or reaches(d, edges, chosen, memo) for d in edges.get(f, ()))
    memo[f] = r
    return r


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('dirs', nargs='*')
    ap.add_argument('--map', action='append', help=f'a duplicate map, repeatable (default every {MAPS})')
    ap.add_argument('--keep-reencoded', action='store_true')
    ap.add_argument('--ext', default='.hes')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--self-test', action='store_true')
    a = ap.parse_args(argv)
    if a.self_test:
        return self_test()
    maps = a.map or sorted(glob.glob(MAPS))
    edges, bad = read_map(maps, a.keep_reencoded)
    cyc = find_cycle(edges)
    if a.check:
        problems = list(bad) + ([f'cycle: {" -> ".join(cyc)}'] if cyc else [])
        if a.dirs:
            groups = {}
            for d, fs in listed(a.dirs, a.ext).items():
                for f in fs:
                    with open(f, 'rb') as fh:
                        groups.setdefault(hashlib.sha256(fh.read()).hexdigest(), []).append(f)
            # two files are related when rows connect them in either direction, through any chain (both
            # rows of a pair of copies may point at a third file)
            root = {}

            def find(x):
                while root.get(x, x) != x:
                    x = root[x]
                return x
            for x, ds in edges.items():
                for y in ds:
                    root[find(x)] = find(y)
            related = lambda x, y: find(x) == find(y)
            for g in groups.values():
                for i, x in enumerate(g):
                    for y in g[i + 1:]:
                        if not related(x, y):
                            problems.append(f'byte-identical, no row: {x} {y}')
        for p in problems:
            print(p)
        print(f'dedup_corpus_list: {len(maps)} maps, {len(edges)} files with rows; {len(problems)} problems')
        return 1 if problems else 0
    if bad or cyc:
        for p in bad + ([f'cycle: {" -> ".join(cyc)}'] if cyc else []):
            print(f'dedup_corpus_list: {p}', file=sys.stderr)
        return 1
    if not a.dirs:
        ap.print_usage(sys.stderr)
        return 2
    per_dir = listed(a.dirs, a.ext)
    chosen = {f for fs in per_dir.values() for f in fs}
    memo = {}
    total = 0
    for d, fs in per_dir.items():
        kept = [f for f in fs if not reaches(f, edges, chosen, memo)]
        total += len(kept)
        print(f'dedup_corpus_list: {d}: {len(fs)} files, {len(fs) - len(kept)} left out, {len(kept)} kept',
              file=sys.stderr)
        for f in kept:
            print(f)
    print(f'dedup_corpus_list: {len(chosen)} files, {total} kept', file=sys.stderr)
    return 0


def self_test():
    import contextlib
    import io
    import tempfile
    fails = 0
    with tempfile.TemporaryDirectory() as t:
        os.makedirs(f'{t}/A')
        os.makedirs(f'{t}/B')
        for f, body in (('A/a', '1'), ('A/c', '2'), ('A/e', '3'), ('B/b', '1'), ('B/d', '4'), ('B/f', '5'),
                        ('B/g', '6'), ('B/h', '7'), ('B/i', '7')):
            with open(f'{t}/{f}.hes', 'w') as fh:
                fh.write(body)
        rows = [('B/b', 'A/a', 'byte-identical: x'), ('B/d', 'A/c', 'same game re-encoded: x'),
                ('A/e', 'B/f', 'same source: x'), ('B/f', 'B/g', 'same game re-encoded: x')]
        with open(f'{t}/map', 'w') as fh:
            fh.write('# c\n' + ''.join(f'{t}/{x}.hes\t{t}/{y}.hes\t{h}\n' for x, y, h in rows))
        with open(f'{t}/cyc', 'w') as fh:
            fh.write(f'{t}/A/a.hes\t{t}/B/b.hes\tbyte-identical: x\n{t}/B/b.hes\t{t}/A/a.hes\tbyte-identical: x\n')

        def run(*args):
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = main(list(args))
            return rc, sorted(os.path.relpath(l, t)[:-4] for l in out.getvalue().split() if l.startswith(t))
        cases = [
            ('both dirs: b, d, e, f left out (e through f to g)', run('--map', f'{t}/map', f'{t}/A', f'{t}/B'),
             (0, ['A/a', 'A/c', 'B/g', 'B/h', 'B/i'])),
            ('one dir: nothing it holds has its original in it', run('--map', f'{t}/map', f'{t}/A'),
             (0, ['A/a', 'A/c', 'A/e'])),
            ('--keep-reencoded keeps d and f; e is still a copy of f',
             run('--map', f'{t}/map', '--keep-reencoded', f'{t}/A', f'{t}/B'),
             (0, ['A/a', 'A/c', 'B/d', 'B/f', 'B/g', 'B/h', 'B/i'])),
            ('a cycle is refused', run('--map', f'{t}/cyc', f'{t}/A', f'{t}/B'), (1, [])),
        ]
        rc, _ = run('--map', f'{t}/map', '--check', f'{t}/A', f'{t}/B')
        cases.append(('--check finds the byte-identical pair h, i with no row', (rc, []), (1, [])))
        for name, got, want in cases:
            ok = got == want
            fails += not ok
            print(f'{"ok  " if ok else "FAIL"} {name}' + ('' if ok else f': got {got}, wanted {want}'))
    print(f'dedup_corpus_list: self-test {5 - fails} ok, {fails} failed')
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
