#!/usr/bin/env python3
"""config_routes.py CONFIG.json [--all] [--covered KIND[:ENTRY]|default:FIELD,...]: the routes by which a run reaches a config file -- every
`-p` problem kind, with the solver entry config it is run under, whose run loads CONFIG.

A change to a shared config (pcsat.json is the usual one) changes every run that loads it, and a census taken before
such a change is only as wide as the routes it ran.  On 2026-11-15 a step-preimage flip in config/solver/pcsat.json was
measured on RCaml programs, CHCMax inputs, the QFL rows that read pcsat.json and the relational .clp files run as
`-p pcsp`; `-p ltsrel` also loads pcsat.json (it is main.ml's default config for that kind), nobody ran it, and a
relational transition system the flip loses was found a day later.  This script lists the routes so that a census
can say which it ran and which it did not.

A run loads CONFIG when its entry config (the `-c` file, or main.ml's default for its `-p`) reaches CONFIG through
  1. a config file that names CONFIG's path (`["Filename", "./config/..."]`, or a plain path string), transitively;
  2. a code default in lib/ (`[@default ... "./config/..."]`, e.g. RCaml's `solver`, OptPCSat's `opt_check_solver`,
     QFL's `adm_solver`): every config of that record type that leaves the field out loads the file without naming
     it.  The record type is recognised by the config's top-level tag equal to the module directory, as
     script/config_reach.sh does: an upper bound, since one directory can hold several record types; a field whose
     directory tags no config is printed UNRESOLVED;
  3. a path string in lib/ outside a default (code that loads a fixed config whatever `-c` says): printed CODE, kind
     unknown.
Routes are taken from main.ml's `default_config_file` (the default per `-p`) and from every in-tree command line that
gives both `-c` and `-p` (script/, test/, README.md; script/bench_runs.txt's options column).  A solver entry config
that reaches CONFIG and appears on no such line is printed ENTRY-ONLY: reachable by a hand-given `-c`, kind not known
here; those reached through a code default are counted, and --all lists them.

--covered names what a census ran, as `-p` aliases (`ltsrel`) or alias:entry pairs (`pcsp:config/solver/pcsat.json`);
`default:FIELD` covers every route through that code default (say why in the census: run, or the field's path
unreachable there); every route not covered is then printed NOT-COVERED and the exit status is 3.

Run from the repository root.  Exit 0 listed (and everything covered), 3 a route not covered, 2 usage.
No solver runs."""
import collections, os, re, sys

CFG_PATH = re.compile(r'"(?:\./)?(config/[^"\s]+\.json)"')


def norm(p):
    return os.path.normpath(p[2:] if p.startswith('./') else p)


def config_files():
    for d, _, fs in os.walk('config'):
        for f in fs:
            if f.endswith('.json'):
                yield os.path.join(d, f)


def kind_table():
    """constructor key (e.g. 'PLTSRel', or a constructor with its Boolean argument) -> canonical alias, and alias -> canonical alias"""
    src = open('lib/problemKind.ml').read()
    start = src.index('let table')
    canon, alias = {}, {}
    for m in re.finditer(r'\(\s*(P\w+)(?:\s+(true|false))?\s*,\s*"[^"]*"\s*,\s*\[([^\]]*)\]', src[start:], re.S):
        names = re.findall(r'"([^"]+)"', m.group(3))
        if not names:
            continue
        key = m.group(1) + (' ' + m.group(2) if m.group(2) else '')
        canon[key] = names[0]
        for n in names:
            alias[n.lower()] = names[0]
    return canon, alias


def default_routes(canon):
    """[(kind, entry config)] from main.ml's default_config_file"""
    src = open('main.ml').read()
    paths = {m.group(1): norm(m.group(2)) for m in re.finditer(r'let\s+(\w+)\s*=\s*"(\./config/[^"]+\.json)"', src)}
    m = re.search(r'let default_config_file = function\n(.*?)\n\n', src, re.S)
    if not m:
        sys.exit('config_routes: main.ml has no `let default_config_file = function` (update this script)')
    out, named = [], set()
    arms = re.split(r'\n\s*\|', '\n' + m.group(1))
    for arm in arms:
        if '->' not in arm:
            continue
        pats, var = arm.split('->', 1)
        var = var.strip()
        if var not in paths:
            sys.exit('config_routes: main.ml default arm names %r, not a config path binding' % var)
        for pat in pats.split('|'):
            pat = pat.strip()
            if pat == '_':
                for key, k in canon.items():
                    if key not in named:
                        out.append((k, paths[var]))
                continue
            head = pat.split()[0]
            for key, k in canon.items():
                if key == pat or (key.split()[0] == head and (pat.endswith('_') or len(pat.split()) == 1)):
                    named.add(key)
                    out.append((k, paths[var]))
    return out


CL_C = re.compile(r'(?:^|\s)(?:-c|--config)[ =]+"?((?:\./)?config/[^\s"\']+\.json)')
CL_P = re.compile(r'(?:^|\s)(?:-p|--problem)[ =]+"?([A-Za-z][\w-]*)')


def cmdline_routes(alias):
    """[(kind, entry, source)] from in-tree command lines giving both -c and -p"""
    out = []
    roots = ['script', 'test', 'README.md']
    for r in roots:
        files = [r] if os.path.isfile(r) else [os.path.join(d, f) for d, _, fs in os.walk(r) for f in fs]
        for f in files:
            if not f.endswith(('.sh', '.txt', '.py', '.md', '.tsv', '.ml', '.json')) or f.endswith('config_routes.py'):
                continue
            try:
                lines = open(f, errors='replace').read().split('\n')
            except OSError:
                continue
            for i, line in enumerate(lines, 1):
                cs, ps = CL_C.findall(line), CL_P.findall(line)
                if not cs or not ps:
                    continue
                for c in cs:
                    for p in ps:
                        k = alias.get(p.lower())
                        if k:
                            out.append((k, norm(c), '%s:%d' % (f, i)))
    return out


def loaders_of(target):
    """{config file: via} for every config file that loads target, where via is 'config' when the chain of loads is
    config-file references only and 'default:<field>' when it passes through a code default (the first such field on
    a shortest chain); plus the code-default and code-path notes"""
    files = sorted(config_files())
    text = {p: open(p, errors='replace').read() for p in files}
    refs = collections.defaultdict(set)  # loaded -> loaders
    for p, t in text.items():
        for m in CFG_PATH.findall(t):
            refs[norm(m)].add(p)
    tag = {}
    for p, t in text.items():
        m = re.match(r'\s*\[\s*"(\w+)"', t)
        if m:
            tag[p] = m.group(1)
    defaults = collections.defaultdict(list)  # path -> [(field, module dir, file:line, lazy)]
    code = collections.defaultdict(list)      # path -> [file:line]
    for d, _, fs in os.walk('lib'):
        for f in fs:
            if not f.endswith('.ml'):
                continue
            fp = os.path.join(d, f)
            lines = open(fp, errors='replace').read().split('\n')
            for i, line in enumerate(lines):
                for m in CFG_PATH.findall(line):
                    window = lines[max(0, i - 3):i + 1]
                    if any('[@default' in w for w in window):
                        field, lazy = None, False
                        for w in window:
                            fm = re.match(r'\s*(?:mutable\s+)?([a-z_][\w\']*)\s*:\s*(\S*)', w)
                            if fm:
                                field, lazy = fm.group(1), fm.group(2).startswith('string')
                        defaults[norm(m)].append((field, os.path.basename(d), '%s:%d' % (fp, i + 1), lazy))
                    else:
                        code[norm(m)].append('%s:%d' % (fp, i + 1))
    via, notes, codes = {norm(target): 'config'}, [], []
    queue = collections.deque([norm(target)])
    # breadth first, config references before code defaults, so 'config' wins wherever a chain without defaults exists
    pending = []
    while queue or pending:
        if not queue:
            queue.extend(pending)
            pending = []
            continue
        x = queue.popleft()
        for y in refs.get(x, ()):
            if y not in via:
                via[y] = via[x]
                queue.append(y)
        for field, mod, where, lazy in defaults.get(x, ()):
            tagged = [p for p in files if tag.get(p) == mod]
            kind = 'a string read where the code reads the field' if lazy else 'a config loaded with the record'
            if not tagged or not field:
                notes.append('UNRESOLVED\t%s: default of field %s (%s; %s) names %s; its record type tags no config '
                             'file -- check by hand which configs leave it out' % (where, field, mod, kind, x))
                continue
            inh = [p for p in tagged if '"%s"' % field not in text[p]]
            notes.append('DEFAULT\t%s: field %s of %s (%s) names %s; %d of %d configs tagged "%s" leave it out (upper '
                         'bound)' % (where, field, mod, kind, x, len(inh), len(tagged), mod))
            label = via[x] if via[x] != 'config' else 'default:%s' % field
            for y in inh:
                if y not in via:
                    via[y] = label
                    pending.append(y)
        for where in code.get(x, ()):
            codes.append('CODE\t%s names %s whatever -c says (kind unknown here)' % (where, x))
    return via, notes, codes


def main(argv):
    covered = None
    args = []
    i = 0
    while i < len(argv):
        if argv[i] == '--covered' and i + 1 < len(argv):
            covered = [c for c in argv[i + 1].split(',') if c]
            i += 2
        elif argv[i] == '--all':
            i += 1
        elif argv[i].startswith('--covered='):
            covered = [c for c in argv[i].split('=', 1)[1].split(',') if c]
            i += 1
        else:
            args.append(argv[i])
            i += 1
    if len(args) != 1 or not os.path.isfile(args[0]):
        sys.exit(__doc__)
    if not os.path.isfile('main.ml'):
        sys.exit('config_routes: run from the repository root')
    target = norm(args[0])
    canon, alias = kind_table()
    via, notes, codes = loaders_of(target)
    reach = set(via)
    direct = {p for p in reach if via[p] == 'config'}
    print('== %s is loaded by %d config files (%d solver entry configs); through config files alone by %d (%d entry)'
          % (target, len(reach), sum(p.startswith('config/solver/') for p in reach), len(direct),
             sum(p.startswith('config/solver/') for p in direct)))
    for n in notes + codes:
        print(n)
    routes = collections.OrderedDict()  # (kind, entry) -> [source]
    for k, e in default_routes(canon):
        if e in reach:
            routes.setdefault((k, e), []).append('main.ml default_config_file')
    for k, e, src in cmdline_routes(alias):
        if e in reach:
            routes.setdefault((k, e), []).append(src)
    entries_with_route = {e for _, e in routes}
    print('== routes: -p kind, entry config, how the entry reaches it (config = by config files; default:F = through '
          'the code default of field F, so only runs that take F\'s path read it), where the command line is: %d'
          % len(routes))
    order = lambda ke: (via[ke[1]] != 'config', via[ke[1]], ke)
    for (k, e) in sorted(routes, key=order):
        srcs = routes[(k, e)]
        more = ' (+%d more)' % (len(srcs) - 3) if len(srcs) > 3 else ''
        print('ROUTE\t%s\t%s\t%s\t%s%s' % (k, e, via[e], ', '.join(srcs[:3]), more))
    lone = sorted(p for p in reach if p.startswith('config/solver/') and p not in entries_with_route)
    print('== solver entry configs reaching it with no in-tree command line: %d' % len(lone))
    full = '--all' in sys.argv
    for p in lone:
        if full or via[p] == 'config':
            print('ENTRY-ONLY\t%s\t%s' % (p, via[p]))
    rest = collections.Counter(via[p] for p in lone if not full and via[p] != 'config')
    for v, n in sorted(rest.items()):
        print('ENTRY-ONLY\t(%d entry configs via %s; --all lists them)' % (n, v))
    kinds = sorted({k for k, _ in routes})
    by_via = collections.defaultdict(set)
    for k, e in routes:
        by_via[via[e]].add(k)
    for v in sorted(by_via, key=lambda v: (v != 'config', v)):
        print('== kinds via %s: %s' % (v, ' '.join(sorted(by_via[v]))))
    if covered is None:
        print('config_routes: DONE routes=%d kinds=%d' % (len(routes), len(kinds)))
        return 0
    cov_k, cov_ke, bad = set(), set(), []
    cov_via = set()
    for c in covered:
        k, _, e = c.partition(':')
        if k == 'default' and e:
            cov_via.add('default:' + e)
            continue
        ck = alias.get(k.lower())
        if not ck:
            bad.append(c)
        elif e:
            cov_ke.add((ck, norm(e)))
        else:
            cov_k.add(ck)
    for b in bad:
        print('config_routes: --covered names no -p kind: %s' % b)
    miss = [(k, e) for (k, e) in routes if k not in cov_k and (k, e) not in cov_ke and via[e] not in cov_via]
    for k, e in sorted(miss, key=order):
        print('NOT-COVERED\t%s\t%s\t%s' % (k, e, via[e]))
    print('config_routes: DONE routes=%d covered=%d not_covered=%d' % (len(routes), len(routes) - len(miss), len(miss)))
    return 3 if miss or bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
