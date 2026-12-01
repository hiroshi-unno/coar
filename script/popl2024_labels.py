#!/usr/bin/env python3
"""Labels and objective classes of the 47 POPL 2024 games (benchmarks/muCLP/popl2024), from one transcription.

  script/popl2024_labels.py                 write docs/data/popl2024_labels.tsv and docs/data/popl2024_classes.tsv
  script/popl2024_labels.py --check         rebuild both in memory and compare them with the files; exit 1 on any
                                            difference or a malformed transcription
  script/popl2024_labels.py --rpg DIR       also compare the transcription with the artifact's games DIR/<file>.rpg
  script/popl2024_labels.py --issy-gen DIR  also compare each POPL 2024 file that script/fetch/pldi27_mustrat_dups.tsv
                                            calls byte-identical to an issy-route file with DIR/<that file's name>
                                            (DIR = a corpus written by script/gen_issy_hes.py), by sha256

Inputs, each read from the repository root:
  script/fetch/popl2024.expected        Table 1 of the paper, one row per file (the label's only source)
  script/fetch/popl2024.manifest        the 47 file names and their sha256
  script/issy_expected.txt              the issy thesis and TACAS 2026 artifacts' labels of the same games' sources
  script/fetch/pldi27_mustrat_dups.tsv  which POPL 2024 file repeats which issy-route file

The label an experiment uses is Table 1's (Sys -> REAL, a correct muCLP answer is `valid`; Env -> UNREAL, `invalid`)
when every other source that labels the same game agrees, and `disputed` when one disagrees: a disputed file can
show neither a correct nor a wrong answer, since the sources do not settle which is which.  The objective class is
Table 1's Omega; --rpg checks it against each .rpg's `type` line, so the class table does not depend on reading the
paper alone.  The issy sources map to the POPL 2024 names as in script/fetch/pldi27_mustrat_dups.tsv (popl24-heim-<name>,
tacas16-neider-game-<name without neider->; running-example-normal through popl24-heim-runex, whose .hes it repeats);
the ten bloem-* games have no issy .rpg source (issy's are fmcad22-maderbacher-*.tslmt, another encoding of the same
games), and their issy labels are reported beside them but not used to dispute.

Exit 0, 1 when a check finds a difference, 2 on a usage error or an input that does not parse.
"""

import argparse
import hashlib
import os
import sys

EXPECTED = 'script/fetch/popl2024.expected'
MANIFEST = 'script/fetch/popl2024.manifest'
ISSY_EXPECTED = 'script/issy_expected.txt'
DUPS = 'script/fetch/pldi27_mustrat_dups.tsv'
LABELS_OUT = 'docs/data/popl2024_labels.tsv'
CLASSES_OUT = 'docs/data/popl2024_classes.tsv'
CORPUS = 'benchmarks/muCLP/popl2024/'

OBJECTIVE = {'S': 'safety', 'R': 'reachability', 'B': 'buechi'}
RPG_TYPE = {'Safety': 'S', 'Reach': 'R', 'Buechi': 'B'}
WIN = {'Sys': 'REAL', 'Env': 'UNREAL'}
# The transcription is complete only with these counts (Table 1: 16 safety, 12 reachability, 19 Buechi rows; 12 Env).
CLASS_COUNTS = {'S': 16, 'R': 12, 'B': 19}
ENV_COUNT = 12

# issy sources of the same game in another encoding: reported, never used to dispute a label.
TSLMT_SOURCE = {
    'bloem-watertank-double-safety': 'fmcad22-maderbacher-watertanks-double-safety.tslmt',
    'bloem-watertank-single-liveness': 'fmcad22-maderbacher-watertank-single-liveness.tslmt',
}


def die(msg):
    print(f'popl2024_labels: {msg}', file=sys.stderr)
    sys.exit(2)


def rows(path):
    """The non-comment, non-blank lines of a TAB-separated file, split."""
    try:
        with open(path) as f:
            return [l.rstrip('\n').split('\t') for l in f if l.strip() and not l.startswith('#')]
    except OSError as e:
        die(f'cannot read {path}: {e}')


def read_expected():
    out = {}
    for r in rows(EXPECTED):
        if len(r) != 8:
            die(f'{EXPECTED}: a row of {len(r)} columns, 8 wanted: {r}')
        f, name, omega, st, nl, nx, ni, win = r
        if omega not in OBJECTIVE or win not in WIN or not (nl + nx + ni).isdigit():
            die(f'{EXPECTED}: malformed row {r}')
        if f in out:
            die(f'{EXPECTED}: {f} twice')
        out[f] = dict(name=name, omega=omega, st=st, nl=int(nl), nx=int(nx), ni=int(ni), win=win)
    return out


def read_manifest():
    out = {}
    for r in rows(MANIFEST):
        d = os.path.basename(r[1])
        if not (r[1].startswith(CORPUS) and d.endswith('.hes')):
            die(f'{MANIFEST}: unexpected destination {r[1]}')
        out[d[:-4]] = r[2]
    return out


def read_issy():
    """source -> (thesis label, TACAS 2026 label)."""
    return {r[0]: (r[1] if len(r) > 1 else '-', r[2] if len(r) > 2 else '-') for r in rows(ISSY_EXPECTED)}


def read_dups():
    """POPL 2024 file name -> (issy-route .hes path it repeats, how decided)."""
    out = {}
    for r in rows(DUPS):
        if len(r) >= 3 and r[0].startswith(CORPUS):
            out[os.path.basename(r[0])[:-4]] = (r[1], r[2])
    return out


def issy_source(f):
    if f.startswith('bloem-'):
        return TSLMT_SOURCE.get(f, 'fmcad22-maderbacher-' + f[len('bloem-'):] + '.tslmt'), False
    if f.startswith('neider-'):
        return 'tacas16-neider-game-' + f[len('neider-'):] + '.rpg', True
    return 'popl24-heim-' + f + '.rpg', True


def build(exp, issy, dups):
    lab = ['# Expected result of each game of benchmarks/muCLP/popl2024, written by script/popl2024_labels.py from '
           'script/fetch/popl2024.expected (POPL 2024 Table 1, column Win) -- do not edit by hand.',
           '# label: what an experiment checks an answer against: REAL (valid), UNREAL (invalid), or disputed when '
           'a source of the same game disagrees with Table 1.  table1: Table 1\'s Win as REAL/UNREAL.  issy_source, '
           'issy_thesis, issy_tacas26: the issy source of the same game and the two artifacts\' labels '
           '(script/issy_expected.txt; - = none).  issy_agrees: yes, NO, or - (no issy source, or another encoding: '
           'bloem-* -> .tslmt, reported only).  stage1_file: the file a deduplicated experiment list keeps for this '
           'game (script/fetch/pldi27_mustrat_dups.tsv).',
           '# rows: %d' % len(exp),
           '#' + '\t'.join(['file', 'label', 'table1', 'table1_name', 'issy_source', 'issy_thesis', 'issy_tacas26',
                      'issy_agrees', 'stage1_file'])]
    cls = ['# Objective class of each game of benchmarks/muCLP/popl2024, written by script/popl2024_labels.py from '
           'script/fetch/popl2024.expected (POPL 2024 Table 1, columns Omega and ST; Omega agrees with every .rpg '
           '`type` line, checked by --rpg) -- do not edit by hand.',
           '# class: safety, reachability or buechi.  domains: variable sorts beyond Boolean (Z integer, R real).  '
           'n_locations, n_system_vars, n_env_vars: Table 1\'s |L|, |X|, |I|.',
           '# rows: %d' % len(exp),
           '#' + '\t'.join(['file', 'class', 'domains', 'n_locations', 'n_system_vars', 'n_env_vars', 'table1_name'])]
    for f in sorted(exp):
        e = exp[f]
        t1 = WIN[e['win']]
        src, same_encoding_kind = issy_source(f)
        th, ta = issy.get(src, ('-', '-'))
        known = [x for x in (th, ta) if x in ('REAL', 'UNREAL')]
        if not same_encoding_kind or not known:
            agrees = '-'
        else:
            agrees = 'yes' if all(x == t1 for x in known) else 'NO'
        label = 'disputed' if agrees == 'NO' else t1
        d = dups.get(f)
        stage1 = d[0] if d else CORPUS + f + '.hes'
        lab.append('\t'.join([f, label, t1, e['name'], src, th, ta, agrees, stage1]))
        cls.append('\t'.join([f, OBJECTIVE[e['omega']], e['st'], str(e['nl']), str(e['nx']), str(e['ni']),
                              e['name']]))
    return '\n'.join(lab) + '\n', '\n'.join(cls) + '\n'


def check_transcription(exp, man):
    bad = 0
    if set(exp) != set(man):
        print(f'transcription: files not in the manifest {sorted(set(exp) - set(man))}, '
              f'manifest files not transcribed {sorted(set(man) - set(exp))}')
        bad += 1
    for o, n in CLASS_COUNTS.items():
        got = sum(1 for e in exp.values() if e['omega'] == o)
        if got != n:
            print(f'transcription: {got} rows of objective {o}, Table 1 has {n}')
            bad += 1
    env = sum(1 for e in exp.values() if e['win'] == 'Env')
    if env != ENV_COUNT:
        print(f'transcription: {env} Env rows, Table 1 has {ENV_COUNT}')
        bad += 1
    return bad


def check_rpg(exp, d):
    """Omega, |X| and |I| against each .rpg; |L| differences are printed as notes (they do not fail)."""
    bad = notes = 0
    for f in sorted(exp):
        p = os.path.join(d, f + '.rpg')
        try:
            with open(p) as fh:
                lines = [l.split() for l in fh]
        except OSError as e:
            print(f'rpg: {f}: cannot read {p}: {e}')
            bad += 1
            continue
        types = [w[1] for w in lines if len(w) >= 2 and w[0] == 'type']
        nl = sum(1 for w in lines if w and w[0] == 'loc')
        nx = sum(1 for w in lines if w and w[0] == 'output')
        ni = sum(1 for w in lines if w and w[0] == 'input')
        e = exp[f]
        if len(types) != 1 or RPG_TYPE.get(types[0]) != e['omega'] or nx != e['nx'] or ni != e['ni']:
            print(f'rpg: {f}: type {types} |X| {nx} |I| {ni} against Table 1 {e["omega"]} {e["nx"]} {e["ni"]}')
            bad += 1
        if nl != e['nl']:
            print(f'rpg note: {f}: {nl} loc lines, Table 1 |L| = {e["nl"]}')
            notes += 1
    print(f'rpg: {len(exp)} games, {bad} disagree on type, |X| or |I|, {notes} |L| notes')
    return bad


def check_issy_gen(man, dups, d):
    bad = same = 0
    for f in sorted(dups):
        o, how = dups[f]
        if not how.startswith('byte-identical'):
            continue
        p = os.path.join(d, os.path.basename(o))
        try:
            with open(p, 'rb') as fh:
                h = hashlib.sha256(fh.read()).hexdigest()
        except OSError as e:
            print(f'issy-gen: {f}: cannot read {p}: {e}')
            bad += 1
            continue
        if h == man.get(f):
            same += 1
        else:
            print(f'issy-gen: {f}: {os.path.basename(o)} sha256 {h} differs from the manifest {man.get(f)}')
            bad += 1
    print(f'issy-gen: {same} identical, {bad} different or missing, of the rows marked byte-identical')
    return bad


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--check', action='store_true', help='compare with the written files instead of writing them')
    ap.add_argument('--rpg', metavar='DIR', help='directory of the artifact\'s .rpg games')
    ap.add_argument('--issy-gen', metavar='DIR', help='directory of a corpus written by script/gen_issy_hes.py')
    a = ap.parse_args()
    exp, man = read_expected(), read_manifest()
    bad = check_transcription(exp, man)
    if bad:
        print('popl2024_labels: the transcription is malformed; nothing written', file=sys.stderr)
        return 1
    labels, classes = build(exp, read_issy(), read_dups())
    if a.check:
        for path, text in ((LABELS_OUT, labels), (CLASSES_OUT, classes)):
            try:
                with open(path) as fh:
                    old = fh.read()
            except OSError:
                old = None
            if old != text:
                print(f'check: {path} is not what the transcription gives; rerun script/popl2024_labels.py')
                bad += 1
    else:
        for path, text in ((LABELS_OUT, labels), (CLASSES_OUT, classes)):
            with open(path, 'w') as fh:
                fh.write(text)
    if a.rpg:
        bad += check_rpg(exp, a.rpg)
    if a.issy_gen:
        bad += check_issy_gen(man, read_dups(), a.issy_gen)
    disputed = labels.count('\tdisputed\t')
    print(f'popl2024_labels: {len(exp)} games, {disputed} disputed, {bad} problems; DONE')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
