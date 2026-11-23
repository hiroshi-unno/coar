#!/usr/bin/env python3
"""config_translate.py ROOT [--dry] [PATH...]: rewrite the configuration files under ROOT/config (or the given files
and directories, relative to ROOT) from the legacy spelling of a restructured configuration field into the new one.

The translation is test/config_instances.exe translate, the same function script/check_config_instances.sh's reparse
applies to the old tree's dump, so the rewrite and the check that it changed no loaded configuration come from one
function.  A file is written only when its JSON value changes, in its own layout: compact when the file is one line,
indented otherwise, by the step of the file's first indented line (two or four spaces in the tree).  Prints one line per file
rewritten and a count line; with --dry nothing is written.  Run from anywhere; ROOT must hold a built
_build/default/test/config_instances.exe."""
import json, os, subprocess, sys
from decimal import Decimal

def reject_constant(token):
    raise ValueError('non-finite JSON number: ' + token)


def load_json(text):
    return json.loads(text, parse_float=Decimal, parse_constant=reject_constant)


def encode_json(value, indent=None, level=0):
    """Emit decoded JSON without converting exact decimal numbers to floats."""
    if value is None:
        return 'null'
    if isinstance(value, bool):
        return 'true' if value else 'false'
    if isinstance(value, str):
        return json.dumps(value)
    if isinstance(value, int):
        return str(value)
    if isinstance(value, Decimal):
        if not value.is_finite():
            raise ValueError('non-finite decimal JSON number')
        return str(value)
    if isinstance(value, list):
        opening, closing = '[', ']'
        items = [encode_json(item, indent, level + 1) for item in value]
    elif isinstance(value, dict):
        opening, closing = '{', '}'
        colon = ': ' if indent is not None else ':'
        items = [json.dumps(key) + colon + encode_json(item, indent, level + 1)
                 for key, item in value.items()]
    else:
        raise TypeError('unsupported JSON value: ' + type(value).__name__)
    if not items:
        return opening + closing
    if indent is None:
        return opening + ','.join(items) + closing
    padding = ' ' * (indent * (level + 1))
    return (opening + '\n' + padding + (',\n' + padding).join(items)
            + '\n' + ' ' * (indent * level) + closing)


args = [a for a in sys.argv[1:] if a != '--dry']
DRY = '--dry' in sys.argv
ROOT, paths = args[0], args[1:] or ['config']
os.chdir(ROOT)
files = []
def scan_error(error):
    sys.exit('configuration translator: input enumeration failed: %s' % error)

for p in paths:
    if os.path.isdir(p):
        for d, _, fs in os.walk(p, onerror=scan_error):
            files += [os.path.join(d, f) for f in fs if f.endswith('.json')]
    else:
        files.append(p)
files.sort()
out = subprocess.run(['./_build/default/test/config_instances.exe', 'translate'] + files,
                     check=True, capture_output=True, text=True).stdout
# A successful helper must account for every requested file, in request order.
# Validate the entire response before a malformed later record can follow writes.
records = out.split('\n')
if records[-1] == '':
    records.pop()
if len(records) != len(files):
    sys.exit('configuration translator: expected %d records, got %d' %
             (len(files), len(records)))
translated = []
for expected, line in zip(files, records):
    fields = line.split('\t', 1)
    if len(fields) != 2 or fields[0] != expected:
        sys.exit('configuration translator: unexpected file record for %r' % expected)
    try:
        new = load_json(fields[1])
    except ValueError as error:
        sys.exit('configuration translator: malformed JSON for %r: %s' % (expected, error))
    translated.append((expected, new))
n = 0
for f, new in translated:
    text = open(f).read()
    old = load_json(text)
    if encode_json(old) == encode_json(new):
        continue
    if '\n' in text.rstrip('\n'):
        # the file's own indentation step: that of its first indented line (2 or 4 in the tree)
        step = next((len(l) - len(l.lstrip(' ')) for l in text.split('\n') if l.startswith(' ')), 4)
        res = encode_json(new, indent=step)
    else:
        res = encode_json(new)
    if text.endswith('\n'):
        res += '\n'
    n += 1
    print('rewritten' if not DRY else 'would rewrite', f)
    if not DRY:
        open(f, 'w').write(res)
print('%d of %d files %s' % (n, len(files), 'would change' if DRY else 'rewritten'))
