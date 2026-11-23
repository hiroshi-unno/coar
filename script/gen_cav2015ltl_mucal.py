#!/usr/bin/env python3
"""Write `-p ltsmucal` specifications for the cav2015ltl corpus (run with python3 -I).

Usage: gen_cav2015ltl_mucal.py [SRC [OUT]]   (defaults benchmarks/C/ltl/cav2015ltl, benchmarks/LTS/mucal/cav2015ltl)

The corpus (`script/fetch_benchmarks.sh cav2015ltl`) states each property in its C file as Ultimate's
`//@ ltl invariant NAME: FORMULA;`, which `-p cltl` reads.  For each `.c` file this writes `OUT/<dir>/<name>.mucal`
naming the C file itself as the program, `(lts "<path to the .c>")`, which `-p ltsmucal` translates through clang 19
and llvm2lts (a C global x is the variable x), and the property as `(ltl "...")` in that form's grammar: each
`AP(e)` becomes `(e)` and Ultimate's weak until `WU` becomes `W`; the other operators (`[]`, `<>`, `X`, `U`, `R`, `!`,
`&&`, `||`, `==>`) are read as they are.  A property is skipped, and recorded with the reason, when it divides or
takes a remainder (the LTL grammar's terms have `+ - *` only) or names a variable spelled like an LTL keyword.
Whether a property names only globals is not decided here: `-p ltsmucal` refuses a name the translation does not have
(a local of `main` becomes a numbered register).  A record `STATUS.tsv` lists every file written or skipped.
"""
import os
import re
import sys

KEYWORDS = {"G", "F", "X", "U", "W", "R", "true", "false", "at"}


def property_of(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            m = re.search(r"//@\s*ltl\s+invariant\s+[A-Za-z_0-9]*\s*:\s*(.*?);\s*$", line)
            if m:
                return m.group(1)
    return None


def translate(phi):
    """The Ultimate formula phi in the (ltl ...) grammar, or a reason it is not written."""
    if "/" in phi or "%" in phi:
        return None, "divides or takes a remainder"
    body = re.sub(r"\bAP\s*\(", "(", phi)
    body = re.sub(r"\bWU\b", "W", body)
    atoms = re.findall(r"\bAP\s*\(([^()]*(?:\([^()]*\)[^()]*)*)\)", phi)
    for a in atoms:
        for ident in re.findall(r"[A-Za-z_][A-Za-z_0-9]*", a):
            if ident in KEYWORDS:
                return None, "an atom names %s, an LTL keyword" % ident
    if '"' in body:
        return None, "a double quote"
    return body, None


def main():
    src = sys.argv[1] if len(sys.argv) > 1 else "benchmarks/C/ltl/cav2015ltl"
    out = sys.argv[2] if len(sys.argv) > 2 else "benchmarks/LTS/mucal/cav2015ltl"
    status = []
    for root, _dirs, files in sorted(os.walk(src)):
        for f in sorted(files):
            if not f.endswith(".c"):
                continue
            path = os.path.join(root, f)
            rel_dir = os.path.relpath(root, src)
            name = f[:-2]
            phi = property_of(path)
            if phi is None:
                status.append((rel_dir, name, "skipped", "no //@ ltl invariant line"))
                continue
            ltl, why = translate(phi)
            if ltl is None:
                status.append((rel_dir, name, "skipped", why))
                continue
            d = os.path.join(out, rel_dir)
            os.makedirs(d, exist_ok=True)
            rel = os.path.relpath(os.path.abspath(path), os.path.abspath(d))
            with open(os.path.join(d, name + ".mucal"), "w") as o:
                o.write("; cav2015ltl's %s/%s with its property (script/gen_cav2015ltl_mucal.py): %s\n" % (rel_dir, f, phi))
                o.write('(lts "%s")\n(ltl "%s")\n' % (rel, ltl))
            status.append((rel_dir, name, "written", ltl))
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "STATUS.tsv"), "w") as o:
        o.write("dir\tprogram\tstatus\tnote\n")
        for row in status:
            o.write("\t".join(row) + "\n")
    w = sum(1 for r in status if r[2] == "written")
    print("written=%d skipped=%d DONE" % (w, len(status) - w))


if __name__ == "__main__":
    main()
