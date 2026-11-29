#!/usr/bin/env python3
"""FND-BORROWCK oracle: what the loan-set checker misses without the old
local loan rules of ownership.rs.

Extracts every program a `rejects(...)` call in crates/kush/tests checks,
keeps those the compiler rejects today, and checks each again with
KUSH_OLD_LOANS=soft (the old local loan-conflict and escape rules off, the
loan-set checker deciding). A program accepted then is one only the old
rules reject: a gap of the loan-set checker, or a relaxation to decide.

    scripts/borrowck-oracle.py [--kush target/debug/kush] [--keep DIR]

The full test suite under KUSH_OLD_LOANS=soft is the complete version: it
also covers rejections the tests make through other helpers.
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def literal(text, i):
    """Parse a Rust string literal at text[i:]: (value, end) or None."""
    m = re.match(r'r(#*)"', text[i:])
    if m:
        hashes = m.group(1)
        start = i + m.end()
        end = text.find('"' + hashes, start)
        return text[start:end], end + 1 + len(hashes)
    if i >= len(text) or text[i] != '"':
        return None
    j, buf = i + 1, []
    escapes = {"n": "\n", "t": "\t", '"': '"', "\\": "\\", "'": "'", "0": "\0"}
    while text[j] != '"':
        if text[j] == "\\":
            nxt = text[j + 1]
            if nxt == "\n":
                j += 2
                while text[j] in " \t":
                    j += 1
                continue
            buf.append(escapes.get(nxt, nxt))
            j += 2
            continue
        buf.append(text[j])
        j += 1
    return "".join(buf), j + 1


def programs(tests):
    for name in sorted(os.listdir(tests)):
        if not name.endswith(".rs"):
            continue
        text = open(os.path.join(tests, name)).read()
        for n, m in enumerate(re.finditer(r"\brejects\(\s*", text)):
            parsed = literal(text, m.end())
            if parsed and "fn main" in parsed[0]:
                yield f"{name[:-3]}__{n}", parsed[0]


def accepted(kush, path, soft):
    env = dict(os.environ)
    if soft:
        env["KUSH_OLD_LOANS"] = "soft"
    result = subprocess.run(
        [kush, "check", path], env=env, capture_output=True, timeout=60
    )
    return result.returncode == 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--kush", default=os.path.join(ROOT, "target/debug/kush"))
    parser.add_argument("--keep", help="write the programs to this directory")
    args = parser.parse_args()
    out = args.keep or tempfile.mkdtemp(prefix="borrowck-oracle-")
    os.makedirs(out, exist_ok=True)
    gaps = []
    total = 0
    for name, program in programs(os.path.join(ROOT, "crates/kush/tests")):
        path = os.path.join(out, name + ".kush")
        with open(path, "w") as f:
            f.write(program)
        total += 1
        if not accepted(args.kush, path, False) and accepted(args.kush, path, True):
            gaps.append(path)
    print(f"{total} rejected programs, {len(gaps)} accepted with KUSH_OLD_LOANS=soft")
    for path in gaps:
        print(path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
