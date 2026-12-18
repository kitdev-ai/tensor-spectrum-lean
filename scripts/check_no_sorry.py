#!/usr/bin/env python3
"""Fail if `sorry` or `admit` appears in Lean source outside comments and strings,
or if a file declares a new `axiom`.

Usage: python3 scripts/check_no_sorry.py [DIR_OR_FILE ...]   (default: PhysicsLib PhysicsLib.lean)
"""
import pathlib
import re
import sys

BANNED = re.compile(r"(?<![\w.'])(sorry|admit)(?![\w'])")
AXIOM = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\s", re.M)


def strip_comments(src: str) -> str:
    """Replace comments (line, nested block, doc) and string literals by spaces, keeping newlines."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c = src[i]
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1; out.append("  "); i += 2
            elif src.startswith("-/", i):
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif src.startswith("/-", i):
            depth = 1; out.append("  "); i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j == -1 else j
            out.append(" " * (j - i)); i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j = min(j + 1, n)
            out.append("".join("\n" if ch == "\n" else " " for ch in src[i:j])); i = j
        else:
            out.append(c); i += 1
    return "".join(out)


def main(args):
    roots = [pathlib.Path(a) for a in (args or ["PhysicsLib", "PhysicsLib.lean"])]
    files = sorted(f for r in roots for f in ([r] if r.is_file() else r.rglob("*.lean")))
    bad = 0
    for f in files:
        code = strip_comments(f.read_text(encoding="utf-8"))
        for lineno, line in enumerate(code.splitlines(), 1):
            m = BANNED.search(line)
            if m:
                print(f"{f}:{lineno}: forbidden `{m.group(1)}`"); bad += 1
        for m in AXIOM.finditer(code):
            print(f"{f}:{code.count(chr(10), 0, m.start()) + 1}: new `axiom` declaration"); bad += 1
    print(f"checked {len(files)} files: {'OK' if not bad else f'{bad} problem(s)'}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
