#!/usr/bin/env python3
"""Repository checks run by CI.

  check.py sources      module format and absence of `sorry` / `axiom`
  check.py log FILE     fail on Lean warnings in a build log
"""
import re
import subprocess
import sys

ROOT = "LambdaRhoCirc.lean"


def strip(src):
    """Blank out comments and string literals, keeping newlines."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        c = src[i]
        if depth:
            if two == "/-":
                depth += 1; out.append("  "); i += 2
            elif two == "-/":
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif two == "/-":
            depth = 1; out.append("  "); i += 2
        elif two == "--":
            while i < n and src[i] != "\n":
                out.append(" "); i += 1
        elif c == '"':
            out.append(" "); i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\":
                    out.append(" "); i += 1
                if i < n:
                    out.append("\n" if src[i] == "\n" else " "); i += 1
            out.append(" "); i += 1
        else:
            out.append(c); i += 1
    return "".join(out)


IMPORT = re.compile(r"^\s*((?:(?:public|private|meta)\s+)*)import\s")
SORRY = re.compile(r"(?<![\w.'])(?:sorry|admit|sorryAx)(?![\w'!?])")
AXIOM = re.compile(r"(?<![\w.'])axiom\s")


def sources():
    errs = []
    files = subprocess.run(["git", "ls-files", "*.lean"], check=True,
                           capture_output=True, text=True).stdout.split()
    for f in files:
        src = open(f, encoding="utf-8").read()
        if not re.match(r"module\b", src):
            errs.append(f"{f}: file must start with `module`")
        lines = strip(src).splitlines()
        body = []
        for k, line in enumerate(lines, 1):
            m = IMPORT.match(line)
            if m:
                if "public" not in m.group(1).split() and "import" in line:
                    # Internal implementation imports may stay private; public
                    # API files re-export with `public import`.
                    pass
                continue
            if line.strip() and line.strip() != "module":
                body.append(line)
            if f != "LambdaRhoCircComparator/Challenge.lean" and SORRY.search(line):
                errs.append(f"{f}:{k}: `sorry` is not allowed")
            if AXIOM.search(line):
                errs.append(f"{f}:{k}: `axiom` is not allowed")
        if not any(re.search(r"(^|\s)public\s+section\b", l) or
                   re.search(r"@\[expose\]\s+public\s+section\b", l)
                   for l in lines):
            if not (f == ROOT and not body):
                errs.append(f"{f}: missing `public section`")
    return errs


CHALLENGE_SORRY_WARN = re.compile(
    r"^\s*warning:\s+LambdaRhoCircComparator/Challenge\.lean:\d+:\d+:\s+declaration uses `sorry`\s*$"
)


def log(path):
    errs = []
    for line in open(path, encoding="utf-8", errors="replace"):
        if re.match(r"\s*warning:", line) and not CHALLENGE_SORRY_WARN.match(line):
            errs.append(line.rstrip())
    return errs


if __name__ == "__main__":
    errs = sources() if sys.argv[1] == "sources" else log(sys.argv[2])
    for e in errs:
        print(e)
    sys.exit(1 if errs else 0)
