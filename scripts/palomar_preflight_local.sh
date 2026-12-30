#!/usr/bin/env bash
# Project-local mechanical check: verify Lean 4 module-system imports
# (including `public import`, `private import`, `meta import`) in the
# Challenge file contain only Lean core / Mathlib (no local modules).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"

python3 - "$ROOT" <<'PY'
import json, pathlib, re, sys

root = pathlib.Path(sys.argv[1])
cfg = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
mod = cfg["challenge_module"]
chall = root.joinpath(*mod.split(".")).with_suffix(".lean")
src = chall.read_text(encoding="utf-8")

allowed_prefixes = ("Mathlib", "Init", "Std", "Lean", "Batteries", "Aesop", "Qq")
imp_re = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(\S+)", re.MULTILINE)
imports = imp_re.findall(src)
bad = [i for i in imports if not any(i == p or i.startswith(p + ".") for p in allowed_prefixes)]
if bad:
    raise SystemExit(f"FAIL: Challenge {chall} has untrusted imports: {bad}")

lines = src.splitlines()
nbytes = len(src.encode("utf-8"))
if len(lines) > 1000 or nbytes > 100 * 1024:
    raise SystemExit(f"FAIL: Challenge {chall} exceeds cap: {len(lines)} lines, {nbytes} bytes")

print(f"OK: Challenge {mod} has {len(imports)} trusted imports only ({len(lines)} lines, {nbytes} bytes).")
PY
