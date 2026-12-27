#!/usr/bin/env python3
"""Axioms gate for ForShor.Lowering.Tree (WS8 Task 2).

Fails (exit 1) when
  * any module in the transitive import closure of `ForShor.Lowering.Tree`
    contains a `native_decide` tactic use, or
  * `scripts/PrintGateAxioms.lean` reports an axiom outside
    {propext, Classical.choice, Quot.sound}, or any `Lean.ofReduceBool`
    (the `native_decide` axiom) or `sorryAx` for a listed gate theorem.

Usage:  python3 scripts/check_tree_axioms.py [--root ForShor.Lowering.Tree]
Run from the repository root. Every Lean invocation goes through
`flock /tmp/forshor-lean.lock`.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LOCK = "/tmp/forshor-lean.lock"
BT = chr(96)


def module_path(repo: Path, mod: str) -> Path | None:
    p = repo / (mod.replace(".", "/") + ".lean")
    return p if p.exists() else None


def closure(repo: Path, root: str) -> list[str]:
    seen: set[str] = set()
    stack = [root]
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        p = module_path(repo, m)
        if p is None:
            continue
        for line in p.read_text(encoding="utf-8").splitlines():
            # imports are only legal at the top of a Lean file
            if line.startswith("import "):
                stack.append(line.split()[1])
    return sorted(seen)


def native_decide_uses(path: Path) -> list[tuple[int, str]]:
    out = []
    for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if "native_decide" not in line:
            continue
        s = line.strip()
        if s.startswith("--") or s.startswith("/-") or s.startswith("*") or s.startswith("-/"):
            continue
        if BT + "native_decide" + BT in line or "._native" in line:
            continue
        if not re.search(r"(^|[^A-Za-z_.])native_decide\b", line):
            continue
        out.append((i, s))
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="ForShor.Lowering.Tree")
    ap.add_argument("--repo", default=".")
    ap.add_argument("--skip-lean", action="store_true",
                    help="only run the native_decide closure scan")
    args = ap.parse_args()
    repo = Path(args.repo).resolve()

    failed = False
    mods = closure(repo, args.root)
    print(f"[gate] {len(mods)} modules in the closure of {args.root}")
    for m in mods:
        p = module_path(repo, m)
        if p is None:
            continue
        uses = native_decide_uses(p)
        for ln, src in uses:
            print(f"[gate] FAIL native_decide in the closure: "
                  f"{p.relative_to(repo)}:{ln}: {src[:90]}")
            failed = True

    if not args.skip_lean:
        cmd = ["flock", LOCK, "lake", "env", "lean", "scripts/PrintGateAxioms.lean"]
        r = subprocess.run(cmd, cwd=repo, capture_output=True, text=True)
        out = r.stdout + r.stderr
        print(out.strip())
        if r.returncode != 0:
            print("[gate] FAIL PrintGateAxioms.lean did not elaborate")
            failed = True
        for line in out.splitlines():
            if not line.startswith("'"):
                continue
            if "depends on axioms:" not in line:
                # "does not depend on any axioms" is the strongest possible result
                continue
            axioms = line.split("depends on axioms:")[1]
            for a in re.findall(r"[A-Za-z_][A-Za-z0-9_.']*", axioms):
                if a in ("depends", "on", "axioms"):
                    continue
                if a not in ALLOWED:
                    print(f"[gate] FAIL disallowed axiom {a} in: {line.strip()}")
                    failed = True

    print("[gate] FAIL" if failed else "[gate] PASS")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
