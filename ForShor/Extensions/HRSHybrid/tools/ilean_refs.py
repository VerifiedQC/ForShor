#!/usr/bin/env python3
"""List the constants each source line of the hybrid repo names, from its build's `.ilean` files.

Lean writes, for every module it builds, a reference table (`.ilean`): every constant the source
resolves, with the position of each use. That includes names only tactics see (a `simp` or `rw`
argument whose lemma the finished proof term does not keep, e.g. an `rfl` lemma applied by `dsimp`),
which the proof-term closure of `hybrid_closure.lean.in` cannot find. Output, one line per (module,
line, constant), sorted:

    SYN <module> <1-based line> <constant>

Usage: ilean_refs.py HYBRID_REPO OUT_TSV
The hybrid repo's build must be current (`regenerate.sh` requires the worktree at the commit, clean).
"""
import json
import os
import sys


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    repo, out = sys.argv[1:]
    root = os.path.join(repo, ".lake", "build", "lib", "lean")
    rows = set()
    for dp, _, fs in os.walk(root):
        for x in fs:
            if not x.endswith(".ilean"):
                continue
            d = json.load(open(os.path.join(dp, x), encoding="utf-8"))
            mod = d["module"]
            for key, v in d["references"].items():
                k = json.loads(key)
                if "c" not in k:
                    continue
                for u in v.get("usages", []):
                    rows.add((mod, u[0] + 1, k["c"]["n"]))
    with open(out, "w", encoding="utf-8") as fh:
        fh.write("".join(f"SYN\t{m}\t{l}\t{c}\n" for m, l, c in sorted(rows)))
    print(f"ilean references: {len(rows)}")


if __name__ == "__main__":
    main()
