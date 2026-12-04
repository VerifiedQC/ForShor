#!/usr/bin/env python3
"""Does this change set need the Lean build?

Reads changed paths from stdin (NUL-separated with -0, else one per line; produce
them with `git diff -z --name-only --no-renames A B`, so a rename lists both
names) and prints `lean=true` or `lean=false`.

`lean=false` only when EVERY path is one that no Lean file, lake target or
script of the Lean job can read: `docs/**`, `efficient_tables/**` (its own
workflow, its own Lake projects), any `*.md`, CITATION.cff, LICENSE, .gitignore
and the efficient-tables workflow file. Everything else, an empty list included,
is `lean=true`: an unknown path can only add work, never skip it.

Checked on the tree: no `.lean` file uses include_str / IO.FS.readFile, and
nothing under ForShor/, hybrid/, scripts/ or the lakefile names docs/,
efficient_tables/ or a markdown file.
"""
import sys

NO_LEAN_PREFIXES = ("docs/", "efficient_tables/")
NO_LEAN_EXACT = frozenset({
    "CITATION.cff", "LICENSE", ".gitignore",
    ".github/workflows/efficient-tables.yml",
})


def needs_lean(path: str) -> bool:
    if path.startswith("/") or ".." in path.split("/"):
        return True  # git never prints these; if one appears, do not trust the prefix
    if path in NO_LEAN_EXACT or path.startswith(NO_LEAN_PREFIXES):
        return False
    return not path.endswith(".md")


def classify(paths) -> bool:
    paths = [p for p in paths if p]
    return not paths or any(needs_lean(p) for p in paths)


def main(argv) -> int:
    raw = sys.stdin.buffer.read().decode("utf-8", "surrogateescape")
    paths = raw.split("\0") if "-0" in argv else raw.splitlines()
    print("lean=" + ("true" if classify(paths) else "false"))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
