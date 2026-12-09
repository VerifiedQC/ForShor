#!/usr/bin/env python3
"""Freeze the compiled-tier declarations of `PhaseProduct/Statement.lean` and their order.

`Statement.lean` has five `@[csimp]` theorems and two `@[implemented_by]` memos (`exactWidthMemo`,
`reserveNeedMemo`), each backed by an `initialize`d `IO.Ref` cache and a private `unsafe` implementation keyed on
object addresses. `collectAxioms` cannot see any of it (`Submission/Audit.lean`). Their correctness rests on
declaration order: a memo implementation must be compiled before the `@[csimp]` lemma that routes the function it
calls to the memo, or the implementation calls itself and recurses until the stack overflows. This script pins

  1. the exact sequence of these declarations in `Statement.lean` (kind, name), so a move, a split of the file, a
     deletion or an addition is a reviewed edit of `EXPECTED` here;
  2. the same for `PhaseProduct/Tree.lean` (`EXPECTED_TREE`: two `@[csimp]` rewrites that evaluate each child once, and the
     tree's `reserveNeed` memo, in the same order rule: `reserveNeedMemoImpl` before `reserveNeed_eq_memo`);
  3. that `@[csimp]` occurs nowhere else under `ForShor/`, `hybrid/`, `scripts/`, `initialize` only where
     `INITIALIZE_OK` says (the run-time extractor) and `@[implemented_by]` only where `IMPLEMENTED_BY_OK` says (the
     audit's and the tests' own examples).

`ForShor/ShorVerification/Submission/CompiledTierCanary.lean` compares the memos with the specification at run
time. Pure Python:

    python3 scripts/check_compiled_tier.py
"""
import re
import sys
from pathlib import Path

def strip_comments(text: str) -> list[str]:
    """The lines of `text` with block comments (nested, `/- -/`, `/-- -/`, `/-! -/`) and `--` line comments blanked.
    Line numbers are preserved. String literals are not parsed; no checked file puts a comment marker in a string."""
    out, depth = [], 0
    for line in text.split("\n"):
        i, kept = 0, []
        while i < len(line):
            two = line[i:i + 2]
            if two == "/-":
                depth += 1
                i += 2
            elif depth and two == "-/":
                depth -= 1
                i += 2
            elif depth:
                i += 1
            elif two == "--":
                break
            else:
                kept.append(line[i])
                i += 1
        out.append("".join(kept))
    return out


ROOT = Path(__file__).resolve().parents[1]
STATEMENT = "ForShor/ShorVerification/Implementation/PhaseProduct/Statement.lean"
TREE = "ForShor/ShorVerification/Implementation/PhaseProduct/Tree.lean"
#: The sequence in `Statement.lean`, as of ca93410. Each memo implementation precedes the csimp lemma of the function
#: it calls (`exactWidthMemoImpl` < `neededWidthsBy_eq_fast`, `reserveNeedMemoImpl` < `reserveNeed_eq_fast`).
EXPECTED = (
    ("csimp", "exactReachRows_eq_fast"),
    ("csimp", "exactDemand_eq_fast"),
    ("initialize", "exactWidthCache"),
    ("unsafe def", "exactWidthMemoImpl"),
    ("implemented_by", "exactWidthMemoImpl -> exactWidthMemo"),
    ("csimp", "neededWidthsBy_eq_fast"),
    ("csimp", "cramerCoeffFromPts_eq_gjCoeffFromPts_csimp"),
    ("initialize", "reserveNeedCache"),
    ("unsafe def", "reserveNeedMemoImpl"),
    ("implemented_by", "reserveNeedMemoImpl -> reserveNeedMemo"),
    ("csimp", "reserveNeed_eq_fast"),
)
#: The sequence in `Tree.lean`. `maxNeed_eq_maxNeedOnce` and `nodeNeed_eq_nodeNeedOnce` come before `reserveNeed` (so its
#: compiled code evaluates each child once); the memo implementation precedes the csimp lemma of `reserveNeed`.
EXPECTED_TREE = (
    ("csimp", "maxNeed_eq_maxNeedOnce"),
    ("csimp", "nodeNeed_eq_nodeNeedOnce"),
    ("initialize", "treeReserveNeedCache"),
    ("unsafe def", "reserveNeedMemoImpl"),
    ("implemented_by", "reserveNeedMemoImpl -> reserveNeedMemo"),
    ("csimp", "reserveNeed_eq_memo"),
)
FROZEN = {STATEMENT: EXPECTED, TREE: EXPECTED_TREE}
SCAN = ("ForShor", "hybrid", "scripts")
IMPLEMENTED_BY_OK = {
    STATEMENT,
    TREE,
    "ForShor/ShorVerification/Submission/Audit.lean",        # the audit's self-test of the attribute
    "ForShor/ShorVerification/Submission/PolicyTests.lean",  # the refusal tests
}

#: Other files with an `initialize` (the run-time extractor's lookup caches: the evaluation tier, no kernel claim; and the policy
#: executable's once-per-process `PolicyCheck` environment, I-30: the same mechanism, in `PolicyMainShared.lean` since I-11).
INITIALIZE_OK = {STATEMENT, TREE, "ForShor/Emit/Reflect/Extract.lean", "ForShor/ShorVerification/Submission/PolicyMainShared.lean"}

CSIMP = re.compile(r"@\[[^\]]*\bcsimp\b[^\]]*\]\s*(?:private\s+)?theorem\s+(\S+)")
CSIMP_ANY = re.compile(r"@\[[^\]]*\bcsimp\b")
INIT = re.compile(r"^\s*initialize\s+(\S+)\s*:")
UNSAFE = re.compile(r"^\s*(?:private\s+)?unsafe\s+def\s+(\S+)")
IMPL = re.compile(r"@\[[^\]]*\bimplemented_by\s+(\S+?)\s*[\],]")
DEF = re.compile(r"^\s*(?:private\s+)?def\s+(\S+)")
ANY_IMPL = re.compile(r"\bimplemented_by\b")
ANY_INIT = re.compile(r"^\s*(builtin_)?initialize\b")


def sequence(lines: list[str]) -> list[tuple[str, str]]:
    """The compiled-tier declarations of one file's code lines, in order."""
    found, pending = [], None
    for index, line in enumerate(lines):
        # a csimp attribute may sit on the line of its theorem or the line above
        joined = line + " " + (lines[index + 1] if index + 1 < len(lines) else "")
        if (m := CSIMP.search(line)) or (CSIMP_ANY.search(line) and (m := CSIMP.search(joined))):
            found.append(("csimp", m.group(1)))
        if (m := INIT.match(line)):
            found.append(("initialize", m.group(1)))
        if (m := UNSAFE.match(line)):
            found.append(("unsafe def", m.group(1)))
        if (m := IMPL.search(line)):
            pending = m.group(1)
        elif pending and (m := DEF.match(line)):
            found.append(("implemented_by", f"{pending} -> {m.group(1)}"))
            pending = None
    return found


def check(root: Path = ROOT) -> list[str]:
    problems = []
    for rel, expected in FROZEN.items():
        frozen = root / rel
        if not frozen.is_file():
            return [f"{rel} is missing: the compiled tier moved (update EXPECTED and the canary together)"]
        have = sequence(strip_comments(frozen.read_text(encoding="utf-8")))
        if tuple(have) != expected:
            problems.append(f"{rel}: compiled-tier declarations differ from the frozen sequence")
            problems.append("  expected: " + "; ".join(f"{k} {n}" for k, n in expected))
            problems.append("  found:    " + "; ".join(f"{k} {n}" for k, n in have))
    for top in SCAN:
        base = root / top
        for path in sorted(base.rglob("*.lean")) if base.is_dir() else []:
            rel = path.relative_to(root).as_posix()
            if rel in FROZEN:
                continue
            for number, line in enumerate(strip_comments(path.read_text(encoding="utf-8")), 1):
                if CSIMP_ANY.search(line):
                    problems.append(f"{rel}:{number}: @[csimp] outside {STATEMENT} and {TREE}")
                if ANY_INIT.match(line) and rel not in INITIALIZE_OK:
                    problems.append(f"{rel}:{number}: initialize outside the frozen list")
                if ANY_IMPL.search(line) and rel not in IMPLEMENTED_BY_OK:
                    problems.append(f"{rel}:{number}: implemented_by outside the frozen list")
    return problems


def main() -> int:
    problems = check()
    if problems:
        print("compiled-tier freeze violated (see Statement.lean:466-472, 1125-1134, Tree.lean's compiled-tier block and CompiledTierCanary.lean):")
        print("\n".join("  " + p for p in problems))
        return 1
    print(f"compiled-tier freeze: {len(EXPECTED)} + {len(EXPECTED_TREE)} declarations in order, none elsewhere")
    return 0


if __name__ == "__main__":
    sys.exit(main())
