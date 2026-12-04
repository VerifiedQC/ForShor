#!/usr/bin/env python3
"""Lint for the files that hold the kernel forms of the tree route (the kernel-evaluability rule).

A quantity a generated module proves by `decide +kernel` has a specification form, a kernel form that is structural
recursion or explicit fuel, and a proved equality (`ForShor/ShorVerification/Submission/KernelRulesCanary.lean`
states the rule). The kernel forms live in the files listed in `KERNEL_FILES`. This refuses, in their code (not
their comments), what leaves `decide +kernel` stuck or slow, or moves a claim off the kernel:

    partial, opaque, unsafe, irreducible, @[implemented_by], @[extern], @[csimp], @[export], `open Classical`,
    Classical decidability instances, native_decide, ofReduceBool, set_option debug.*, Std.HashMap, IO.Ref,
    sorry, and `termination_by`/`decreasing_by` beyond a counted allowance (the specification forms only).

Adding a well-founded definition to one of these files is therefore a deliberate edit of `TERMINATION_ALLOWANCE`
here, reviewed with the file. Pure Python, runs in a fraction of a second:

    python3 scripts/check_kernel_rules.py            # exit 1 and a list of file:line on a violation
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
QC = "ForShor/ShorVerification/Implementation/QubitCount"
KERNEL_FILES = (
    f"{QC}/Proofs/TreeQubitsFast.lean",       # peakNeedF, widthCodeF, litsOfF, forceTables, bandsF
    f"{QC}/Proofs/TreeFullQubits.lean",       # fullPeakF
    f"{QC}/Proofs/TreeQubits.lean",           # peakNeedD
    f"{QC}/Proofs/Arith.lean",
    f"{QC}/Proofs/Budgets.lean",              # peakReserve and qftPeakOf are the specification forms (WF)
    "ForShor/ShorVerification/Implementation/PhaseProduct/TreeWidths.lean",
)
#: `termination_by` / `decreasing_by` lines allowed per file: the specification forms (counted on 2026-12-04, ca93410).
TERMINATION_ALLOWANCE = {f"{QC}/Proofs/Budgets.lean": 3}

BANNED = (
    ("partial", re.compile(r"\bpartial\s+(def|instance|theorem)\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("irreducible", re.compile(r"\birreducible(_def)?\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"@\[[^\]]*\b(extern|export)\b")),
    ("csimp", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("open Classical", re.compile(r"\bopen\b[^\n]*\bClassical\b")),
    ("Classical instance", re.compile(r"\bClassical\.(propDecidable|dec|decPred|decRel|decEq|decidable)\b")),
    ("native_decide", re.compile(r"\b(native_decide|ofReduceBool)\b|\bdecide\b[^\n]*(\+native|native\s*:=)")),
    ("debug option", re.compile(r"\bset_option\s+debug\.")),
    ("HashMap", re.compile(r"\b(Std\.)?HashMap\b")),
    ("IO.Ref", re.compile(r"\bIO\.(Ref|mkRef)\b")),
    ("sorry", re.compile(r"\bsorry\b")),
)
TERMINATION = re.compile(r"\b(termination_by|decreasing_by)\b")


def check(root: Path = ROOT, files=KERNEL_FILES, allowance=None) -> list[str]:
    """Violations as `file:line: what`, for the kernel files under `root`."""
    allowance = TERMINATION_ALLOWANCE if allowance is None else allowance
    problems = []
    for rel in files:
        path = root / rel
        if not path.is_file():
            problems.append(f"{rel}: listed in KERNEL_FILES but missing (renamed or moved: update this list and the canary)")
            continue
        lines = strip_comments(path.read_text(encoding="utf-8"))
        terminations = 0
        for number, line in enumerate(lines, 1):
            for what, pattern in BANNED:
                if pattern.search(line):
                    problems.append(f"{rel}:{number}: {what}: {line.strip()}")
            if TERMINATION.search(line):
                terminations += 1
        if terminations > allowance.get(rel, 0):
            problems.append(f"{rel}: {terminations} termination_by/decreasing_by lines, {allowance.get(rel, 0)} allowed "
                            f"(a kernel form is structural or fuel-based; a new specification form needs an allowance here)")
    return problems


def main() -> int:
    problems = check()
    if problems:
        print("kernel-evaluability rule violated (see KernelRulesCanary.lean):")
        print("\n".join("  " + p for p in problems))
        return 1
    print(f"kernel-evaluability lint: {len(KERNEL_FILES)} files clean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
