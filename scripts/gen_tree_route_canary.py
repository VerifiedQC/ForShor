#!/usr/bin/env python3
"""Regenerate or check the generated block of ForShor/ShorVerification/Submission/TreeRouteCanary.lean.

The block between the BEGIN/END GENERATED markers is the submissions verifier's own text for the shipped tree at
small n (`evaluation/tree_route/lean_modules.py`), with namespaces renamed, `#print axioms` turned into
`#assert_axioms` and finite heartbeats; the numerals come from its Python mirror (`export_v2.tree_overlay`). It is
produced, not typed:

    python3 scripts/gen_tree_route_canary.py --subs <forshor-submissions checkout> --check     # exit 1 on drift
    python3 scripts/gen_tree_route_canary.py --subs <forshor-submissions checkout> --update    # rewrite the block

Run `--check` at every verifier-pin move: a changed generator text then shows as a diff of this file instead of as
a first failure in a participant's run. Needs the submissions engine's Python environment (Qualtran etc.) because the
mirror imports it. Not run by CI (it needs the other repository); runs nothing in Lean.
"""
import argparse
import json
import re
import sys
from pathlib import Path

WIDTHS = (16, 32)                      # board widths of the generated copies
FULL = ((32, 16, 19, 34), (31, 16, 19, 34))   # (xW, dW, wW, sW) of the small full-board evaluations
HEARTBEATS = "20000000"
BEGIN = "-- BEGIN GENERATED (scripts/gen_tree_route_canary.py; the verifier's text, evaluation/tree_route/lean_modules.py)"
END = "-- END GENERATED"

P = "(Shor.ShorTreeSubmission.policy TreePolicySubmission.policy)"
T = "(Shor.ShorTreeSubmission.tree TreePolicySubmission.policy)"


def shipped_raw(subs: Path) -> dict:
    """`Shor.TreeDoc.raw` of the shipped TreePolicyTemplate, as the verifier's fixture records it."""
    return json.loads((subs / "evaluation/tree_route/fixtures/ref_mixed.json").read_text())["raw"]


def adapt(text: str, old: str, new: str) -> str:
    """Mechanical changes only: imports out, namespace renamed, `#print axioms` -> `#assert_axioms`, finite heartbeats."""
    out = []
    for line in text.splitlines():
        if line.startswith("import "):
            continue
        if line.startswith("#print axioms "):
            line = "#assert_axioms " + line[len("#print axioms "):]
        out.append(line)
    body = "\n".join(out).strip("\n") + "\n"
    body = re.sub(rf"\b{old}\b", new, body)
    return body.replace("set_option maxHeartbeats 0 in", f"set_option maxHeartbeats {HEARTBEATS} in")


def generated(subs: Path) -> str:
    sys.path.insert(0, str(subs / "evaluation"))
    from tree_route import lean_modules                      # noqa: E402
    from export_v2 import tree_overlay                       # noqa: E402
    raw = shipped_raw(subs)
    blocks = [BEGIN, "", f"/-! ### `TreePolicyAudit` -/", "",
              adapt(lean_modules.audit_source(raw), "TreePolicyAudit", "TreeRouteCanary.Audit")]
    for n in WIDTHS:
        extra = tree_overlay.price_pp(raw, n, [0.01])["qubits"] - 2 * n
        code = tree_overlay.width_code(raw, n)
        blocks += [f"/-! ### `TreePolicyQubits` and `TreePolicyWidths` at n = {n} (extra qubits {extra}) -/", "",
                   adapt(lean_modules.qubits_source(n, extra), "TreePolicyQubits", f"TreeRouteCanary.Qubits{n}"),
                   adapt(lean_modules.widths_source(n, code), "TreePolicyWidths", f"TreeRouteCanary.Widths{n}")]
        blocks.append(spec_forms(n, code))
    blocks.append(full_forms())
    blocks.append(END)
    return "\n".join(blocks) + "\n"


def spec_forms(n: int, code: list) -> str:
    literal = "[" + ", ".join(map(str, code)) + "]"
    return f"""/-! ### The forced forms against the other forms of the same numbers (n = {n}) -/

namespace TreeRouteCanary

set_option maxHeartbeats {HEARTBEATS} in
/-- `peakNeedF` over the forced tables equals the earlier kernel form of `peakNeed` (`peakNeedD`, `Policy.compile`). -/
theorem peakNeedF_vs_D{n} :
    Shor.Tree.forceTables (Shor.Tree.litsOfF {P})
      (fun L => Shor.Tree.peakNeedF {P} L {T} {n} {n})
    = Shor.Tree.peakNeedD {P} (Shor.Policy.compile {P}) {T} {n} {n} := by
  decide +kernel

set_option maxHeartbeats {HEARTBEATS} in
/-- The specification `widthCode` itself, evaluated, equals the code the verifier checks `widthCodeF` against. -/
theorem widthCode_spec{n} : Shor.Tree.widthCode {P} {T} {n} {n} = {literal} := by
  decide +kernel

end TreeRouteCanary

#assert_axioms TreeRouteCanary.peakNeedF_vs_D{n}
#assert_axioms TreeRouteCanary.widthCode_spec{n}
"""


def full_forms() -> str:
    out = ["""/-! ### The full-board form at reduced widths

`TreePolicyFullQubits` evaluates `Shor.Tree.fullPeakF` at the 2048-bit reference widths (2048, 2347, 4398), which is
the verifier's heaviest stage. Here the same function is evaluated at small widths and compared with the same
budget built from `peakNeedD`: the shape (forced tables, `peakNeedF`, `qftPeakF`, `sitePeakU`, the default balanced
rule) is exercised, the 2048-bit numerals are not. -/

namespace TreeRouteCanary
"""]
    for xw, dw, ww, sw in FULL:
        out.append(f"""
set_option maxHeartbeats {HEARTBEATS} in
theorem fullPeakF_vs_D{xw} :
    Shor.Tree.forceTables (Shor.Tree.litsOfF {P})
      (fun L => Shor.Tree.fullPeakF {P} L {T} {xw} {dw} {ww} {sw})
    = _root_.Shor.orderFindingPeakWith {P}.negation
        (fun wx _ wz _ => _root_.Shor.sitePeakU
          (Shor.Tree.peakNeedD {P} (Shor.Policy.compile {P}) {T}) Shor.Balanced.defaultRule wx wz)
        (fun m => _root_.Shor.qftPeakF (Shor.Tree.peakNeedD {P} (Shor.Policy.compile {P}) {T}) (m + 1) m m)
        {xw} {dw} 0 {ww} 0 {sw} 0 := by
  decide +kernel
""")
    out.append("\nend TreeRouteCanary\n")
    out += [f"\n#assert_axioms TreeRouteCanary.fullPeakF_vs_D{xw}" for xw, *_ in FULL]
    return "".join(out)


CANARY = Path(__file__).resolve().parents[1] / "ForShor/ShorVerification/Submission/TreeRouteCanary.lean"


def splice(text: str, block: str) -> str:
    a, b = text.index(BEGIN), text.index(END) + len(END)
    return text[:a] + block.rstrip("\n") + text[b:]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--subs", required=True, type=Path, help="forshor-submissions checkout")
    ap.add_argument("--file", type=Path, default=CANARY)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--update", action="store_true")
    group.add_argument("--check", action="store_true")
    args = ap.parse_args()
    have = args.file.read_text(encoding="utf-8")
    want = splice(have, generated(args.subs))
    if args.update:
        args.file.write_text(want, encoding="utf-8", newline="\n")
        print(f"updated {args.file}" if want != have else "already up to date")
        return 0
    if want != have:
        import difflib
        sys.stdout.writelines(difflib.unified_diff(have.splitlines(True), want.splitlines(True), "committed", "regenerated"))
        return 1
    print("canary matches the verifier's generator")
    return 0


if __name__ == "__main__":
    sys.exit(main())
