#!/bin/zsh
# Regenerate Vendor/ from the hybrid repo at COMMIT (default: the manifest's). Reads the hybrid build's
# reference tables (ilean_refs.py), runs Lean in the hybrid repo twice (closure, then open-namespace
# witnesses), one process at a time, then vendor.py.
# The hybrid repo's worktree must be at COMMIT with its build current (it is only read).
# Usage: tools/regenerate.sh HYBRID_REPO [COMMIT]
set -eu
HYB=${1:?hybrid repo}
HYB=${HYB:A}
HERE=${0:A:h}
EXT=${HERE:h}
COMMIT=${2:-$(python3 -c "import json;print(json.load(open('$EXT/Vendor/MANIFEST.json'))['source_commit'])" 2>/dev/null || echo HEAD)}
HEAD=$(git -C "$HYB" rev-parse HEAD)
[[ $(git -C "$HYB" rev-parse "$COMMIT") == "$HEAD" ]] || { echo "hybrid worktree is at $HEAD, not $COMMIT"; exit 1; }
[[ -z $(git -C "$HYB" status --porcelain) ]] || { echo "hybrid worktree is dirty"; exit 1; }
TMP=$(mktemp -d)
mkdir -p "$EXT/Vendor"
python3 "$HERE/ilean_refs.py" "$HYB" "$TMP/syn.tsv"
sed "s|{{CLOSURE_TSV}}|$TMP/closure.tsv|; s|{{SYN_TSV}}|$TMP/syn.tsv|" "$HERE/hybrid_closure.lean.in" > "$TMP/Closure.lean"
(cd "$HYB" && lake env lean "$TMP/Closure.lean")
python3 "$HERE/vendor.py" "$HYB" "$COMMIT" "$TMP/closure.tsv"
sed "s|{{OPENS_TSV}}|$EXT/Vendor/opens.tsv|; s|{{WITNESS_TSV}}|$TMP/witness.tsv|" \
  "$HERE/hybrid_witness.lean.in" > "$TMP/Witness.lean"
(cd "$HYB" && lake env lean "$TMP/Witness.lean")
python3 "$HERE/vendor.py" "$HYB" "$COMMIT" "$TMP/closure.tsv" "$TMP/witness.tsv"
# keep the inputs that determine the output (NEED/REF/IMP lines, DECL lines of vendored modules, witnesses)
python3 - "$TMP" "$EXT/Vendor" <<'EOF'
import sys
tmp, out = sys.argv[1:]
rows = [l.rstrip("\n").split("\t") for l in open(f"{tmp}/closure.tsv")]
mods = {r[1] for r in rows if r[0] == "NEED"}
seen = set()
keep = []
for r in sorted(rows):
    if r[0] == "NEED" or (r[0] == "DECL" and r[1] in mods):
        keep.append(r)
    elif r[0] == "REF":
        # vendor.py reads (module, module, part, part), and the constant of a same-module use
        k = (r[1], r[2], r[5], r[6], r[3] if r[1] == r[2] else "")
        if k not in seen:
            seen.add(k)
            keep.append(r)
    elif r[0] == "IMP":
        keep.append(r)
open(f"{out}/closure.tsv", "w").write("".join("\t".join(r) + "\n" for r in keep))
wit = [l for l in open(f"{tmp}/witness.tsv") if l.strip()]
open(f"{out}/witness.tsv", "w").write("".join(sorted(wit)))
EOF
rm -rf "$TMP"
echo "regenerated from $COMMIT"
