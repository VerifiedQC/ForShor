#!/usr/bin/env python3
"""Cross-check the vendored hybrid excerpts against the hybrid repo at the recorded commit.

Text check (default): for every file of `Vendor/MANIFEST.json`
  1. the source file at the recorded commit has the recorded sha256;
  2. the vendored file is, byte for byte, the header + import block + options + the recorded source
     line ranges (verbatim, in order), and has the recorded sha256;
  3. every import is a vendored module of the manifest, `Vendor/Namespaces.lean`, or an external
     (non-hybrid) module; the module renames match the file paths;
  4. no other `.lean` file exists under `Vendor/`; `Vendor.lean` imports exactly the manifest's emitter
     modules and `DriverProofs.lean` exactly its driver-proof modules (`part`); `Vendor/Namespaces.lean`
     declares exactly the recorded namespaces and nothing else;
  5. `Block.lean`'s `vendorCommit` (printed in the `hybrid` block) is the manifest's commit.

Semantic check (`--semantic`, runs Lean twice, one process at a time): every constant defined in a
vendored module has a source constant of the same name (private names mapped to the source module)
with the same kind, universe parameters and type fingerprint, and, for definitions, the same value
fingerprint; every recorded needed declaration is present; every external import of a vendored
module is inside the source module's own import closure (so the vendored file sees no external
module the source did not).

Usage: crosscheck_vendor.py HYBRID_REPO [--semantic] [--keep DIR]
Exit status 0 iff every check passes.
"""
import hashlib
import re
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
EXT_ROOT = os.path.dirname(HERE)
REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(EXT_ROOT)))
VENDOR_DIR = os.path.join(EXT_ROOT, "Vendor")
VENDOR_PREFIX = "ForShor.Extensions.HRSHybrid.Vendor"
# Theorems Lean realizes on demand (equation, congruence and simp-auxiliary lemmas, abstracted proofs):
# which module realizes them first, and their `_simp_n` numbering, depend on elaboration order, not
# on the source text. They are proof-only constants; a vendored definition that names one is still
# compared by value, and the theorem itself is kernel-checked in the ForShor build.
AUX_THM = re.compile(r"\.(eq_\d+|eq_def|congr_simp|_simp_\d+|proof_\d+)$")
# Auxiliary constants Lean generates and numbers per file (matchers, `_proof_n`, `_simp_n_m`, sparse
# `casesOn`s, splitters): which number a vendored file gives them depends on what else it declares.
# fingerprint.lean.in compares them by content where they are used; by name they are not compared.
AUX_ANY = re.compile(r"\.(match_\d+|_proof_\d+(_\d+)*|proof_\d+|_simp_\d+(_\d+)*|_sparseCasesOn_\d+|"
                     r"splitter|else_eq|eq_\d+|eq_def|congr_simp)$")

HYBRID_ROOTS_EXTERNAL = ("ForShor", "Mathlib", "Init", "Lean", "Std", "Batteries", "Aesop", "Qq",
                         "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Lake")


def sha(b):
    return hashlib.sha256(b).hexdigest()


def fail(errors, msg):
    errors.append(msg)
    print("FAIL", msg)


def text_check(hybrid, man):
    errors = []
    commit = man["source_commit"]
    vmods = {f["vendored_module"] for f in man["files"]}
    ns_mod = man["namespaces_module"]["module"]
    for f in man["files"]:
        raw = subprocess.run(["git", "-C", hybrid, "show", f"{commit}:{f['source_path']}"],
                             check=True, capture_output=True).stdout
        if sha(raw) != f["source_sha256"]:
            fail(errors, f"{f['source_path']}: source sha256 differs at {commit}")
            continue
        src = raw.decode("utf-8").splitlines(keepends=True)
        if len(src) != f["source_line_count"]:
            fail(errors, f"{f['source_path']}: line count differs")
        body = []
        for a, b in f["kept_lines"]:
            if not (1 <= a <= b <= len(src)):
                fail(errors, f"{f['source_path']}: kept range {a}-{b} out of bounds")
                continue
            body.extend(src[a - 1:b])
        if any(l.startswith("import ") for l in body):
            fail(errors, f"{f['vendored_path']}: an import line among the verbatim lines")
        imports = [i + "\n" for i in f["imports"]]
        opt = [o + "\n" for o in f["options"]]
        expect = "".join(f["header"] + imports + ["\n"] + opt + (["\n"] if opt else []) + body)
        path = os.path.join(REPO_ROOT, f["vendored_path"])
        actual = open(path, "rb").read()
        if actual != expect.encode("utf-8"):
            fail(errors, f"{f['vendored_path']}: differs from the reconstruction")
        if sha(actual) != f["vendored_sha256"]:
            fail(errors, f"{f['vendored_path']}: vendored sha256 differs from the manifest")
        renames = man["module_renames"] if f.get("part", "emitter") == "emitter" \
            else man.get("driver_module_renames", {})
        if renames.get(f["source_module"]) != f["vendored_module"]:
            fail(errors, f"{f['source_module']}: rename table disagrees")
        if os.path.join(*f["vendored_module"].split(".")) + ".lean" != f["vendored_path"]:
            fail(errors, f"{f['vendored_module']}: path does not match the module name")
        if f"`{f['source_module']}`" not in f["header"][0] or commit not in f["header"][0]:
            fail(errors, f"{f['vendored_path']}: header does not name the source module and commit")
        for i in f["imports"]:
            m = i.split()[1]
            if m in vmods or m == ns_mod:
                continue
            if m.split(".")[0] not in HYBRID_ROOTS_EXTERNAL:
                fail(errors, f"{f['vendored_path']}: import {m} is neither vendored nor external")
    # namespaces module
    nm = man["namespaces_module"]
    path = os.path.join(REPO_ROOT, *nm["module"].split(".")) + ".lean"
    text = open(path, "rb").read()
    lines = text.decode("utf-8").splitlines()
    decls = [l for l in lines if not l.startswith("--")]
    expect = [x for ns in nm["namespaces"] for x in (f"namespace {ns}", f"end {ns}")]
    if decls != expect or sha(text) != nm["sha256"]:
        fail(errors, "Vendor/Namespaces.lean is not exactly the recorded namespace declarations")
    # no stray files, umbrella exact
    listed = {f["vendored_path"] for f in man["files"]} | {
        os.path.relpath(path, REPO_ROOT)}
    for dp, _, fs in os.walk(VENDOR_DIR):
        for x in fs:
            if x.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dp, x), REPO_ROOT)
                if rel not in listed:
                    fail(errors, f"{rel}: not in the manifest")
    for umbrella, part in (("Vendor.lean", "emitter"), ("DriverProofs.lean", "driver")):
        want = [f"import {f['vendored_module']}" for f in man["files"] if f.get("part", "emitter") == part]
        path = os.path.join(EXT_ROOT, umbrella)
        if not want and not os.path.exists(path):
            continue
        umb = open(path, encoding="utf-8").read().splitlines() if os.path.exists(path) else []
        if [l for l in umb if l.startswith("import ")] != want:
            fail(errors, f"{umbrella} does not import exactly the manifest's {part} modules")
    # the commit the emitted block names is the manifest's
    blk = open(os.path.join(EXT_ROOT, "Block.lean"), encoding="utf-8").read()
    m = re.search(r'def vendorCommit : String := "([0-9a-f]+)"', blk)
    if not m or m.group(1) != commit:
        fail(errors, "Block.lean's vendorCommit is not the manifest's source commit")
    n_kept = sum(f["kept_line_count"] for f in man["files"])
    n_src = sum(f["source_line_count"] for f in man["files"])
    print(f"text check: {len(man['files'])} files, {n_kept} verbatim lines of {n_src} source lines, "
          f"{len(errors)} failures")
    return errors


def run_lean(cwd, path, log):
    r = subprocess.run(["lake", "env", "lean", path], cwd=cwd, capture_output=True, text=True)
    with open(log, "w") as fh:
        fh.write(r.stdout + r.stderr)
    if r.returncode != 0:
        sys.exit(f"lean failed in {cwd} (log {log}):\n{(r.stdout + r.stderr)[-3000:]}")


def lean_list(pairs):
    return "[" + ", ".join(f"(`{a}, `{b})" for a, b in pairs) + "]"


def semantic_check(hybrid, man, keep):
    errors = []
    tmpl = open(os.path.join(HERE, "fingerprint.lean.in"), encoding="utf-8").read()
    work = keep or tempfile.mkdtemp(prefix="hrs_vendor_fp_")
    os.makedirs(work, exist_ok=True)
    src_pairs = sorted({(f["source_module"], f["source_module"]) for f in man["files"]})
    ven_pairs = [(f["vendored_module"], f["source_module"]) for f in man["files"]]
    # import-closure check, in the hybrid environment
    ext_pairs = sorted({(f["source_module"], i.split()[1]) for f in man["files"] for i in f["imports"]
                        if i.split()[1].split(".")[0] in HYBRID_ROOTS_EXTERNAL
                        and not i.split()[1].startswith(VENDOR_PREFIX)})
    extra = (
        "partial def closureOf (env : Environment) (m : Name) : StateM NameSet Unit := do\n"
        "  if (← get).contains m then return\n"
        "  modify (·.insert m)\n"
        "  let some i := env.getModuleIdx? m | return\n"
        "  for imp in env.header.moduleData[i.toNat]!.imports do closureOf env imp.module\n\n"
        "elab \"#importClosure\" : command => do\n"
        "  let env ← getEnv\n"
        "  let mut bad : Array String := #[]\n"
        f"  for line in ← IO.FS.lines \"{work}/ext_pairs.tsv\" do\n"
        "    let f := line.splitOn \"\\t\"\n"
        "    if f.length != 2 then continue\n"
        "    let (src, ext) := (f[0]!.toName, f[1]!.toName)\n"
        "    let ((), cl) := (closureOf env src).run {}\n"
        "    if !cl.contains ext then bad := bad.push s!\"{src}\\t{ext}\"\n"
        f"  IO.FS.writeFile \"{work}/closure_violations.tsv\" (String.intercalate \"\\n\" bad.toList)\n"
        "  logInfo m!\"external imports outside the source closure: {bad.size}\"\n\n"
        "#importClosure\n")
    hyb_lean = tmpl.replace("{{IMPORTS}}", "\n".join(f"import {m}" for m, _ in src_pairs)) \
        .replace("{{MODULES}}", lean_list(src_pairs)) \
        .replace("{{OUT}}", f"{work}/source.tsv").replace("{{EXTRA}}", extra)
    umbrellas = ["import ForShor.Extensions.HRSHybrid.Vendor"] + \
        (["import ForShor.Extensions.HRSHybrid.DriverProofs"]
         if any(f.get("part") == "driver" for f in man["files"]) else [])
    ven_lean = tmpl.replace("{{IMPORTS}}", "\n".join(umbrellas)) \
        .replace("{{MODULES}}", lean_list(ven_pairs)) \
        .replace("{{OUT}}", f"{work}/vendored.tsv").replace("{{EXTRA}}", "")
    open(f"{work}/ext_pairs.tsv", "w").write("".join(f"{a}\t{b}\n" for a, b in ext_pairs))
    open(f"{work}/SourceFP.lean", "w").write(hyb_lean)
    open(f"{work}/VendoredFP.lean", "w").write(ven_lean)
    run_lean(hybrid, f"{work}/SourceFP.lean", f"{work}/source.log")
    run_lean(REPO_ROOT, f"{work}/VendoredFP.lean", f"{work}/vendored.log")

    def load(p):
        d = {}
        for line in open(p, encoding="utf-8"):
            f = line.rstrip("\n").split("\t")
            if len(f) == 6:
                d[(f[0], f[1])] = tuple(f[2:])
        return d
    src = load(f"{work}/source.tsv")
    ven = load(f"{work}/vendored.tsv")
    aux_only = 0
    for k, v in sorted(ven.items()):
        if (k not in src or src[k] != v) and (v[0] == "thm" and AUX_THM.search(k[1]) or AUX_ANY.search(k[1])):
            aux_only += 1
            continue
        if k not in src:
            fail(errors, f"vendored constant {k[1]} ({k[0]}) has no source constant")
        elif src[k] != v:
            fail(errors, f"vendored constant {k[1]} ({k[0]}) differs: {v} vs source {src[k]}")
        if v[0] == "axiom":
            fail(errors, f"vendored constant {k[1]} is an axiom")
    for f in man["files"]:
        for n in f["declarations"]:
            if (f["source_module"], n) not in ven and not AUX_THM.search(n) and not AUX_ANY.search(n):
                fail(errors, f"needed declaration {n} missing from {f['vendored_module']}")
    viol = open(f"{work}/closure_violations.tsv").read().split()
    if viol:
        fail(errors, f"external imports outside the source closure: {viol}")
    kinds = {}
    for v in ven.values():
        kinds[v[0]] = kinds.get(v[0], 0) + 1
    print(f"semantic check: {len(ven)} vendored constants ({kinds}) against {len(src)} source "
          f"constants ({aux_only} auxiliary constants compared by content where used, not by name); "
          f"{len(ext_pairs)} external imports inside the source closure; "
          f"{len(errors)} failures (work dir {work})")
    return errors


def main():
    args = sys.argv[1:]
    if not args:
        sys.exit(__doc__)
    hybrid = args[0]
    keep = None
    if "--keep" in args:
        keep = os.path.abspath(args[args.index("--keep") + 1])
    man = json.load(open(os.path.join(VENDOR_DIR, "MANIFEST.json"), encoding="utf-8"))
    errors = text_check(hybrid, man)
    if "--semantic" in args:
        errors += semantic_check(hybrid, man, keep)
    print("CROSSCHECK", "PASS" if not errors else f"FAIL ({len(errors)})")
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
