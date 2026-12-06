#!/usr/bin/env python3
"""Tests of `check_kernel_rules.py`, with the mutation each token rule is meant to catch.

    python3 scripts/test_check_kernel_rules.py

Each test builds a scratch tree holding copies of the real files, applies one edit, and runs the checker on it. The
controls (the unedited copies, and edits that only touch comments) must pass; every other edit must fail with a
message naming it.
"""
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kernel_rules as rules  # noqa: E402

REAL = Path(__file__).resolve().parents[1]
TQF = rules.KERNEL_FILES[0]
BUDGETS = f"{rules.QC}/Proofs/Budgets.lean"


class Scratch(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        for rel in rules.KERNEL_FILES:
            (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(REAL / rel, self.root / rel)

    def tearDown(self):
        self.tmp.cleanup()

    def reset(self):
        self.tearDown()
        self.setUp()

    def edit(self, rel, fn):
        path = self.root / rel
        path.write_text(fn(path.read_text(encoding="utf-8")), encoding="utf-8")

    def append(self, rel, text):
        self.edit(rel, lambda s: s + "\n" + text + "\n")


class KernelRules(Scratch):
    def test_control_real_files_clean(self):
        self.assertEqual(rules.check(REAL), [])
        self.assertEqual(rules.check(self.root), [])

    def test_every_banned_token_is_caught(self):
        samples = {
            "partial": "partial def loop (n : Nat) : Nat := loop n",
            "opaque": "opaque secret : Nat",
            "unsafe": "unsafe def f : Nat := 0",
            "irreducible": "@[irreducible] def g : Nat := 0",
            "implemented_by": "@[implemented_by g] def h : Nat := 0",
            "extern": '@[extern "lean_foo"] def i : Nat := 0',
            "csimp": "@[csimp] theorem j : @h = @h := rfl",
            "open Classical": "open Classical in def k : Nat := 0",
            "Classical instance": "def l := Classical.propDecidable True",
            "native_decide": "example : 1 = 1 := by native_decide",
            "debug option": "set_option debug.skipKernelTC true in example : 1 = 1 := rfl",
            "HashMap": "def m : Std.HashMap Nat Nat := {}",
            "IO.Ref": "def n : IO (IO.Ref Nat) := IO.mkRef 0",
            "sorry": "example : 1 = 1 := sorry",
        }
        self.assertEqual(set(samples), {name for name, _ in rules.BANNED})
        for name, line in samples.items():
            with self.subTest(token=name):
                self.reset()
                self.append(TQF, line)
                problems = rules.check(self.root)
                self.assertTrue(any(f"{name}:" in p and TQF in p for p in problems), problems)

    def test_comments_are_not_code(self):
        self.append(TQF, "-- partial def x, native_decide, open Classical, sorry\n"
                         "/- opaque z\n   /- nested unsafe -/ still comment: @[csimp] -/\n"
                         "/-- doc: termination_by n, Std.HashMap -/\ndef ok : Nat := 0")
        self.assertEqual(rules.check(self.root), [])

    def test_termination_allowance(self):
        self.append(TQF, "def w (n : Nat) : Nat := n\ntermination_by n")
        self.assertTrue(any("termination_by" in p and TQF in p for p in rules.check(self.root)))
        self.reset()
        self.append(BUDGETS, "termination_by n")          # a 4th line in Budgets exceeds its allowance of 3
        self.assertTrue(any("termination_by" in p and "Budgets" in p for p in rules.check(self.root)))
        self.reset()
        self.edit(BUDGETS, lambda s: s.replace("termination_by n => n", "", 1))   # fewer is fine
        self.assertEqual(rules.check(self.root), [])

    def test_missing_file(self):
        (self.root / TQF).unlink()
        self.assertTrue(any("missing" in p for p in rules.check(self.root)))


if __name__ == "__main__":
    unittest.main(verbosity=2)
