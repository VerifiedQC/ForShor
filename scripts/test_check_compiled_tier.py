#!/usr/bin/env python3
"""Tests of `check_compiled_tier.py`, with the mutation each rule is meant to catch.

    python3 scripts/test_check_compiled_tier.py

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
import check_compiled_tier as tier  # noqa: E402

REAL = Path(__file__).resolve().parents[1]


class Scratch(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        for rel in (tier.STATEMENT, tier.TREE):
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


class CompiledTier(Scratch):
    S = tier.STATEMENT

    def test_control_real_repo(self):
        self.assertEqual(tier.check(REAL), [])
        self.assertEqual(tier.check(self.root), [])

    def test_sequence_found_in_order(self):
        text = (REAL / self.S).read_text(encoding="utf-8")
        self.assertEqual(tuple(tier.sequence(tier.strip_comments(text))), tier.EXPECTED)

    def test_csimp_moved_before_its_memo_is_caught(self):
        """The order the comments rely on: the csimp lemma of `reserveNeed` after `reserveNeedMemoImpl`."""
        def move(s):
            lemma = s[s.index("@[csimp] theorem reserveNeed_eq_fast"):]
            lemma = lemma[:lemma.index("cases P.widthRule <;> rfl\n") + len("cases P.widthRule <;> rfl\n")]
            s = s.replace(lemma, "")
            marker = "initialize reserveNeedCache"
            return s.replace(marker, lemma + "\n" + marker, 1)
        self.edit(self.S, move)
        self.assertTrue(any("differ from the frozen sequence" in p for p in tier.check(self.root)))

    def test_memo_removed_or_renamed_is_caught(self):
        self.edit(self.S, lambda s: s.replace("@[implemented_by exactWidthMemoImpl]", "", 1))
        self.assertTrue(any("frozen sequence" in p for p in tier.check(self.root)))
        self.reset()
        self.edit(self.S, lambda s: s.replace("reserveNeedMemoImpl", "reserveNeedMemoImpl2"))
        self.assertTrue(any("frozen sequence" in p for p in tier.check(self.root)))

    T = tier.TREE

    def test_tree_sequence_found_in_order(self):
        text = (REAL / self.T).read_text(encoding="utf-8")
        self.assertEqual(tuple(tier.sequence(tier.strip_comments(text))), tier.EXPECTED_TREE)

    def test_tree_csimp_moved_before_its_memo_is_caught(self):
        """The order the comments rely on: the csimp lemma of the tree's `reserveNeed` after `reserveNeedMemoImpl`."""
        def move(s):
            start = s.index("@[csimp] theorem reserveNeed_eq_memo")
            lemma = s[start:s.index("rfl\n", start) + len("rfl\n")]
            s = s.replace(lemma, "")
            marker = "initialize treeReserveNeedCache"
            return s.replace(marker, lemma + "\n" + marker, 1)
        self.edit(self.T, move)
        self.assertTrue(any("differ from the frozen sequence" in p and "Tree.lean" in p for p in tier.check(self.root)))

    def test_tree_memo_removed_renamed_or_added_to_is_caught(self):
        self.edit(self.T, lambda s: s.replace("@[implemented_by reserveNeedMemoImpl]", "", 1))
        self.assertTrue(any("Tree.lean: compiled-tier declarations differ" in p for p in tier.check(self.root)))
        self.reset()
        self.edit(self.T, lambda s: s.replace("treeReserveNeedCache", "treeReserveNeedCache2"))
        self.assertTrue(any("Tree.lean: compiled-tier declarations differ" in p for p in tier.check(self.root)))
        self.reset()
        self.append(self.T, "@[csimp] theorem extra : @a = @b := rfl")
        self.assertTrue(any("Tree.lean: compiled-tier declarations differ" in p for p in tier.check(self.root)))

    def test_csimp_elsewhere_is_caught(self):
        other = self.root / "ForShor/ShorVerification/Implementation/Other.lean"
        other.write_text("@[csimp] theorem x : @a = @b := rfl\n", encoding="utf-8")
        self.assertTrue(any("Other.lean:1: @[csimp]" in p for p in tier.check(self.root)))

    def test_implemented_by_and_initialize_elsewhere_are_caught(self):
        other = self.root / "ForShor/ShorVerification/Implementation/Other.lean"
        other.write_text("@[implemented_by f] def g : Nat := 0\ninitialize cache : IO.Ref Nat ← IO.mkRef 0\n",
                         encoding="utf-8")
        problems = tier.check(self.root)
        self.assertTrue(any("implemented_by outside" in p for p in problems), problems)
        self.assertTrue(any("initialize outside" in p for p in problems), problems)

    def test_mentions_in_comments_elsewhere_are_not_code(self):
        other = self.root / "ForShor/ShorVerification/Implementation/Other.lean"
        other.write_text("/-- uses `@[csimp]`, `@[implemented_by f]`\ninitialize x -/\n-- @[csimp]\ndef g : Nat := 0\n",
                         encoding="utf-8")
        self.assertEqual(tier.check(self.root), [])

    def test_statement_missing(self):
        (self.root / self.S).unlink()
        self.assertTrue(any("missing" in p for p in tier.check(self.root)))


if __name__ == "__main__":
    unittest.main(verbosity=2)
