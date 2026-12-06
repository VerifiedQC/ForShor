#!/usr/bin/env python3
"""Tests for the small CI helpers (stdlib only; run: python3 scripts/test_ci_scripts.py)."""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ci_classify_paths as cp  # noqa: E402
import ci_memwatch as mw  # noqa: E402


def write(path, text):
    with open(path, "w") as f:
        f.write(text)


def read(path):
    with open(path) as f:
        return f.read()


class Classify(unittest.TestCase):
    def test_docs_only(self):
        for ps in (["docs/index.html"], ["docs/data/graph.js", "docs/phasetripleproduct/index.html"],
                   ["README.md"], ["ForShor/Emit/README.md", "docs/x.js"],
                   ["efficient_tables/lean/A.lean", "efficient_tables/REPRODUCING.md"],
                   [".github/workflows/efficient-tables.yml"], ["CITATION.cff", "LICENSE"]):
            self.assertFalse(cp.classify(ps), ps)

    def test_lean_relevant(self):
        for ps in (["ForShor/Emit/Tests.lean"], ["hybrid/Hybrid/A.lean"], ["lakefile.lean"],
                   ["lake-manifest.json"], ["lean-toolchain"], ["ForShor.lean"], ["policy.json"],
                   ["scripts/AxiomCheck.lean"], ["scripts/gen_docs_graph.py"],
                   [".github/workflows/ci.yml"], ["docs/a.html", "ForShor/A.lean"],
                   ["efficient_tables/a.md", "lakefile.lean"], ["somethingnew/x"]):
            self.assertTrue(cp.classify(ps), ps)

    def test_failsafe(self):
        self.assertTrue(cp.classify([]))           # nothing listed: cannot tell
        self.assertTrue(cp.classify([""]))
        self.assertTrue(cp.classify(["docs/../ForShor/A.md.lean"]))
        self.assertTrue(cp.classify(["x/../lakefile.lean"]))
        self.assertTrue(cp.classify(["notes.md.lean"]))
        self.assertTrue(cp.classify(["docsx/a.html"]))     # prefix is `docs/`, not `docs`
        self.assertTrue(cp.classify(["efficient_tablesX/a"]))
        self.assertTrue(cp.classify(["a/../b.md"]))        # `..` component: not trusted

    def test_cli_nul_and_newline(self):
        script = os.path.join(HERE, "ci_classify_paths.py")
        run = lambda data, *a: subprocess.run([sys.executable, "-I", script, *a], input=data,
                                              capture_output=True).stdout.decode().strip()
        self.assertEqual(run(b"docs/a\0README.md\0", "-0"), "lean=false")
        self.assertEqual(run(b"docs/a\0ForShor/A.lean\0", "-0"), "lean=true")
        self.assertEqual(run(b"docs/a\nREADME.md\n"), "lean=false")
        self.assertEqual(run(b""), "lean=true")
        # a name with a newline in it is one path under -0, not two docs paths
        self.assertEqual(run(b"docs/a\nForShor/A.lean\0", "-0"), "lean=false")  # starts with docs/
        self.assertEqual(run(b"ForShor/a\ndocs/b\0", "-0"), "lean=true")


MEMINFO = """MemTotal:       16374148 kB
MemFree:         1000000 kB
MemAvailable:    9000000 kB
AnonPages:       7000000 kB
SwapFree:              0 kB
"""
PS = """ 5000000 lean            lean -DmaxHeartbeats=3000000 /x/A.lean
 3000000 lean            lean /x/B.lean
  200000 lake            lake build PolicyNumeralsExact
  100000 bash            bash -e step.sh
"""


class MemWatch(unittest.TestCase):
    def test_sample(self):
        row = mw.sample(MEMINFO, PS, now=1700000000)
        self.assertEqual(len(row), len(mw.COLUMNS))
        self.assertEqual(row[:6], ["1700000000", "16374148", "9000000", "7000000", "0", "2"])
        self.assertEqual(row[6:9], ["lean:5000000", "lean:3000000", "lake:200000"])
        self.assertEqual(row[9], "build PolicyNumeralsExact")

    def test_sample_degenerate(self):
        row = mw.sample("", "", now=1)
        self.assertEqual(len(row), len(mw.COLUMNS))
        self.assertEqual(row[5], "0")
        self.assertEqual(mw.sample(MEMINFO, " 10 bash bash", now=1)[6:9], ["bash:10", "", ""])

    def test_watch_and_summarize(self):
        with tempfile.TemporaryDirectory() as d:
            mi = os.path.join(d, "meminfo")
            out = os.path.join(d, "out.tsv")
            write(mi, MEMINFO)
            mw.watch(out, 0.05, 0.3, meminfo_path=mi)       # runs against the real `ps`
            lines = read(out).splitlines()
            self.assertEqual(lines[0].split("\t"), list(mw.COLUMNS))
            self.assertGreaterEqual(len(lines), 3)
            # summarize on a hand-written file: two lake commands, check the peaks
            f2 = os.path.join(d, "two.tsv")
            rows = [mw.sample(MEMINFO, PS, now=1),
                    mw.sample(MEMINFO.replace("7000000", "9500000").replace("9000000", "2000000"), PS, now=2),
                    mw.sample(MEMINFO, " 1 bash bash", now=3)]
            write(f2, "\t".join(mw.COLUMNS) + "\n" + "\n".join("\t".join(r) for r in rows) + "\n")
            summ = mw.summarize(f2)
            self.assertEqual(len(summ), 2)
            exact = [s for s in summ if "PolicyNumeralsExact" in s][0]
            self.assertIn("samples=2", exact)
            self.assertIn("peak_anon_mb=9277", exact)       # 9500000 kB // 1024
            self.assertIn("min_available_mb=1953", exact)   # 2000000 kB // 1024
            self.assertIn("max_lean_procs=2", exact)


class Heartbeats(unittest.TestCase):
    def run_guard(self, text, name="A.lean"):
        with tempfile.TemporaryDirectory() as d:
            write(os.path.join(d, name), text)
            return subprocess.run(["bash", os.path.join(HERE, "check_finite_heartbeats.sh"), d],
                                  capture_output=True, text=True).returncode

    def test_refuses_unlimited(self):
        self.assertEqual(self.run_guard("set_option maxHeartbeats 0 in\ntheorem a : True := trivial\n"), 1)
        self.assertEqual(self.run_guard("set_option maxHeartbeats 0\n"), 1)
        self.assertEqual(self.run_guard('moreLeanArgs := #["-DmaxHeartbeats=0"]\n', "lakefile.lean"), 1)

    def test_accepts_finite(self):
        for t in ("set_option maxHeartbeats 4000000 in\n", "set_option maxHeartbeats 100000 in\n",
                  "set_option maxHeartbeats 200000\n", "set_option maxHeartbeats 30000000 in\n",
                  'moreLeanArgs := #["-DmaxHeartbeats=3000000"]\n', "-- maxHeartbeats 0 in a comment-free word\n",
                  "{ fileName := \"x\", maxHeartbeats := 0 }\n"):
            self.assertEqual(self.run_guard(t), 0, t)

    def test_repo_is_clean(self):
        root = os.path.dirname(HERE)
        paths = [os.path.join(root, p) for p in ("ForShor", "hybrid", "scripts", "lakefile.lean")]
        r = subprocess.run(["bash", os.path.join(HERE, "check_finite_heartbeats.sh"), *paths],
                           capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
