#!/usr/bin/env python3
"""Check the shipped templates' exact stdout against the pre-refactor coherent baseline.

Captured at a31848a with `lake exe forshor_policy_submission` (plain and
`--balanced`) and `lake exe forshor_ptp_policy_submission`. The hashes include
the newline, the submission envelope and all of its IR; don't rebaseline for
semiclassical-only changes.

The PTP hash was re-recorded at c5c1a0f: the output gained only the
`checks.grow_shift_fit` entry (PTPPolicySubmission.grow_shifts_fit); with
that entry removed it is byte-identical to the a31848a baseline.
"""
import hashlib
import sys

EXPECTED = {
    "policy": "dcac12605eaa7d711c02b18006529be6579b2384fe2a9733fcf6bdba868f4e47",
    "balanced": "24e3e3c5c6f1aca793ec61ed942244302604f462110bf9cf023b0348e11ca5b2",
    "ptp": "e0814528bd0a02cccc862482e9571c6ad84fa951a19af27580f9b64199dd7193",
}

if len(sys.argv) != 2 or sys.argv[1] not in EXPECTED:
    sys.exit("usage: check_coherent_policy_output.py {policy|balanced|ptp} < output.json")

mode = sys.argv[1]
actual = hashlib.sha256(sys.stdin.buffer.read()).hexdigest()
if actual != EXPECTED[mode]:
    sys.exit(f"{mode} output changed: expected SHA-256 {EXPECTED[mode]}, got {actual}")
print(f"{mode} output matches the coherent baseline")
