#!/usr/bin/env python3
"""Generate `Submission/MenuRules.lean` from the three check files: one `(theorem, message, value)` per build-time rule
the check states over the template's resolved values, with the resolved constants replaced by a cell's fields.
Usage: gen_rules.py WBROOT OUTFILE"""
import re, sys, glob, os
root, out = sys.argv[1], sys.argv[2]
S = root + '/ForShor/ShorVerification/Submission/'
msgs = {}
for f in glob.glob(root + '/ForShor/ShorVerification/**/*.lean', recursive=True):
    t = open(f).read()
    for m in re.finditer(r'elab\s+"([a-z0-9_]+)"\s*:\s*tactic\s*=>\s*_root_\.Shor\.kernelOrRefuse\s*\n?\s*((?:s!)?"(?:[^"\\]|\\.)*")', t):
        msgs[m.group(1)] = m.group(2)
def rules(fname, ns, reps, extra):
    t = open(S + fname).read()
    outl = []
    for m in re.finditer(r'^theorem ([A-Za-z0-9_]+)\s*(?::)?(.*?):=\s*by\s*\n?\s*([a-z0-9_ +]+)', t, re.S | re.M):
        name, stmt, tac = m.group(1), m.group(2), m.group(3).strip()
        if '(h :' in stmt or 'resolved' not in stmt: continue
        stmt = ' '.join(stmt.split())
        if not stmt.endswith('= true'): continue
        e = stmt[:-len('= true')].strip()
        if e.startswith(':'): e = e[1:].strip()
        for a, b in reps: e = e.replace(a, b)
        for a, b in extra: e = re.sub(a, b, e)
        if 'resolved' in e: raise SystemExit(f'{fname} {name}: unreplaced {e}')
        msg = msgs.get(tac.split()[0], '"(' + tac + ')"')
        outl.append((name, msg, e))
    return outl
def lean_str(s): return '"' + s.replace('\\\\', '\\').replace('\\', '\\\\').replace('"', '\\"') + '"'
P = '_root_.PolicySubmission.'; T = '_root_.TreePolicySubmission.'; Q = '_root_.PTPPolicySubmission.'
common = lambda p: [(p + 'resolvedPrimitive', 'c.primitive'), (p + 'resolvedPhaseLeaf', 'c.leaf'), (p + 'resolvedOverflow', 'c.overflow'),
    (p + 'resolvedComparator', 'c.comparator'), (p + 'resolvedFullRun', 'c.fullRun'), (p + 'resolvedHybridApproxCT', 'c.approxCT'),
    (p + 'resolvedScaledCatalyticRoute', 'c.route'), (p + 'resolvedHybridStep3', 'c.step3'), (p + 'resolvedAqftDriver', 'c.aqft')]
pol = rules('PolicyCheck.lean', 'PolicySubmission', common(P) + [('_root_.Shor.SubmissionDesign.resolved.readout', 'c.readout'),
    (P + 'policy.negation', 'c.policy.negation')], [(r'(?<![\w.])policy\.policy\b', 'c.policy.policy')])
tre = rules('TreePolicyCheck.lean', 'TreePolicySubmission', common(T) + [(T + 'resolvedDesign.readout', 'c.readout'),
    (T + 'policy.policy', 'c.policy.policy'), (T + 'policy.bands.negation', 'c.policy.bands.negation')],
    [(r'(?<![\w.])policy\.policy\b', 'c.policy.policy'), (r'(?<![\w.])policy\.bands\b', 'c.policy.bands')])
ptp = rules('PTPPolicyCheck.lean', 'PTPPolicySubmission', [(Q + 'resolvedPrimitive', 'c.primitive'), (Q + 'resolvedPhaseLeaf', 'c.leaf'),
    (Q + 'resolvedOverflow', 'c.overflow')] + [(Q + 'resolved' + k, 'c.UNSUPPORTED') for k in ['FullRun', 'Comparator']],
    [(rf'(?<![\w.])(?:{re.escape(Q)})?policy(?![\w.])', 'c.policy')])
def block(fn, cell, rs):
    lines = [f'def {fn} (c : {cell}) : List (String × String × Bool) := [']
    lines += [f'  ({lean_str(n)}, {m}, {e}),' for n, m, e in rs]
    lines[-1] = lines[-1].rstrip(',')
    return '\n'.join(lines) + ']\n'
hdr = '''import ForShor.ShorVerification.Submission.PolicyMainShared
import ForShor.ShorVerification.Submission.TreePolicyMainShared
import ForShor.ShorVerification.Submission.PTPPolicyMainShared

/-!
# The build-time rules of the three checks, at a menu cell's values (generated; test only)

**Generated** by `scripts/gen_menu_rules.py` from `PolicyCheck.lean`, `TreePolicyCheck.lean` and `PTPPolicyCheck.lean`:
every check theorem of the form `NAME : RULE = true := by TACTIC` whose rule reads the template's resolved values, with
those constants replaced by the cell's fields, and the message `TACTIC` reports (`kernelOrRefuse`). A cell whose rules
are all `true` builds; otherwise `lake build` fails with those theorems' messages. At the shipped values every rule is
`true` (`MenuPilotTests.lean`), because the check proves each one. Regenerate after editing a check file.
-/

namespace Shor.MenuPilot

open _root_.PolicySubmission in
''' 
body = hdr + block('policyRules', 'PolicyCell', pol) + '\nopen _root_.TreePolicySubmission in\n' + block('treeRules', 'TreeCell', tre) + \
    '\nopen _root_.PTPPolicySubmission in\n' + block('ptpRules', 'PTPCell', ptp) + '\nend Shor.MenuPilot\n'
os.makedirs(os.path.dirname(out), exist_ok=True)
open(out, 'w').write(body)
print(len(pol), len(tre), len(ptp))
