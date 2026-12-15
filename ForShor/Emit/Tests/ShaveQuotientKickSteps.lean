import ForShor.Emit.Tests.ShaveQuotientKick
import ForShor.Emit.Tests.ShaveKickLower
import ForShor.ShorVerification.Submission.TreePolicyTemplate

/-!
# The quotient board with a kick leaf or primitive (lane Q, P-Q5s; owner ruling 2026-12-13, M1 group 4)

* **The site census** (`AF.Quotient.Kick.siteCensus`, width-only) is the census of the lowered kicked site
  (`KRec.streamCensus` of `KickLower.siteOps`): every threshold, controlled or not, two trees.
* **Printer-level kick checks** (no `R:shave-quotient-kick`); admission is checked separately.
* **The figures at 2048** (`AF.Quotient.Kick.choose`, `AfPp2048`), as `(W, g, m*, kicked sites, catalyst, carries, Q)`
  with `kickStepsQ2048 σ W = 4,399 + catalyst + max(14, 2 + carries)` (including the transient):
  - AF-B2u everywhere (`catalyticB2` or `uniform` beside `quotient-exact`): W = 46, Q = 4,487;
  - the unbanded AF-B2r examples below: W = 46, Q = 4,491. The data bands use the clipped census.
* **The printed document**:
  - unbanded: the correctness certificate is `quotientSemiclassicalKickCorrectAny`, and the label's theorem is
    `quotientSemiclassicalKickStepsPeak2048` (a Lean-certified upper bound);
  - banded: derived everywhere (top level, `quotient_kick`, the kick block), with the peak theorem as
    `theorem_plain`;
  - the families-only labels keep their figure; only the unbanded ones retain the certificates (cross19 #3).
* **The transient is live** (small instance, lane Q's cells `lanes/Q/cells/q23/L_*`): the walk from the base set
  and the catalyst equals the law, `base + 1 + catalyst + max(2 + indexWidth w, 2 + carries)`. The walk takes minutes
  per configuration, so it runs as evidence there and not in this suite.
-/

namespace Shor.Emit.Tests.ShaveQuotientKickSteps

open Shor AF.Quotient PhaseProductLowerer Shor.Emit.Tests Shor.Emit.Tests.ShaveQuotientKick
open Shor.AF Shor.AF.KickForm Shor.AF.KickLower

/-! ## The site census -/

def siteOK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (mstar wx wz : ℕ) (controlled : Bool) : Bool :=
  let x := Reg.interval 0 wx
  let z := Reg.interval wx wz
  let tq := wx + wz + 1
  let ops := siteOps P t { mstar := mstar, t := tq } 1 (if controlled then some (wx + wz) else none) (3 / 7) x z
  let a := AF.Quotient.Kick.siteCensus P t mstar controlled wx wz
  let b := KRec.streamCensus tq ops
  a.site == b.site && a.ands == b.ands && a.cnot == b.cnot && a.tof == b.tof &&
    a.reg.all (fun e => b.reg.contains e) && b.reg.all (fun e => a.reg.contains e)

#guard [bigMstar, 2, 3, 5].all fun ms => [false, true].all fun cc =>
  [(4, 4), (5, 3), (6, 6), (8, 5), (9, 9), (12, 7), (13, 6), (7, 15)].all fun w =>
    siteOK KickLower.Tests.P2 .bands ms w.1 w.2 cc && siteOK KickLower.Tests.P3 .bands ms w.1 w.2 cc &&
      siteOK KickLower.Tests.P2 KickLower.Tests.tr2 ms w.1 w.2 cc

/-! ## Signed twiddle shapes: clip each half before extension, never the recursion. -/

open Shor.AF.Quotient.Kick in
#guard qftNodes 5 1 == [((2, 2), 4)] && qftNodes 5 3 == qftNodes 5 &&
  (qftNodes 5 2).contains ((3, 3), 1) && (qftNodes 5 2).contains ((2, 3), 1)

open Shor.AF.Quotient.Kick in
#guard
  let nodes := qftNodes dataW (dataCut .quotientBandedDataCatalyticWork)
  nodes.contains ((35, 35), 31) && nodes.contains ((33, 34), 1) &&
    nodes.all (fun e => e.1.1 ≤ 35 && e.1.2 ≤ 35) && (nodes.map Prod.snd).sum == 2048 &&
    dataCut .quotientFallbackDataCatalyticWork == 34 &&
    [FullRunDesign.quotientExact, .quotientCatalytic, .quotientStep2Fallback].all (fun d => dataCut d == dataW) &&
    (qftNodes workW).contains ((1174, 1175), 1)

/-! ## Printer kick check -/

def ceil25 : ErrorCeiling := ⟨25, 5, by decide, by decide, by decide⟩

#guard quotientDesigns.all fun d =>
  (AF.Quotient.Kick.refusal? P2048 .bands .catalyticB2 (.rotations .rossSelinger) d).isNone &&
  (AF.Quotient.Kick.refusal? P2048 .bands .rossSelinger .uniform d).isNone &&
  (AF.Quotient.Kick.refusal? P2048 .bands .rossSelinger (.cma ceil25 none) d).isNone

/-! ## 2048 -/

def fig (prim : PrimitiveSynthesis) (l : PhaseLeaf) (d : FullRunDesign) : Option (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (AF.Quotient.Kick.choose P2048 .bands prim l d).map fun (k : AF.Quotient.Kick.QKick) =>
    (k.p.W, k.p.g, k.mstar, k.census.site, k.cat, k.car, k.Q)

#guard fig .catalyticB2 (.rotations .rossSelinger) .quotientExact == some (46, 0, bigMstar, 36791285895, 43, 43, 4487)
#guard fig .catalyticB2 (.rotations .rossSelinger) .quotientCatalytic == some (46, 4, 19, 18531017505, 46, 44, 4491)
#guard fig .rossSelinger .uniform .quotientStep2Fallback == some (46, 4, 19, 12781997865, 46, 44, 4491)
#guard fig .rossSelinger (.cma ceil25 none) .quotientExact == some (46, 3, 20, 1640141685, 46, 44, 4491)
-- The clipped data census changes the CMA13 gradient from 47 to 46 on AfPp2048.
#guard fig .rossSelinger (.cma ceil25 (some 13)) .quotientBandedDataCatalyticWork ==
  some (46, 3, 20, 1324433565, 46, 44, 4491)
-- the law
#guard kickStepsQ2048 (KScopes.ofDecl false .catalyticB2 (.rotations .rossSelinger) .quotientExact) 46 = 4487 &&
  kickStepsQ2048 (KScopes.ofDecl false .catalyticB2 (.rotations .rossSelinger) .quotientCatalytic) 46 = 4491

/-! ## The printed documents -/

def qdocL (prim : PrimitiveSynthesis) (l : PhaseLeaf) (d : FullRunDesign) : Lean.Json :=
  AF.Quotient.Kick.attest P2048 .bands false prim l d (AFSym.synthesisOf l d) (AFSym.scopedMeasured d)
    (AF.KickDoc.attestKick P2048 .bands "pp" "quotient-semiclassical" prim l d
      (Lean.Json.mkObj [("qubit_label", Lean.Json.mkObj [("qubits", Lean.toJson (4412 : ℕ))])]))

def jstr (j : Lean.Json) (k : String) : String := ((j.getObjValAs? String k).toOption).getD ""
def jsub (j : Lean.Json) (k : String) : Lean.Json := ((j.getObjVal? k).toOption).getD Lean.Json.null
def pre (n : ℕ) (s : String) : String := String.ofList (s.toList.take n)
def mentions (s text : String) : Bool := (s.splitOn text).length > 1

/-- Top-level certificate, `quotient_kick`'s, the kick block's status, the label's theorem and its status prefix. -/
def certs (j : Lean.Json) : String × String × String × String × String :=
  (jstr j "certificate", jstr (jsub j "quotient_kick") "certificate",
   pre 9 (jstr (jsub (jsub j "shave_kick_full_board") "certificate") "status"),
   jstr (jsub j "qubit_label") "theorem", pre 27 (jstr (jsub j "qubit_label") "lean_qubits_status"))

-- kicked steps, unbanded: P-Q5s's two theorems, the kick block's status the certificate's
#guard let j := qdocL .catalyticB2 (.rotations .rossSelinger) .quotientCatalytic
  certs j == ("Shor.AF.Quotient.quotientSemiclassicalKickCorrectAny", "Shor.AF.Quotient.quotientSemiclassicalKickCorrectAny",
    "certified", "Shor.AF.Quotient.quotientSemiclassicalKickStepsPeak2048", "Lean-certified upper bound:") &&
  ((jsub j "qubit_label").getObjValAs? ℕ "qubits").toOption == some 4491
-- The Step 2 exception is local to its site; the controlled transient is still counted.
#guard
  let j := qdocL .rossSelinger .uniform .quotientStep2Fallback
  let lab := jsub j "qubit_label"
  let chip := jstr lab "label"
  [jstr lab "design", jstr (jsub j "quotient_kick") "circuit"].all (fun s =>
    mentions s "Step 2 site uses fallback" && !mentions s "Steps 1, 2, 5") &&
    mentions chip "plus one clean qubit" && mentions chip "scratch[0]" && mentions chip "measured ancilla" &&
    (jstr lab "lean_qubits_status").startsWith "Lean-certified upper bound:"

-- kicked steps, banded: derived everywhere, the peak theorem kept as theorem_plain
#guard
  let j := qdocL .rossSelinger (.cma ceil25 (some 13)) .quotientBandedDataCatalyticWork
  let block := jsub j "shave_kick_full_board"
  let label := jsub j "qubit_label"
  let q := (label.getObjValAs? ℕ "qubits").toOption
  certs j == ("derived", "derived", "derived (", "none (derived)", "derived (not Lean-certified") &&
    jstr label "theorem_plain" == "Shor.AF.Quotient.quotientSemiclassicalKickStepsPeak2048" &&
    q.isSome && q == ((jsub block "qubits").getObjValAs? ℕ "Q").toOption &&
    (jstr (jsub block "certificate") "peak").startsWith "derived" &&
    (jstr (jsub block "qubits") "status").startsWith "derived" && mentions (jstr label "label") "scratch[0]"
-- families only (cross19 #3): unbanded figure and certificate, and the kick block now says so too
#guard let j := qdocL .rossSelinger .defaultLeaf .quotientCatalytic
  certs j == ("Shor.AF.Quotient.quotientSemiclassicalKickCorrect", "Shor.AF.Quotient.quotientSemiclassicalKickCorrect",
    "certified", "Shor.AF.Quotient.quotientSemiclassicalKickPeak2048", "Lean-certified: Shor.AF.Quo") &&
  ((jsub j "qubit_label").getObjValAs? ℕ "qubits").toOption == some 4490
-- families only, banded (cross19 #3): derived everywhere, no exact-family certificate left in quotient_kick
#guard let j := qdocL .rossSelinger .defaultLeaf .quotientBandedDataCatalyticWork
  certs j == ("derived", "derived", "derived (", "none (derived)", "derived (not Lean-certified") &&
  jstr (jsub j "qubit_label") "theorem_plain" == "Shor.AF.Quotient.quotientSemiclassicalKickPeak2048" &&
  ((jsub j "qubit_label").getObjValAs? ℕ "qubits").toOption == some 4488

/-! ## The tree template -/

def PT : ShorLoweringPolicy := TreePolicySubmission.policy.bands.policy
def tT : ShorLoweringTree := TreePolicySubmission.policy.tree

/-- The tree document's `full_board` after `attest` (tree form). -/
def tdoc (prim : PrimitiveSynthesis) (l : PhaseLeaf) (d : FullRunDesign) : Lean.Json :=
  jsub (AF.Quotient.Kick.attest PT tT true prim l d (AFSym.synthesisOf l d) (AFSym.scopedMeasured d)
    (Lean.Json.mkObj [("full_board", Lean.Json.mkObj [("qubit_label", Lean.Json.mkObj [("qubits", Lean.toJson (4412 : ℕ))])])]))
    "full_board"

-- the tree: W = 47, Q = 4,493, the tree's P-Q5s theorems
#guard let fb := tdoc .catalyticB2 (.rotations .rossSelinger) .quotientCatalytic
  jstr fb "certificate" == "Shor.AF.Quotient.quotientTreeSemiclassicalKickCorrectAny" &&
  jstr (jsub fb "qubit_label") "theorem" == "Shor.AF.Quotient.quotientTreeSemiclassicalKickStepsPeak2048" &&
  ((jsub fb "qubit_label").getObjValAs? ℕ "qubits").toOption == some 4493

#guard
  let fb := tdoc .rossSelinger .uniform .quotientFallbackDataCatalyticWork
  let lab := jsub fb "qubit_label"
  jstr fb "certificate" == "derived" && jstr lab "theorem" == "none (derived)" &&
    jstr lab "theorem_plain" == "Shor.AF.Quotient.quotientTreeSemiclassicalKickStepsPeak2048" &&
    (jstr lab "lean_qubits_status").startsWith "derived" && mentions (jstr lab "label") "scratch[0]"

end Shor.Emit.Tests.ShaveQuotientKickSteps
