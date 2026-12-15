import ForShor.Extensions.HRSHybrid.ShaveCertificate
import ForShor.Extensions.HRSHybrid.ShaveCoherentPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCoherentPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCertificate
import ForShor.Extensions.HRSHybrid.Proofs.ShaveMeasuredPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShavePrinted
import ForShor.ShorVerification.Submission.ShaveJ5Printed
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5
import ForShor.ShorVerification.Submission.ShaveJ5
import ForShor.ShorVerification.Implementation.AF.Proofs.Hybrid
import ForShor.Emit.Reflect.AFFullDoc
import ForShor.Emit.Tests.Common
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.Proofs
import ForShor.ShorVerification.Implementation.AF.Proofs.Tree

/-!
# The full-board `.shave` documents: certificates and qubit labels agree with the Lean declarations

* Every name a document prints (`certificate`, the label's `theorem`, the PP board's certificate names)
  is a declaration of the environment.
* Each document names the certificate of its own circuit: J5 coherent / semiclassical (P-AF12) and the AF
  hybrid coherent / measured (P-AF13); never `correct_shave`, which covers another circuit.
* The labels: J5 12,893 / 8,799 (strict 12,894 / 8,800) at the one-qubit negation, the measured hybrid 4,399
  (Ross–Selinger) and 4,400 (mixed fallback; J5 stays 12,893 / 8,799 under it), the coherent hybrid 8,495 / 8,496
  (P-AF14). Each Lean figure is the value of the
  theorem the label names (`j5CoherentPeak2048`, `j5SemiclassicalPeak2048`, `afPeak2048_shaved`,
  `afHybrid_coherent_peak2048`).
-/

namespace Shor.IR.HRSHybrid.ShaveCertificateTests

open Lean Shor Shor.Emit.Tests

def printedNames : List String :=
  [false, true].flatMap fun h => [false, true].flatMap fun sc =>
    [(AFSym.certificateFor h sc).1] ++
      match (AFSym.fullBoardLabel .oneQubit h sc (AFSym.mfm false)).getObjValAs? String "theorem" with
      | .ok t => [t]
      | .error _ => []

def ppNames : List String :=
  ["Shor.PhaseProductLowerer.ofPolicyShaved", "Shor.AF.signedPlan_ready", "Shor.AF.cSignedPlan_ready",
    "Shor.PhaseProductLowerer.ofPolicyShaved_signedPhaseProductQubits",
    "Shor.PhaseProductLowerer.ofTreeShaved_signedPhaseProductQubits", "Shor.AF.treePlan_ready", "Shor.PTP.AF.shaved_card",
    "Shor.PTP.AF.shaved_qubits"]

-- every printed name is a declaration
#eval show MetaM Unit from do
  let env ← getEnv
  for n in printedNames ++ ppNames do
    unless env.contains n.toName do throwError s!"printed name {n} is not a declaration"
  unless printedNames.length == 8 do throwError s!"expected 8 printed names, got {printedNames.length}"

-- each circuit names its own certificate, and none names `correct_shave`
#guard (AFSym.certificateFor false false).1 == "Shor.PhaseProductLowerer.ReferenceAF.j5_coherent_correct"
#guard (AFSym.certificateFor false true).1 == "Shor.PhaseProductLowerer.ReferenceAF.j5_semiclassical_correct"
-- every certificate is proved
#guard [false, true].all fun h => [false, true].all fun sc => ((AFSym.certificateFor h sc).2.splitOn "proved (").length == 2
#guard (AFSym.certificateFor true false).1 == "Shor.IR.HRSHybrid.ShaveCert.afHybrid_coherent_correct_printed"
-- the hybrid certificates carry their scope (odd N, the model semantics); J5's every QSemantics
#guard [false, true].all fun sc => ((AFSym.certificateFor true sc).2.splitOn "odd N, the hybrid's model semantics").length == 2
#guard [false, true].all fun sc => ((AFSym.certificateFor false sc).2.splitOn "every QSemantics").length == 2
#guard (AFSym.certificateFor true true).1 == "Shor.IR.HRSHybrid.ShaveCert.afHybrid_measured_correct"
#guard [false, true].all fun h => [false, true].all fun sc =>
  decide (((AFSym.certificateFor h sc).1.splitOn "correct_shave").length ≤ 1)

def labelNat (negm : NegationMethod) (h sc mf : Bool) (k : String) : Option ℕ :=
  ((AFSym.fullBoardLabel negm h sc (AFSym.mfm mf)).getObjValAs? ℕ k).toOption

-- the figures
#guard labelNat .oneQubit false false false "qubits" == some 12893 &&
  labelNat .oneQubit false false false "qubits_strict" == some 12894
#guard labelNat .oneQubit false true false "qubits" == some 8799 &&
  labelNat .oneQubit false true false "qubits_strict" == some 8800
#guard labelNat .oneQubit true true false "qubits" == some 4399 && labelNat .oneQubit true true true "qubits" == some 4400
#guard labelNat .oneQubit true true true "lean_qubits" == some 4399
-- the exponent register beside Q
def expNat (h sc : Bool) (k : String) : Option ℕ :=
  match (AFSym.fullBoardLabel .oneQubit h sc (AFSym.mfm false)).getObjVal? "exponent" with
  | .ok e => (e.getObjValAs? ℕ k).toOption
  | .error _ => none
#guard expNat false false "register_width" == some 4095 && expNat false true "register_width" == some 1
#guard expNat true false "register_width" == some 4095 && expNat true true "register_width" == some 1
#guard [false, true].all fun h => [false, true].all fun sc => expNat h sc "exponent_bits" == some 4095
-- J5 under mixed fallback stays at 12,893 / 8,799 (its peak window has no rotation); MF figures are labelled derived
#guard ((AFSym.fullBoardLabel .oneQubit true true (AFSym.mfm true)).getObjValAs? String "qubits_status").toOption ==
  some "derived (not Lean-certified): measured-synthesis figure, plus one measured ancilla where a rotation is live; see synthesis_ancilla.argument"
#guard ((AFSym.fullBoardLabel .oneQubit false false (AFSym.mfm false)).getObjValAs? String "qubits_status").toOption ==
  some "Lean-certified: the theorem's value"
#guard labelNat .oneQubit false false true "qubits" == some 12893 && labelNat .oneQubit false true true "qubits" == some 8799
#guard labelNat .oneQubit true false false "qubits" == some 8495 && labelNat .oneQubit true false true "qubits" == some 8496
#guard ((AFSym.fullBoardLabel .oneQubit true false (AFSym.mfm false)).getObjValAs? String "qubits_status").toOption ==
  some "Lean-certified (P-AF14, the printed circuit): Shor.IR.HRSHybrid.ShaveCert.afHybrid_coherent_peak2048_printed : AFHybridCoherentPeak2048PrintedStmt P, every policy, odd N"
#guard ((AFSym.fullBoardLabel .oneQubit true false (AFSym.mfm false)).getObjValAs? String "theorem").toOption ==
  some "Shor.IR.HRSHybrid.ShaveCert.afHybrid_coherent_peak2048_printed"
-- the measured hybrid's figure is the printed circuit's (A-02); the semiclassical J5's at the printed registers (A-03)
#guard ((AFSym.fullBoardLabel .oneQubit true true (AFSym.mfm false)).getObjValAs? String "theorem").toOption ==
  some "Shor.IR.HRSHybrid.ShaveCert.afHybrid_measured_peak2048"
#guard ((AFSym.fullBoardLabel .oneQubit false true (AFSym.mfm false)).getObjValAs? String "theorem").toOption ==
  some "Shor.PhaseProductLowerer.ReferenceAF.j5Semiclassical_peak2048"

/-! The canonical label scheme (`BUILD_SCOPE.md` §1b; lens B L1, L2): synthesis, chip, strict on the same synthesis,
no "xW" in printed strings. -/
def labelStr (h sc mf : Bool) (k : String) : String :=
  ((AFSym.fullBoardLabel .oneQubit h sc (AFSym.mfm mf)).getObjValAs? String k).toOption.getD ""
def contains (s t : String) : Bool := (s.splitOn t).length > 1

#guard [false, true].all fun h => [false, true].all fun sc =>
  labelStr h sc false "synthesis" == "ross-selinger" && labelStr h sc true "synthesis" == "mixed-fallback" &&
  labelStr h sc false "label" == "ancilla-free PhaseProduct arithmetic" &&
  labelStr h sc true "label" == "ancilla-free PhaseProduct arithmetic, plus one measured ancilla"
-- strict = qubits + 1 on the same synthesis: hybrid 4,401 / 8,497 under MF, J5 12,894 / 8,800 under both
#guard labelNat .oneQubit true true true "qubits_strict" == some 4401 && labelNat .oneQubit true false true "qubits_strict" == some 8497
#guard labelNat .oneQubit false false true "qubits_strict" == some 12894 && labelNat .oneQubit false true true "qubits_strict" == some 8800
#guard [false, true].all fun h => [false, true].all fun sc => [false, true].all fun mf =>
  labelStr h sc mf "strict_status" == "convention: the board figure + 1, not Lean-modelled; an upper bound" &&
  contains (labelStr h sc mf "convention") "live-qubit peak" &&
  !contains (labelStr h sc mf "scope") "xW" && !contains (labelStr h sc mf "scope") "exponent width"
#guard [false, true].all fun h => [false, true].all fun sc =>
  match (AFSym.fullBoardLabel .oneQubit h sc (AFSym.mfm false)).getObjVal? "exponent" with
  | .ok e => !contains ((e.getObjValAs? String "rule").toOption.getD "xW") "xW" &&
      contains ((e.getObjValAs? String "rule").toOption.getD "") "register_width"
  | .error _ => false
-- the semiclassical J5 design names its layout (A-04)
#guard contains (labelStr false true false "design") "upstream reference layout"
-- the PhaseProduct board's own label (lens B L4): 2n, MF + 1, chip "ancilla-free"
def ppNat (mf : Bool) (k : String) : Option ℕ := ((AFSym.productLabel false (AFSym.mfm mf)).getObjValAs? ℕ k).toOption
#guard ppNat false "qubits" == some 4096 && ppNat true "qubits" == some 4097 && ppNat false "qubits_strict" == some 4097 &&
  ppNat true "qubits_strict" == some 4098
#guard ((AFSym.productLabel false .mixedFallback).getObjValAs? String "label").toOption == some "ancilla-free, plus one measured ancilla"
#guard ((AFSym.ptpLabel .rossSelinger).getObjValAs? ℕ "qubits").toOption == some 6144 &&
  ((AFSym.ptpLabel .mixedFallback).getObjValAs? ℕ "qubits").toOption == some 6145
#guard contains (((AFSym.ptpLabel .rossSelinger).getObjValAs? String "lean_qubits_status").toOption.getD "") "at most 3n"

-- each Lean figure is its theorem's value (the right-hand sides, evaluated at the one-qubit negation)
example : 4095 + 8795 + step3Peak .oneQubit 4398 = 12893 := by decide
example : 8796 + step3Peak .oneQubit 4398 = 8799 := by decide
#check (PhaseProductLowerer.ReferenceAF.j5CoherentPeak2048_oneQubit :
  ∀ P : ShorLoweringPolicy, P.Admissible → P.negation = .oneQubit →
    PhaseProductLowerer.ReferenceAF.Reference2048PeakAFIs (PhaseProductLowerer.ofPolicyShaved P) 1 3)
#check @Hybrid.AFProvider.afPeak2048_shaved
#check @Shor.IR.HRSHybrid.ShaveCert.afHybrid_measured_peak2048
#check @PhaseProductLowerer.ReferenceAF.j5Semiclassical_peak2048

-- the printed document at a small root carries the circuit's certificate and its status
def docCert (h sc : Bool) : Option (String × String) :=
  let j := AFSym.fullBoardDocumentJson smallPolicy [(6, 6)] [(6, 6)] h sc .rossSelinger
  match j.getObjValAs? String "certificate", j.getObjValAs? String "certificate_status" with
  | .ok c, .ok st => some (c, st)
  | _, _ => none

#guard [false, true].all fun h => [false, true].all fun sc => docCert h sc == some (AFSym.certificateFor h sc)
#guard [false, true].all fun mf =>
  ((AFSym.fullBoardDocumentJson smallPolicy [(6, 6)] [(6, 6)] false false (AFSym.mfm mf)).getObjVal? "pp_qubit_label").toOption ==
    some (AFSym.productLabel false (AFSym.mfm mf))

end Shor.IR.HRSHybrid.ShaveCertificateTests
