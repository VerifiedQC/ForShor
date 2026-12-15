import ForShor.ShorVerification.Submission.TreePolicyMainShared

/-! # Executable applicability of the measured uniform tree driver peak -/

open Shor

/-- The default design has no overrides. Match the constructor so the proof does not
need a lawful equality instance for arbitrary synthesis and error-ceiling records. -/
def t20jkReference : FullRunDesign → Bool
  | ⟨.reference, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none⟩ => true
  | _ => false

/-- The palette and tree may vary. The submitted policy must use one-qubit negation. -/
def t20jkCovered (c : TreeCell) : Bool :=
  c.overflow == .shave && c.readout == .semiclassical && c.comparator == .scratch &&
    c.primitive == .rossSelinger && c.leaf == .uniform && t20jkReference c.fullRun &&
    decide (c.policy.policy.negation = .oneQubit) &&
    decide (c.aqft = some { scratch := .directCT 40 }) && (HybridApproxCT.canon c.approxCT).isNone

/-- The two printed counts must agree with the peak at the kick block's width. -/
def t20jkPeakAllowed (c : TreeCell) (eligible : Bool) (w q : ℕ) (labQ : Option ℕ) : Bool :=
  eligible && t20jkCovered c && 4 ≤ w && w ≤ 64 && q == 8792 + 2 * w && labQ == some q
