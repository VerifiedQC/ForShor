import ApproxQFT.Proofs.CanonicalPhase
import ApproxQFT.Proofs.TableResources

namespace ArithmeticAQFT

open Shor Operations

namespace SignedPhaseSummary

/-- Agreement at the actual gate angle, after any coefficient has been applied. -/
structure Models (s : SignedPhaseSummary) (P : ShorLoweringPolicy) (g : LowGate) : Prop where
  resources : s.resources = LowGate.resources P.resourceModel g
  histogram : s.frequency.histogram = phaseHistogram g

theorem Models.seq {s t P g u} (hs : Models s P g) (ht : Models t P u) :
    Models (s.seq t) P (.seq g u) := by
  refine ⟨congrArg₂ GateResources.seq hs.resources ht.resources, ?_⟩
  simp only [SignedPhaseSummary.seq, PhaseFrequency.histogram_union, hs.histogram, ht.histogram,
    phaseHistogram, add_comm]

theorem Models.multiplicity {s P g} (h : Models s P g) (θ : Angle) :
    s.frequency.multiplicity θ = (phaseHistogram g).count θ := by
  rw [← PhaseFrequency.count_histogram, h.histogram]

theorem Models.occurrences {s P g} (h : Models s P g) :
    s.frequency.occurrences = phaseOccurrences g := by
  change _ = (phaseHistogram g).card
  rw [PhaseFrequency.occurrences_eq, h.histogram]

def adjoint (s : SignedPhaseSummary) : SignedPhaseSummary := ⟨s.resources, s.frequency.inverse⟩

theorem Models.adjoint {s P g} (h : Models s P g) : Models s.adjoint P g.adj := by
  refine ⟨h.resources, ?_⟩
  rw [phaseHistogram_adjoint, ← h.histogram]
  exact PhaseFrequency.histogram_inverse _

theorem Models.id (P : ShorLoweringPolicy) : Models (priced {}) P .id := ⟨rfl,rfl⟩

theorem Models.hadamard (P : ShorLoweringPolicy) (q : ℕ) :
    Models (priced { h := 1 }) P (.H q) := ⟨rfl,rfl⟩

theorem Models.radix (P : ShorLoweringPolicy) (r : Reg) (m : ℕ) :
    Models (priced { cnot := 3*(m/2) }) P (.RadixReverse r m) := ⟨rfl,rfl⟩

end SignedPhaseSummary

open SignedPhaseSummary

/-- Unsigned phase wrappers use one extra signed bit on each operand. -/
def unsignedProductSummary (P : ShorLoweringPolicy) (controlled : Bool) (φ : Angle) (a b : ℕ) :=
  (canonicalPhaseSummary P controlled (a+1) (b+1)).scale φ

theorem unsignedProductSummary_models (P : ShorLoweringPolicy) (φ : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (h : Policy.WorkspaceOK P (ws.xExt.grow 1) (ws.zExt.grow 1)) :
    Models (unsignedProductSummary P false φ x.width z.width) P
      (lowerGateRec (Policy.phaseProdUsingPlan P φ ws)) := by
  let g := Policy.lowerSignedPhaseProd P φ (ws.xExt.grow 1) (ws.zExt.grow 1)
  have hv := CanonicalPhase.resources_eq P none φ _ _ h
  have hf := CanonicalPhase.histogram_eq P none φ _ _ h false
  rw [ExtReg.width_grow _ _ ws.xExt_canGrow, ExtReg.width_grow _ _ ws.zExt_canGrow] at hv hf
  rw [show ws.xExt.width = x.width from rfl, show ws.zExt.width = z.width from rfl] at hv hf
  change (canonicalPhaseSummary P false (x.width+1) (z.width+1)).resources =
    LowGate.resources P.resourceModel g at hv
  change ((canonicalPhaseSummary P false (x.width+1) (z.width+1)).frequency.push φ).histogram =
    phaseHistogram g at hf
  refine ⟨?_, ?_⟩
  · change _ = ({} : GateResources).seq (({} : GateResources).seq
      ((LowGate.resources P.resourceModel g).seq (({} : GateResources).seq {})))
    rw [← hv]
    simp [unsignedProductSummary, SignedPhaseSummary.scale, GateResources.seq]
  · change _ = 0 + (0 + (phaseHistogram g + (0+0)))
    simp only [zero_add, add_zero]
    exact hf

/-- Both subtransforms are charged. At an even split the second child reuses the
first child's summary. The radix charge is the pinned upstream abstract price. -/
def fourierWidthFold (middle : ℕ → ℕ → SignedPhaseSummary) (n : ℕ) : SignedPhaseSummary :=
  if _h : 2 ≤ n then
    let a := n/2
    let b := n-a
    let left := fourierWidthFold middle a
    let right := if b = a then left else fourierWidthFold middle b
    right.seq ((middle a b).seq (left.seq (priced { cnot := 3*(a/2) })))
  else priced { h := n }
termination_by n
decreasing_by all_goals omega

theorem fourierWidthFold_split (middle : ℕ → ℕ → SignedPhaseSummary) (n : ℕ) (hn : 2 ≤ n) :
    fourierWidthFold middle n =
      (fourierWidthFold middle (n-n/2)).seq ((middle (n/2) (n-n/2)).seq
        ((fourierWidthFold middle (n/2)).seq (priced { cnot := 3*(n/2/2) }))) := by
  rw [fourierWidthFold]
  simp only [hn, ↓reduceDIte]
  split <;> simp_all

/-- All retained bits at an upstream split. -/
def exactMiddleSummary (P : ShorLoweringPolicy) (a b : ℕ) : SignedPhaseSummary :=
  unsignedProductSummary P false (qftPhi (a+b)) a b

/-- The upstream exact QFT under the caller's lowering policy. -/
def policyQFTSummary (P : ShorLoweringPolicy) := fourierWidthFold (exactMiddleSummary P)

/-- Leading-bit arithmetic CT keeps both sign-bit instructions even at t=0. -/
def arithmeticCTSummary (P : ShorLoweringPolicy) (t : ℕ) :=
  fourierWidthFold (fun a b => exactMiddleSummary P (min a t) (min b t))

/-- Retaining the entire longer half also retains both halves at every descendant. -/
theorem arithmeticCTSummary_full (P : ShorLoweringPolicy) (t n : ℕ) (ht : n-n/2 ≤ t) :
    arithmeticCTSummary P t n = policyQFTSummary P n := by
  by_cases hn : 2 ≤ n
  · have hl : n/2 ≤ t := by omega
    have left := arithmeticCTSummary_full P t (n/2) ((Nat.sub_le ..).trans hl)
    have right := arithmeticCTSummary_full P t (n-n/2) ((Nat.sub_le ..).trans ht)
    simp only [arithmeticCTSummary, policyQFTSummary] at left right ⊢
    rw [fourierWidthFold_split _ _ hn, fourierWidthFold_split (exactMiddleSummary P) _ hn,
      left, right, min_eq_left hl, min_eq_left ht]
  · simp [arithmeticCTSummary, policyQFTSummary, fourierWidthFold, hn]
termination_by n
decreasing_by all_goals omega

theorem policyQFTPlan_models (P : ShorLoweringPolicy) {r X Z : Reg}
    (h : Policy.QFTWorkspaceOK P r X Z) :
    Models (policyQFTSummary P (regSize r)) P (lowerQFTPlan (Policy.qftPlan P r X Z h)) := by
  by_cases h0 : regSize r = 0
  · rw [Policy.qftPlan]
    simpa [policyQFTSummary, fourierWidthFold, h0, lowerQFTPlan] using Models.id P
  by_cases h1 : regSize r = 1
  · rw [Policy.qftPlan]
    simpa [policyQFTSummary, fourierWidthFold, h0, h1, lowerQFTPlan] using
      Models.hadamard P (r.lowQubit (by omega))
  have hn : 2 ≤ regSize r := by omega
  let ws := h.phaseWorkspace hn
  have hm := unsignedProductSummary_models P (qftPhi (regSize r)) ws (h.policySignedWorkspaceOK hn)
  have e : regSize (leftReg r) + regSize (rightReg r) = regSize r := by
    rw [regSize_leftReg, regSize_rightReg]; omega
  have mid : Models (exactMiddleSummary P (regSize (leftReg r)) (regSize (rightReg r))) P
      (lowerGateRec (Policy.phaseProdUsingPlan P (qftPhi (regSize r)) ws)) := by
    rw [exactMiddleSummary, e]
    exact hm
  have H := (policyQFTPlan_models P (h.right hn)).seq (mid.seq
    ((policyQFTPlan_models P (h.left hn)).seq (Models.radix P r (regSize r/2))))
  rw [Policy.qftPlan]
  simp only [h0, h1, dite_false, lowerQFTPlan, policyQFTSummary,
    fourierWidthFold_split _ _ hn]
  simpa only [policyQFTSummary, regSize_rightReg, regSize_leftReg] using H
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r hn).1 | exact (child_widths_lt r hn).2

theorem arithmeticCT_models (P : ShorLoweringPolicy) (t : ℕ) {r X Z : Reg}
    (h : TableWorkspaceOK (PhaseProductLowerer.ofPolicy P) t r X Z) :
    Models (arithmeticCTSummary P t (regSize r)) P (tableCT (PhaseProductLowerer.ofPolicy P) t r X Z) := by
  by_cases h0 : regSize r = 0
  · simpa [arithmeticCTSummary, fourierWidthFold, h0, tableCT, leadingPlan, QFTPlan.lowerWith] using
      Models.id P
  by_cases h1 : regSize r = 1
  · simpa [arithmeticCTSummary, fourierWidthFold, h0, h1, tableCT, leadingPlan, QFTPlan.lowerWith] using
      Models.hadamard P (r.lowQubit (by omega))
  have hn : 2 ≤ regSize r := by omega
  have hm : Models (unsignedProductSummary P false (tableAngle r t) (highReg (leftReg r) t).width
      (highReg (rightReg r) t).width) P (tableMiddle h hn) :=
    unsignedProductSummary_models P (tableAngle r t) (tableWorkspace h hn)
      (workspaceOKOf_policy_iff.mp (tableWorkspace_static h hn))
  have mid : Models (exactMiddleSummary P (min (leftReg r).width t) (min (rightReg r).width t)) P
      (tableMiddle h hn) := by
    simpa only [tableMiddle, tableAngle, exactMiddleSummary, qftPhi, highReg_width] using hm
  have H := (arithmeticCT_models P t (h.right hn)).seq (mid.seq
    ((arithmeticCT_models P t (h.left hn)).seq (Models.radix P r (regSize r/2))))
  rw [tableCT_split h hn]
  simp only [arithmeticCTSummary, fourierWidthFold_split _ _ hn]
  simpa only [arithmeticCTSummary, ← show ∀ s : Reg, regSize s = s.width from fun _ => rfl,
    regSize_leftReg, regSize_rightReg] using H
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r hn).1 | exact (child_widths_lt r hn).2

theorem policyQFT_models (P : ShorLoweringPolicy) (e : ExtReg) (h : Policy.QFTReserveOK P e) :
    Models (policyQFTSummary P e.width) P (Policy.lowerQFT P e h) :=
  policyQFTPlan_models P h.explicitWorkspace

end ArithmeticAQFT
