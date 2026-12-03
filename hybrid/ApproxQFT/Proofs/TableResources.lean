import ApproxQFT.Construction.TableCT

namespace ArithmeticAQFT
open Shor

/-- The upstream abstract radix price and the lowering policy's own macro prices. The
cleanAnc field is transient macro scratch. The allocated register pools are measured by
`tableReserve_length`. -/
def tableCTResources (L : PhaseProductLowerer) (t : ℕ) (r X Z : Reg) : GateResources :=
  planResourcesWith L.policy.resourceModel (tableEmitter L t X Z) .RadixReverse (leadingPlan r t)

theorem tableCTResources_eq (L : PhaseProductLowerer) (t : ℕ) (r X Z : Reg) :
    tableCTResources L t r X Z = LowGate.resources L.policy.resourceModel (tableCT L t r X Z) :=
  planResourcesWith_eq ..

variable {L : PhaseProductLowerer} {t : ℕ} {r X Z : Reg}

/-- Both child occurrences contribute, even when their widths coincide. -/
theorem tableCTResources_split (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r) :
    tableCTResources L t r X Z = (tableCTResources L t (rightReg r) X Z).seq
      ((LowGate.resources L.policy.resourceModel (tableMiddle h hn)).seq ((tableCTResources L t (leftReg r) X Z).seq
        (L.policy.resourceModel.radixReverse r (regSize r/2)))) := by
  simp only [tableCTResources_eq, tableCT_split h hn, LowGate.resources]

theorem tableCTHistogram_split (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r) (inv : Bool) :
    phaseHistogram (tableCT L t r X Z) inv = phaseHistogram (tableCT L t (rightReg r) X Z) inv +
      (phaseHistogram (tableMiddle h hn) inv + phaseHistogram (tableCT L t (leftReg r) X Z) inv) := by
  rw [tableCT_split h hn]
  simp only [phaseHistogram, add_zero]

theorem tableCTPhaseOccurrences_eq (L : PhaseProductLowerer) (t : ℕ) (r X Z : Reg) :
    phaseOccurrences (tableCT L t r X Z) = (tableCTResources L t r X Z).rz := by
  rw [tableCTResources_eq]
  exact phaseOccurrences_upstream L.policy _

end ArithmeticAQFT
