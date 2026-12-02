import ApproxQFT.Construction.TableCT

namespace ArithmeticAQFT
open Shor

/-- The upstream abstract radix price and the lowering policy's own macro prices. The
cleanAnc field is transient macro scratch. The allocated register pools are measured by
`tableReserve_length`. -/
def tableCTResources (P : ShorLoweringPolicy) (t : ℕ) (r X Z : Reg) : GateResources :=
  planResourcesWith P.resourceModel (tableEmitter P t X Z) .RadixReverse (leadingPlan r t)

theorem tableCTResources_eq (P : ShorLoweringPolicy) (t : ℕ) (r X Z : Reg) :
    tableCTResources P t r X Z = LowGate.resources P.resourceModel (tableCT P t r X Z) :=
  planResourcesWith_eq ..

variable {P : ShorLoweringPolicy} {t : ℕ} {r X Z : Reg}

/-- Both child occurrences contribute, even when their widths coincide. -/
theorem tableCTResources_split (h : TableWorkspaceOK P t r X Z) (hn : 2 ≤ regSize r) :
    tableCTResources P t r X Z = (tableCTResources P t (rightReg r) X Z).seq
      ((LowGate.resources P.resourceModel (tableMiddle h hn)).seq ((tableCTResources P t (leftReg r) X Z).seq
        (P.resourceModel.radixReverse r (regSize r/2)))) := by
  simp only [tableCTResources_eq, tableCT_split h hn, LowGate.resources]

theorem tableCTHistogram_split (h : TableWorkspaceOK P t r X Z) (hn : 2 ≤ regSize r) (inv : Bool) :
    phaseHistogram (tableCT P t r X Z) inv = phaseHistogram (tableCT P t (rightReg r) X Z) inv +
      (phaseHistogram (tableMiddle h hn) inv + phaseHistogram (tableCT P t (leftReg r) X Z) inv) := by
  rw [tableCT_split h hn]
  simp only [phaseHistogram, add_zero]

theorem tableCTPhaseOccurrences_eq (P : ShorLoweringPolicy) (t : ℕ) (r X Z : Reg) :
    phaseOccurrences (tableCT P t r X Z) = (tableCTResources P t r X Z).rz := by
  rw [tableCTResources_eq]
  exact phaseOccurrences_upstream P _

end ArithmeticAQFT
