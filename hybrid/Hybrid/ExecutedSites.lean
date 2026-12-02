import Hybrid.Construction
import Hybrid.Step3
import ForShor.ShorVerification.Framework.Gatecount.ResourceModel

namespace Hybrid
open Shor

/-- Structured executed schedule. Products are priced through their actual
selected circuit; CT nodes through their actual recursive implementation. -/
inductive Execution where
  | gate (g : LowGate)
  | ct (middle : Middle) (a : ℤ) (r : Reg)
  | product (middle : Middle) (x z : Reg) (θ : Angle)
  | seq (a b : Execution)
  | adj (a : Execution)

namespace Execution

def lower : Execution → LowGate
  | .gate g => g
  | .ct m a r => scaledCT m a r
  | .product m x z θ => m x z θ
  | .seq a b => a.lower ;; b.lower
  | .adj a => a.lower.adj

/-- Top-level transform widths, with inverse execution order retained. CT
cross-products stay inside their CT node and are not counted twice. -/
def widths : Execution → List Nat
  | .gate _ | .product .. => []
  | .ct _ _ r => [regSize r]
  | .seq a b => a.widths ++ b.widths
  | .adj a => a.widths.reverse

def resources (M : LowGateResourceModel) : Execution → GateResources
  | .seq a b => GateResources.seq (resources M a) (resources M b)
  | .adj a => resources M a
  | x => LowGate.resources M x.lower

theorem resources_lower (M : LowGateResourceModel) (e : Execution) :
    e.resources M = LowGate.resources M e.lower := by
  induction e <;> simp_all [resources,lower,LowGate.resources]

def body (m : Middle) (l : Layout) (M : Nat) : Execution :=
  let F := Execution.ct m 1 l.accum
  let first := Execution.product m l.lowWork l.accum
    (2 * (-(M:ℤ):ℚ) / (ASize l.lowWork * ASize l.accum))
  let input := if regSize l.highWork = 0 then first else
    .seq (.product m l.highWork l.accum (2 * (-(M:ℤ):ℚ) / ASize l.accum)) first
  .seq F (.seq input (.seq
    (.seq (.ct m (-(M:ℤ)) l.lowWork) (.adj (.ct m 1 l.lowWork)))
    (.seq (.product m l.lowWork l.accum (-2/(ASize l.lowWork * ASize l.accum))) (.adj F))))

def comparator (m : Middle) (l : Layout) (M : Nat) : Execution :=
  let c := Execution.gate (maskedCopy l)
  let b := body m l M
  .seq c (.seq b (.seq c (.adj b)))

theorem body_lower (m : Middle) (l : Layout) (M : Nat) :
    (body m l M).lower = streamBody m l M := by
  unfold body streamBody splitTransferWithHigh
  split <;> rfl

theorem comparator_lower (m : Middle) (l : Layout) (M : Nat) :
    (comparator m l M).lower = streamedComparator m l M := by
  simp only [comparator,lower,body_lower,streamedComparator,computeCopyUncompute]

theorem body_widths (m : Middle) (l : Layout) (M : Nat) :
    (body m l M).widths = [regSize l.accum,regSize l.lowWork,regSize l.lowWork,regSize l.accum] := by
  unfold body
  split <;> simp [widths]

theorem comparator_transform_count (m : Middle) (l : Layout) (M : Nat) :
    (comparator m l M).widths.length = 8 := by
  simp [comparator,widths,body_widths]

theorem comparator_width_sum (m : Middle) (l : Layout) (M : Nat) :
    (comparator m l M).widths.sum = 4 * (regSize l.lowWork + regSize l.accum) := by
  simp [comparator,widths,body_widths]
  omega

def step3 {data : Reg} {helper flag : Nat} (m : Middle) (l : Step3.Layout data helper flag) (N : Nat) : Execution :=
  let F := Execution.ct m 1 (Step3.wide l)
  let A := Execution.seq F (.seq (.gate (phaseGradient (Step3.wide l) (-(N:ℤ)))) (.adj F))
  let C := Execution.gate (.CNOT helper flag)
  let S := Execution.ct m 1 data
  .seq (.seq (.seq C (.seq A (.seq C (.adj A)))) (.gate (.X flag)))
    (.seq S (.seq (.product m (qubitReg flag) data (2 * (-(N:ℤ):ℚ) / ASize data)) (.adj S)))

theorem step3_lower {data : Reg} {helper flag : Nat} (m : Middle)
    (l : Step3.Layout data helper flag) (N : Nat) :
    (step3 m l N).lower = Step3.step3 m l N := rfl

theorem step3_transform_count {data : Reg} {helper flag : Nat} (m : Middle)
    (l : Step3.Layout data helper flag) (N : Nat) : (step3 m l N).widths.length = 6 := by
  simp [step3,widths]

theorem step3_width_sum {data : Reg} {helper flag : Nat} (m : Middle)
    (l : Step3.Layout data helper flag) (N : Nat) :
    (step3 m l N).widths.sum = 4 * regSize (Step3.wide l) + 2 * regSize data := by
  simp [step3,widths]
  omega

#print axioms resources_lower
#print axioms comparator_lower
#print axioms comparator_transform_count
#print axioms comparator_width_sum
#print axioms step3_lower
#print axioms step3_transform_count
#print axioms step3_width_sum
end Execution
end Hybrid
