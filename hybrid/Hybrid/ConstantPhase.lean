import Hybrid.ScaledFourier

namespace Hybrid

open Shor ArithmeticAQFT

/-- Exact linear phase on little-endian wires. Each recursion doubles the
angle, so the i-th coefficient has the required weight 2^i. -/
def gradientWires : List Nat → ℚ → LowGate
  | [], _ => .id
  | q :: qs, rate => .Phase q (2 * rate) ;; gradientWires qs (2 * rate)

def phaseGradient (r : Reg) (c : ℤ) : LowGate :=
  gradientWires r.qubits ((c : ℚ) / ASize r)

private theorem gradientWires_basis (wires : List Nat) (rate : ℚ) (b : Model.ModelBasis) :
    LowerGateClass.evalL (qs := Model.qs) (gradientWires wires rate) (Model.qs.ket b) =
      turnPhase (rate * Model.toNatList wires b) • Model.qs.ket b := by
  induction wires generalizing rate with
  | nil =>
    simp [gradientWires, LowerGateClass.evalL_id, turnPhase]
  | cons q wires ih =>
    have hangle : Complex.exp
        (((Angle.toReal (2 * rate) : ℝ) : ℂ) * Complex.I) = turnPhase rate := by
      unfold Angle.toReal turnPhase
      congr 1
      push_cast
      ring
    simp only [gradientWires, LowerGateClass.evalL_seq, LowerGateClass.evalL_Phase_ket,
      hangle, Model.toNatList_cons]
    change LowerGateClass.evalL (qs := Model.qs) (gradientWires wires (2*rate))
      (if b q then turnPhase rate • Model.qs.ket b else Model.qs.ket b) =
        turnPhase (rate * Nat.bit (b q) (Model.toNatList wires b)) • Model.qs.ket b
    cases hb : b q
    · simp only [Bool.false_eq_true, ite_false, ih]
      congr 2
      simp [Nat.bit]; ring
    · simp only [ite_true, LowerGateClass.evalL_smul, ih, smul_smul, ← turnPhase_add]
      congr 2
      simp [Nat.bit]; ring

theorem phaseGradient_basis (r : Reg) (c : ℤ) (b : Model.ModelBasis) :
    LowerGateClass.evalL (qs := Model.qs) (phaseGradient r c) (Model.qs.ket b) =
      turnPhase ((c : ℚ) * RegEncoding.toNat r b / ASize r) • Model.qs.ket b := by
  rw [phaseGradient, gradientWires_basis]
  congr 2
  change (c : ℚ) / ASize r * Model.toNatList r.qubits b =
    (c : ℚ) * Model.toNatList r.qubits b / ASize r
  ring

def constantTranslation (middle : Middle) (r : Reg) (c : ℤ) : LowGate :=
  fourierTranslate (scaledCT middle 1 r) (phaseGradient r c)

theorem constantTranslation_basis (middle : Middle) (code : Model.ModelBasis → Prop)
    (hmiddle : MiddleExact Model.qs code middle) (r : Reg) (stable : WriteStable r code)
    (c : ℤ) (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (constantTranslation middle r c) (Model.qs.ket b) =
      Model.qs.ket (RegEncoding.writeNat r (translatedLabel r (RegEncoding.toNat r b : ℤ) c) b) := by
  unfold constantTranslation
  apply fourierTranslate_basis Model.qs r _ _ c b
  · simpa only [one_mul] using scaledCT_basis Model.qs middle code hmiddle 1 (by decide) r stable b hb
  · intro y
    rw [phaseGradient_basis, RegEncoding.toNat_writeNat_of_lt r y.val b y.isLt]
  · intro z hz
    rw [scaledCT_basis Model.qs middle code hmiddle 1 (by decide) r stable _
      (stable r (fun _ h => h) z b hz hb), one_mul, RegEncoding.toNat_writeNat_of_lt _ _ _ hz]

#print axioms phaseGradient_basis
#print axioms constantTranslation_basis

end Hybrid

