import ForShor.Lowering.Construct.DirtyToffoli
import ForShor.Lowering.Construct.DirtyToffoliNonVacuity

/-!
# Strengthened negative control for the measured four-T dirty-target Toffoli

Re-exports `DirtyToffoli.measured_construction` and `DirtyToffoli.measured_needs_correction`
 together with the strengthened existential negative control `measured_needs_correction_exists`
(distinct qubits `0..3`, both controls set, helper clean, and `QubitCount.allocBits r 1 = {3}`).
-/

namespace ForShor.Lowering.Construct.DirtyToffoli

open Shor Shor.VE2 ForShor.Lowering.Tree ForShor.Lowering.Construct.X
open ForShor.Lowering.Construct.DirtyToffoliNonVacuity

/-- Strengthened existential negative control: there exist a register `r` with
`QubitCount.allocBits r 1 = {h}`, pairwise distinct wires `c₁, c₂, t, h`, and a basis ket `b` with
both controls set (`bit c₁ b = true`, `bit c₂ b = true`) and helper clean (`bit h b = false`) for
which the uncorrected measured circuit does not agree with the Toffoli. -/
theorem measured_needs_correction_exists
    (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs] :
    ∃ (r : ExtReg) (c₁ c₂ t h : ℕ) (b : qs.Basis),
      c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t ∧ c₁ ≠ h ∧ c₂ ≠ h ∧ h ≠ t ∧
      QubitCount.allocBits r 1 = {h} ∧
      RegEncoding.bit c₁ b = true ∧ RegEncoding.bit c₂ b = true ∧ RegEncoding.bit h b = false ∧
      evalChX (measuredNoFix r c₁ c₂ t h) [⟨1, [], qs.ket b⟩]
        ≠ [⟨1, [false], ((1 / Real.sqrt (2 : ℝ) : ℂ)) • qs.ket (toffoliBasis c₁ c₂ t b)⟩,
           ⟨1, [true], ((1 / Real.sqrt (2 : ℝ) : ℂ)) • qs.ket (toffoliBasis c₁ c₂ t b)⟩] := by
  let b : qs.Basis := wset 2 true (wset 1 true (wset 0 true (RegEncoding.zero : qs.Basis)))
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have h12 : (1 : ℕ) ≠ 2 := by decide
  have h03 : (0 : ℕ) ≠ 3 := by decide
  have h13 : (1 : ℕ) ≠ 3 := by decide
  have h32 : (3 : ℕ) ≠ 2 := by decide
  have hb0 : RegEncoding.bit 0 b = true := by
    dsimp [b]; rw [bit_wset_ne h02, bit_wset_ne h01, bit_wset_self]
  have hb1 : RegEncoding.bit 1 b = true := by
    dsimp [b]; rw [bit_wset_ne h12, bit_wset_self]
  have hb3 : RegEncoding.bit 3 b = false := by
    dsimp [b]
    rw [bit_wset_ne h32, bit_wset_ne h13.symm, bit_wset_ne h03.symm, RegEncoding.bit_zero]
  exact ⟨resOf 3, 0, 1, 2, 3, b, h01, h02, h12, h03, h13, h32, allocBits_resOf 3,
    hb0, hb1, hb3,
    measured_needs_correction qs (resOf 3) 0 1 2 3 h01 h02 h12 h03 h13 h32 b hb0 hb1 hb3⟩

#print axioms measured_construction
#print axioms measured_needs_correction
#print axioms measured_needs_correction_exists

end ForShor.Lowering.Construct.DirtyToffoli
