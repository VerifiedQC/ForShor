/-
Provenance (VE-P1 non-vacuity, owed by run1). New, by hand.
-/
import ForShor.Extensions.W1.Targets
import ForShor.ShorVerification.Model.Standard.Gates
import ForShor.ShorVerification.Model.Standard.LowGates
import ForShor.ShorVerification.Model.Standard.State

/-!
# VE-P1 non-vacuity

The hypotheses of `SCWindowEqIQFT` (and so, with `S = True`, those of `SCWindowEqIQFTOn`) hold together in ForShor's
standard model `Model.qs`: one window of width 1, pool qubit 1, exponent qubit 0, identity gates, all-zero input
(`ve_p1_nonvacuous`, the target of `packages/VE-P1/_judge/NonVacuity.lean`). So `Shor.W1.scWindowEqIQFTOn_holds`
is not vacuously true.
-/

open Shor Shor.W1

namespace Shor.W1.NV

theorem toNat_zero_basis {B : Type*} [RegEncoding B] (r : Reg) :
    RegEncoding.toNat r (RegEncoding.zero : B) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < r.width
  · rw [← Lookup.bit_qAt r _ hi, RegEncoding.bit_zero]
  · have hlt := RegEncoding.toNat_lt_ASize r (RegEncoding.zero : B)
    have hle : 2 ^ r.width ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [ASize, regSize] at hlt
    exact Nat.testBit_eq_false_of_lt (by omega)

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [MeasureClass qs]

theorem blockDiag_id (R : Reg) : BlockDiag qs R Gate.id (fun _ => Gate.id) := by
  intro φ
  simp only [Frame.eval_id]
  exact (MeasureClass.measProj_complete R φ).symm.trans
    (Fin.sum_univ_eq_sum_range (fun v => MeasureClass.measProj (qs := qs) R v φ) _)

theorem actsOff_id (Q : List ℕ) : ActsOff qs Gate.id Q := by
  intro q _ φ
  refine ⟨fun o => ?_, ?_, ?_⟩ <;> simp only [Frame.eval_id]

end Shor.W1.NV

open Shor.W1.NV in
/-- **VE-P1 non-vacuity.** -/
theorem Shor.W1.Reference.ve_p1_nonvacuous :
    ∃ (A X : ℕ → Reg) (x : ExtReg) (b₀ : Model.qs.Basis),
      regSize x.active = windowOffset A 1 ∧
      (∀ i < 1, (X i).width = (A i).width) ∧
      (∀ i < 1, ∀ t < (A i).width,
        Lookup.qAt (X i) t = Lookup.qAt x.active (windowOffset A 1 - windowOffset A i - (A i).width + t)) ∧
      (∀ i < 1, BlockDiag Model.qs (A i) Gate.id (fun _ => Gate.id)) ∧
      (∀ i < 1, BlockDiag Model.qs (X i) Gate.id (fun _ => Gate.id)) ∧
      (∀ i < 1, (v : ℕ) → ActsOff Model.qs Gate.id
        (x.active.qubits ++ ((List.range 1).flatMap fun i => (A i).qubits))) ∧
      (∀ i < 1, (A i).qubits.Disjoint x.active.qubits) ∧
      RegEncoding.toNat x.active b₀ = 0 ∧ (∀ i < 1, RegEncoding.toNat (A i) b₀ = 0) := by
  refine ⟨fun _ => Reg.interval 1 1, fun _ => Reg.interval 0 1, ExtReg.ofReg (Reg.interval 0 1),
    RegEncoding.zero, ?_, ?_, ?_, fun _ _ => blockDiag_id _, fun _ _ => blockDiag_id _,
    fun _ _ _ => actsOff_id _, ?_, toNat_zero_basis _, fun _ _ => toNat_zero_basis _⟩
  · simp [windowOffset, regSize, Reg.width, Reg.interval, ExtReg.ofReg]
  · intro i _
    simp [Reg.width, Reg.interval]
  · intro i hi t ht
    obtain rfl : i = 0 := by omega
    have ht' : t < 1 := by simpa [Reg.width, Reg.interval] using ht
    obtain rfl : t = 0 := by omega
    simp [windowOffset, Reg.width, Reg.interval, ExtReg.ofReg]
  · intro i _ q h1 h2
    simp [Reg.interval, ExtReg.ofReg] at h1 h2
    omega

/-- info: 'Shor.W1.Reference.ve_p1_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Reference.ve_p1_nonvacuous
