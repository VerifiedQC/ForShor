import ApproxQFT.Proofs.TruncatedKernelDefs
import ForShor.ShorVerification.Implementation.QFT.Proofs.Decomposition

namespace Hybrid

open Shor ArithmeticAQFT
open scoped BigOperators

/-- Normalized positive-sign Fourier kernel. The label is an integer before
reduction, so the same expression also represents a negative translation. -/
noncomputable def fourierKet (qs : QSemantics) [RegEncoding qs.Basis]
    (r : Reg) (label : ℤ) (b : qs.Basis) : qs.State :=
  ((1 / Real.sqrt (ASize r : ℝ) : ℂ)) •
    ∑ y : Fin (ASize r), turnPhase ((label : ℚ) * y.val / ASize r) •
      qs.ket (RegEncoding.writeNat r y.val b)

theorem turnPhase_integer (z : ℤ) : turnPhase (z : ℚ) = 1 := by
  unfold turnPhase
  rw [show (((2 * Real.pi * (((z : ℚ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (z : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

theorem phase_emod {m y : ℕ} (hm : 0 < m) (x : ℤ) :
    turnPhase (((x % (m : ℤ) : ℤ) : ℚ) * y / m) =
      turnPhase ((x : ℚ) * y / m) := by
  have hd : (m : ℚ) ≠ 0 := by positivity
  have hdiv : (x % (m : ℤ) : ℤ) + (m : ℤ) * (x / (m : ℤ) : ℤ) = x :=
    by simpa [Int.add_comm] using Int.mul_ediv_add_emod x m
  have hcast : ((x % (m : ℤ) : ℤ) : ℚ) + (m : ℚ) * ((x / (m : ℤ) : ℤ) : ℚ) = x := by
    exact_mod_cast hdiv
  have ha : (x : ℚ) * y / m =
      ((x % (m : ℤ) : ℤ) : ℚ) * y / m + (((x / (m : ℤ) : ℤ) * (y : ℤ) : ℤ) : ℚ) := by
    rw [← hcast]
    push_cast
    field_simp
  rw [ha, turnPhase_add, turnPhase_integer, mul_one]

theorem qftPhase_eq_turnPhase (m x y : ℕ) :
    qftPhase m x y = turnPhase ((x : ℚ) * y / m) := by
  rw [← exp_phaseProd_eq_qftPhase]
  unfold turnPhase
  congr 1
  push_cast
  ring

theorem qft_ket (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    (r : Reg) (b : qs.Basis) :
    qs.eval (Gate.QFT (ExtReg.ofReg r)) (qs.ket b) =
      fourierKet qs r (RegEncoding.toNat r b : ℤ) b := by
  rw [QFTSemantics.eval_QFT_ket]
  unfold fourierKet
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp [qftPhase_eq_turnPhase, ASize, ExtReg.width, ExtReg.toNat, ExtReg.ofReg]

theorem evalLow_sum (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    {ι : Type} (t : Finset ι) (f : ι → qs.State) (G : LowGate) :
    LowerGateClass.evalL (qs := qs) G (∑ i ∈ t, f i) =
      ∑ i ∈ t, LowerGateClass.evalL (qs := qs) G (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using LowerGateClass.evalL_smul (qs := qs) G (0 : ℂ) (0 : qs.State)
  | insert x t hx ih => simp [Finset.sum_insert hx, LowerGateClass.evalL_add, ih]

theorem fourierKet_periodic (qs : QSemantics) [RegEncoding qs.Basis]
    (r : Reg) (x : ℤ) (b : qs.Basis) :
    fourierKet qs r (x % ASize r) b = fourierKet qs r x b := by
  unfold fourierKet
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [phase_emod (by simp [ASize] : 0 < ASize r)]

theorem fourierKet_write (qs : QSemantics) [RegEncoding qs.Basis]
    (r : Reg) (x : ℤ) (n : ℕ) (b : qs.Basis) :
    fourierKet qs r x (RegEncoding.writeNat r n b) = fourierKet qs r x b := by
  unfold fourierKet
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [RegEncoding.writeNat_overwrite]

/-- The exact reached-state phase law is enough on the individual Fourier
components, including when the incoming accumulator label is nonzero. -/
theorem kick_fourierKet
    (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (r : Reg) (G : LowGate) (x : ℤ) (δ : ℚ) (b : qs.Basis)
    (hG : ∀ y : Fin (ASize r),
      LowerGateClass.evalL (qs := qs) G (qs.ket (RegEncoding.writeNat r y.val b)) =
        turnPhase (δ * y.val / ASize r) • qs.ket (RegEncoding.writeNat r y.val b))
    (u : ℤ) (hu : (u : ℚ) = x + δ) :
    LowerGateClass.evalL (qs := qs) G (fourierKet qs r x b) = fourierKet qs r u b := by
  unfold fourierKet
  rw [LowerGateClass.evalL_smul, evalLow_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [LowerGateClass.evalL_smul, hG y, smul_smul, ← turnPhase_add, hu]
  congr 3
  ring

def fourierTranslate (F G : LowGate) : LowGate := F ;; G ;; F.adj

/-- The modular destination chosen by the desired semantic translation. -/
def translatedLabel (r : Reg) (x δ : ℤ) : ℕ := ((x + δ) % ASize r).toNat

theorem translatedLabel_lt (r : Reg) (x δ : ℤ) :
    translatedLabel r x δ < ASize r := by
  have hm : 0 < ASize r := by simp [ASize]
  have hp : 0 < (ASize r : ℤ) := by exact_mod_cast hm
  have hlt := Int.emod_lt_of_pos (x + δ) hp
  change ((x + δ) % (ASize r : ℤ)).toNat < _
  omega

theorem fourierTranslate_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (r : Reg) (F G : LowGate) (δ : ℤ) (b : qs.Basis)
    (entry : LowerGateClass.evalL (qs := qs) F (qs.ket b) =
      fourierKet qs r (RegEncoding.toNat r b : ℤ) b)
    (hG : ∀ y : Fin (ASize r),
      LowerGateClass.evalL (qs := qs) G (qs.ket (RegEncoding.writeNat r y.val b)) =
        turnPhase ((δ : ℚ) * y.val / ASize r) • qs.ket (RegEncoding.writeNat r y.val b))
    (exit : ∀ z < ASize r,
      LowerGateClass.evalL (qs := qs) F (qs.ket (RegEncoding.writeNat r z b)) =
        fourierKet qs r (z : ℤ) (RegEncoding.writeNat r z b)) :
    LowerGateClass.evalL (qs := qs) (fourierTranslate F G) (qs.ket b) =
      qs.ket (RegEncoding.writeNat r (translatedLabel r (RegEncoding.toNat r b : ℤ) δ) b) := by
  let x : ℤ := (RegEncoding.toNat r b : ℤ)
  let z := translatedLabel r x δ
  have hz : (z : ℤ) = (x + δ) % ASize r := by
    unfold z translatedLabel
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (show 0 < ASize r by simp [ASize]).ne'))
  have hex := exit z (translatedLabel_lt r x δ)
  rw [fourierKet_write, hz, fourierKet_periodic] at hex
  simp only [fourierTranslate, LowerGateClass.evalL_seq]
  rw [entry, kick_fourierKet qs r G x (δ : ℚ) b hG (x+δ) (by push_cast; rfl), ← hex]
  exact LowerGateClass.evalL_adj_apply (qs := qs) F _

#print axioms phase_emod
#print axioms qft_ket
#print axioms kick_fourierKet
#print axioms fourierTranslate_basis

end Hybrid

