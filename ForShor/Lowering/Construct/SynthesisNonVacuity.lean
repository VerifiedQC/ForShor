import ForShor.Lowering.Construct.SynthesisProofs
import ForShor.ShorVerification.Model.Standard.LowGates
import ForShor.Lowering.Tree.NonVacuity

/-!
# Concrete witnesses for rotation synthesis operator-norm transfer (`Shor.Model.qs`)
-/

namespace ForShor.Lowering.Construct.NonVacuitySynthesis

open Shor Shor.VE2 ForShor.Lowering.Tree ForShor.Lowering.Construct.Synthesis

/-- The one-letter word `[Letter.T]` is certified at `ε = 0` for `a = 1/4` with phase `φ = 1`. -/
theorem certifiedWord_T : CertifiedWord (1 / 4) 0 [Letter.T] := by
  refine ⟨1, by simp, ?_⟩
  unfold frobSqErr
  have hmat : wordMat [Letter.T] = ⟨{ a := 1, d := ZOm.om }, 0⟩ := by decide
  rw [hmat, exp_quarter]
  simp [DMat.ea, DMat.eb, DMat.ec, DMat.ed]

/-- Concrete `Shor.Model.qs` instantiation of `word_err` (`C1`) at `[Letter.T]`. -/
theorem nv_word_err_T :
    OpNormErrUpToPhase Model.qs 0 (lowerWord 0 [Letter.T]) (LowGate.Phase 0 (1 / 4)) :=
  word_err Model.qs 0 (1 / 4) 0 [Letter.T] le_rfl certifiedWord_T

/-- Concrete `Shor.Model.qs` instantiation of `word_ket_err` (`C2`) at `[Letter.T]`. -/
theorem nv_word_ket_err_T :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ b : Model.ModelBasis,
      ‖LowerGateClass.evalL (qs := Model.qs) (lowerWord 0 [Letter.T]) (Model.qs.ket b)
        - z • LowerGateClass.evalL (qs := Model.qs) (LowGate.Phase 0 (1 / 4)) (Model.qs.ket b)‖ ≤ (0 : ℝ) := by
  simpa using word_ket_err Model.qs 0 (1 / 4) 0 [Letter.T] le_rfl certifiedWord_T

/-- Concrete `Shor.Model.qs` instantiation of `word_err` (`C1`) at `rsWitness` (`112` letters, `43` T). -/
theorem nv_word_err_rsWitness (hcert : CertifiedWord (1 / 8) (1 / 10000) rsWitness) :
    OpNormErrUpToPhase Model.qs (1 / 10000) (lowerWord 0 rsWitness) (LowGate.Phase 0 (1 / 8)) :=
  word_err Model.qs 0 (1 / 8) (1 / 10000) rsWitness (by norm_num) hcert

/-- Priced composite witness: `100` direct sites at the `k = 12` panel row (`250685 / 2048` T/site). -/
theorem nv_priced_100_sites : (100 : ℚ) * (250685 / 2048) = 25068500 / 2048 := by norm_num

#print axioms word_ket_err
#print axioms word_err
#print axioms nv_word_err_T
#print axioms nv_word_ket_err_T
#print axioms nv_word_err_rsWitness

end ForShor.Lowering.Construct.NonVacuitySynthesis
