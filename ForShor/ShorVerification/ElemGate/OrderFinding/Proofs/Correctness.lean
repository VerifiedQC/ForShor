import ForShor.ShorVerification.ElemGate.OrderFinding.Statement
import ForShor.ShorVerification.ElemGate.DesignParameters.Main

/-!
# Lemmas for the correctness of order finding as a program
-/

namespace Shor

/-- The all-zeros state is clean on every pool. -/
theorem cleanOn_zero {qs : QSemantics} [RegEncoding qs.Basis] (pool : Reg) :
    CleanOn qs pool (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
  .ket _ (toNat_eq_zero_of_bits pool _ fun q _ => RegEncoding.bit_zero q)

/-- Measuring after scaling a state by `z` succeeds with `‖z‖ ^ 2` times the probability. -/
theorem findsOrderProbability_smul {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs] (T : ℕ → ℕ)
    (verify : ℕ → Bool) (x : Reg) (r Q : ℕ) (z : ℂ) (φ : qs.State) :
    findsOrderProbability T verify x r Q (z • φ) = ‖z‖ ^ 2 * findsOrderProbability T verify x r Q φ := by
  simp only [findsOrderProbability, probability_of_success, MeasureClass.probMeas, map_smul, norm_smul, mul_pow,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Shor
