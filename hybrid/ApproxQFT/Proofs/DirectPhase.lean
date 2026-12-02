import ApproxQFT.Plan
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.NaiveLeaf
import ForShor.ShorVerification.Implementation.QFT.Proofs.Decomposition
import ForShor.ShorVerification.Implementation.Shor.Proofs.NaiveShor.OrderFindingAnalysis

namespace ArithmeticAQFT

open Shor Shor.LowerGateClass

/-- Positive weight even at the highest position in an unsigned register. -/
def unsignedTerm (r : Reg) (i : Fin r.width) : ℕ × ℤ := (r.get i, 2 ^ i.val)

noncomputable def CrossPair.exponent {Basis : Type*} [RegEncoding Basis] {r : Reg}
    (b : Basis) (p : CrossPair r) : ℂ :=
  signedPairExponent (qftPhi (regSize r)) b
    (unsignedTerm (leftReg r) p.1) (unsignedTerm (rightReg r) p.2)

/-- The same list indexes the emitted gates and their scalar contributions. -/
theorem eval_phaseProgram_ket {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {r : Reg} (pairs : List (CrossPair r)) (b : qs.Basis) :
    evalL (qs := qs) (phaseProgram pairs) (qs.ket b) =
      Complex.exp ((pairs.map (CrossPair.exponent b)).sum) • qs.ket b := by
  apply evalL_sequence_of_diagonal
  induction pairs with
  | nil => exact .nil
  | cons p ps ih =>
    refine .cons ?_ ih
    have h := evalL_signedPairPhase_ket (qs := qs) (qftPhi (regSize r))
      (unsignedTerm (leftReg r) p.1) (unsignedTerm (rightReg r) p.2) b
    have angle_eq : p.angle = qftPhi (regSize r) *
        ((unsignedTerm (leftReg r) p.1).2 : ℚ) * ((unsignedTerm (rightReg r) p.2).2 : ℚ) := by
      simp only [CrossPair.angle, qftPhi, unsignedTerm, Int.cast_pow, Int.cast_ofNat, pow_add]
      ring
    simpa only [CrossPair.gate, angle_eq, CrossPair.control, CrossPair.target, CrossPair.exponent,
      unsignedTerm] using h

theorem unsignedTerm_sum {Basis : Type*} [RegEncoding Basis] (r : Reg) (b : Basis) :
    (((List.finRange r.width).map (unsignedTerm r)).map (signedTermValue b)).sum =
      (RegEncoding.toNat r b : ℤ) := by
  rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  have h := sum_two_pow_toNat_testBit r.width (RegEncoding.toNat r b)
    (RegEncoding.toNat_lt_ASize r b)
  rw [← Fin.sum_univ_eq_sum_range] at h
  calc
    _ = ∑ i : Fin r.width, ((2 ^ i.val * ((RegEncoding.toNat r b).testBit i.val).toNat : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hb := RegEncoding.bit_eq_testBit_toNat r b i
      cases hv : (RegEncoding.toNat r b).testBit i.val <;>
        simp [Function.comp_apply, signedTermValue, unsignedTerm, basisBitInt, hb, hv]
    _ = _ := by exact_mod_cast h

theorem eval_fullPhase_ket {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (r : Reg) (b : qs.Basis) :
    evalL (qs := qs) (phaseProgram (CrossPair.all r)) (qs.ket b) =
      qftPhase (ASize r) (RegEncoding.toNat (leftReg r) b)
        (RegEncoding.toNat (rightReg r) b) • qs.ket b := by
  rw [eval_phaseProgram_ket, ← exp_phaseProd_eq_qftPhase]
  congr 2
  have h := sum_signedPairExponent (qftPhi (regSize r)) b
    ((List.finRange (leftReg r).width).map (unsignedTerm (leftReg r)))
    ((List.finRange (rightReg r).width).map (unsignedTerm (rightReg r)))
  rw [unsignedTerm_sum, unsignedTerm_sum] at h
  simp only [CrossPair.all, List.map_flatMap, List.map_map, CrossPair.exponent,
    List.flatMap_map, Function.comp_def] at h ⊢
  rw [h]
  unfold qftPhi Angle.toReal ASize
  push_cast
  ring

end ArithmeticAQFT
