import ForShor.Extensions.VE2.Windowed.ObserveEnum

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open scoped Classical
noncomputable section

variable {p q : NProg} {φ χ : Model.qs.State} {F : Model.qs.State → ℝ}

theorem observedBranch (hp : MeasuredAction p φ χ) (hF : MassObservation F)
    (h : Record) (c : ℂ) (r : Record) :
    F (p.toX.eval (prefixInput h c φ) r) =
      if r ∈ suffixRecords h p.numMeas then
        ((2 : ℝ) ^ p.numMeas)⁻¹ * F (c • χ) else 0 := by
  have heval := (hp.2.2.2.2 h c).2 r
  unfold prefixInput
  rw [heval]
  have hmem := mem_suffixRecords h r p.numMeas
  by_cases hr : r.length = h.length + p.numMeas ∧ r.take h.length = h
  · rw [if_pos hr, if_pos (hmem.mpr hr), hF _ (c • χ), uniformWeight]
  · rw [if_neg hr, if_neg (mt hmem.mp hr)]
    simpa using hF 0 χ

theorem hasSum_observed (hp : MeasuredAction p φ χ) (hF : MassObservation F)
    (h : Record) (c : ℂ) :
    HasSum (fun r : Record => F (p.toX.eval (prefixInput h c φ) r)) (F (c • χ)) := by
  let mass := fun r : Record => F (p.toX.eval (prefixInput h c φ) r)
  have hsum : HasSum mass (∑ r ∈ suffixRecords h p.numMeas, mass r) := by
    apply hasSum_sum_of_ne_finset_zero
    intro r hr
    exact (observedBranch hp hF h c r).trans (if_neg hr)
  have total : (∑ r ∈ suffixRecords h p.numMeas, mass r) = F (c • χ) := by
    calc
      _ = ∑ _r ∈ suffixRecords h p.numMeas, ((2 : ℝ) ^ p.numMeas)⁻¹ * F (c • χ) := by
        refine Finset.sum_congr rfl ?_
        intro r hr
        exact (observedBranch hp hF h c r).trans (if_pos hr)
      _ = F (c • χ) := by
        rw [Finset.sum_const, card_suffixRecords, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [total] at hsum
  exact hsum

theorem publicMass_eq (hp : MeasuredAction p φ χ) (hq : MeasuredAction q φ χ)
    (hF : MassObservation F) (h : Record) (c : ℂ) :
    publicMass F p (prefixInput h c φ) = publicMass F q (prefixInput h c φ) := by
  exact (hasSum_observed hp hF h c).tsum_eq.trans (hasSum_observed hq hF h c).tsum_eq.symm

theorem publicMass_linear_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hp : MeasuredAction p φ χ) (hq : MeasuredAction q φ χ)
    (h : Record) (c : ℂ) (T : Model.qs.State →ₗ[ℂ] E) :
    publicMass (fun v => ‖T v‖ ^ 2) p (prefixInput h c φ) =
      publicMass (fun v => ‖T v‖ ^ 2) q (prefixInput h c φ) := by
  refine publicMass_eq hp hq ?_ h c
  intro a v
  simp only [map_smul, norm_smul, mul_pow]

#print axioms mem_suffixRecords
#print axioms card_suffixRecords
#print axioms uniformWeight
#print axioms observedBranch
#print axioms hasSum_observed
#print axioms publicMass_eq
#print axioms publicMass_linear_eq

end
end Shor.VE2.Native.GeneralLeaf
