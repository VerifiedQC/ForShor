/-
Provenance (VE-2, VE-P24 C1 by hand). The proof of VE-P9's `DiagNormClaim` (`Proofs/Leaf`: `sf_C4`), restricted to
the span of the kets of a predicate.
-/
import ForShor.Extensions.VE2.WinAssembly
import ForShor.Extensions.VE2.Proofs.Leaf

/-! # `DiagOnSpanClaim`, proved -/

open Shor Shor.VE2.Leaf

namespace Shor.VE2

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem span_finsum {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    (P : qs.Basis → Prop) {ψ : qs.State}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ b, P b ∧ φ = qs.ket b}) :
    ∃ (s : Finset qs.Basis) (a : qs.Basis → ℂ), (∀ b ∈ s, P b) ∧ ψ = ∑ b ∈ s, a b • qs.ket b := by
  classical
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨{b}, fun _ => 1, by simpa using hb, by simp⟩
  | zero => exact ⟨∅, fun _ => 0, by simp, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨s, a, hs, rfl⟩ := ihx
    obtain ⟨s', a', hs', rfl⟩ := ihy
    refine ⟨s ∪ s', fun b => (if b ∈ s then a b else 0) + (if b ∈ s' then a' b else 0), ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_union.1 hb with h | h
      · exact hs b h
      · exact hs' b h
    · simp only [add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left (f := fun b => (if b ∈ s then a b else 0) • qs.ket b)]
        · exact Finset.sum_congr rfl fun b hb => by simp [hb]
        · intro b _ hb; simp [hb]
      · rw [← Finset.sum_subset Finset.subset_union_right (f := fun b => (if b ∈ s' then a' b else 0) • qs.ket b)]
        · exact Finset.sum_congr rfl fun b hb => by simp [hb]
        · intro b _ hb; simp [hb]
  | smul c x _ ih =>
    obtain ⟨s, a, hs, rfl⟩ := ih
    exact ⟨s, fun b => c * a b, hs, by simp [Finset.smul_sum, smul_smul]⟩

variable (qs) in
/-- **VE-P24 C1, by hand.** -/
theorem diagOnSpan : DiagOnSpanClaim qs := by
  intro U T η P V hU hV ψ hψ
  obtain ⟨s, a, hs, rfl⟩ := span_finsum P hψ
  have hpt : ∀ b ∈ s, ‖Complex.exp (2 * Real.pi * Complex.I * ((U.turn b : ℝ) : ℂ))
      - Complex.exp (2 * Real.pi * Complex.I * ((T b : ℝ) : ℂ))‖ ≤ 2 * Real.pi * (η : ℝ) := by
    intro b hb
    refine le_trans (Shor.VE2.Reference.ve_p9_phase _ _) ?_
    have h2 : ((distZ (U.turn b - T b) : ℚ) : ℝ) ≤ (η : ℝ) := by exact_mod_cast hU b (hs b hb)
    nlinarith [Real.pi_pos]
  have hVs : V (∑ b ∈ s, a b • qs.ket b) =
      ∑ b ∈ s, (a b * Complex.exp (2 * Real.pi * Complex.I * ((T b : ℝ) : ℂ))) • qs.ket b := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [map_smul, hV b (hs b hb), smul_smul]
  rw [Leaf.sf_diag_op_sum, hVs, ← Finset.sum_sub_distrib]
  simp only [← sub_smul, ← mul_sub]
  by_cases hs0 : s = ∅
  · subst hs0; simp
  obtain ⟨b0, hb0⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
  have hc : 0 ≤ 2 * Real.pi * (η : ℝ) := le_trans (norm_nonneg _) (hpt b0 hb0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Leaf.sf_norm_sq_sum, Leaf.sf_norm_sq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hpt b hb) 2) (by positivity)

end Shor.VE2

/-- info: 'Shor.VE2.diagOnSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.diagOnSpan
