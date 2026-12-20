import ForShor.Extensions.VE2.Windowed.Observe

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open scoped Classical
noncomputable section

theorem mem_suffixRecords (h r : Record) (n : ℕ) :
    r ∈ suffixRecords h n ↔ r.length = h.length + n ∧ r.take h.length = h := by
  rw [suffixRecords, Finset.mem_image]
  constructor
  · rintro ⟨u, _, rfl⟩
    exact ⟨by rw [List.length_append, List.length_ofFn], by rw [List.take_left]⟩
  · rintro ⟨hlen, hpre⟩
    have hdrop : (r.drop h.length).length = n := by
      rw [List.length_drop, hlen, Nat.add_sub_cancel_left]
    have hex : ∃ u : Fin n → Bool, List.ofFn u = r.drop h.length := by
      rw [← hdrop]
      exact ⟨_, List.ofFn_get _⟩
    obtain ⟨u, hu⟩ := hex
    refine ⟨u, Finset.mem_univ _, ?_⟩
    rw [hu]
    simpa only [hpre] using List.take_append_drop h.length r

theorem card_suffixRecords (h : Record) (n : ℕ) :
    (suffixRecords h n).card = 2 ^ n := by
  have hinj : Function.Injective (fun u : Fin n → Bool => h ++ List.ofFn u) := by
    intro u v huv
    exact List.ofFn_injective (List.append_cancel_left huv)
  rw [suffixRecords, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem uniformWeight (n : ℕ) :
    ‖((1 / Real.sqrt 2 : ℝ) : ℂ) ^ n‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← pow_mul, Nat.mul_comm n 2, pow_mul, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_pow]

end
end Shor.VE2.Native.GeneralLeaf
