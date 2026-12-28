import ForShor.Lowering.Tree.Transfer
import ForShor.ShorVerification.Model.Standard.LowGates

/-!
# Sharpness of the factor-one transfer

`probMeas_weighted_dist_one_sharp`: the constant `1` of
`probMeas_weighted_dist_one` cannot be lowered. The witness is a one-qubit pair
of real states at the standard model `Shor.Model.qs`. This module imports the
standard model, so it is outside the closure of `ForShor.Lowering.Tree`.
-/

namespace Shor
open Gate
open Operations
open Classical

namespace Model.TwoLevel

/-- One qubit (`0`) and its two basis states. -/
def r1 : Reg := Reg.singleton 0
def b0 : ModelBasis := fun _ => false
def b1 : ModelBasis := fun q => decide (q = 0)

theorem regSize_r1 : regSize r1 = 1 := by
  simp [r1, Reg.singleton, regSize, Reg.width]

theorem mToNat_b0 : mToNat r1 b0 = 0 := by
  simp [mToNat, r1, Reg.singleton, b0]

theorem mToNat_b1 : mToNat r1 b1 = 1 := by
  simp [mToNat, r1, Reg.singleton, b1, Nat.bit_true_apply]

theorem b0_ne_b1 : b0 ≠ b1 := fun h => by
  have := congrFun h 0
  simp [b0, b1] at this

/-- The real two-level state `u |0⟩ + v |1⟩`. -/
noncomputable def psi (u v : ℝ) : State :=
  Finsupp.single b0 (u : ℂ) + Finsupp.single b1 (v : ℂ)

theorem apply0 (u v : ℝ) : psi u v b0 = u := by
  simp [psi, b0_ne_b1.symm]

theorem apply1 (u v : ℝ) : psi u v b1 = v := by
  simp [psi, b0_ne_b1]

theorem apply_other (u v : ℝ) (b : ModelBasis) (h0 : b ≠ b0) (h1 : b ≠ b1) :
    psi u v b = 0 := by
  simp [psi, Ne.symm h0, Ne.symm h1]

theorem nsq (u v : ℝ) : ‖psi u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [norm_sq_eq_sum]
  have hsub : (psi u v).support ⊆ {b0, b1} := by
    intro x hx
    by_contra hx'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    exact (Finsupp.mem_support_iff.mp hx) (apply_other u v x hx'.1 hx'.2)
  rw [Finset.sum_subset hsub (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]),
    Finset.sum_pair b0_ne_b1, apply0, apply1, Complex.normSq_ofReal,
    Complex.normSq_ofReal]
  ring

theorem filter0 (u v : ℝ) : measFilter r1 0 (psi u v) = psi u 0 := by
  refine Finsupp.ext fun b => ?_
  rw [measFilter_apply]
  by_cases h : b = b0
  · subst h; simp [mToNat_b0, apply0]
  · by_cases h1 : b = b1
    · subst h1; simp [mToNat_b1, apply1]
    · simp [apply_other _ _ _ h h1]

theorem filter1 (u v : ℝ) : measFilter r1 1 (psi u v) = psi 0 v := by
  refine Finsupp.ext fun b => ?_
  rw [measFilter_apply]
  by_cases h : b = b0
  · subst h; simp [mToNat_b0, apply0]
  · by_cases h1 : b = b1
    · subst h1; simp [mToNat_b1, apply1]
    · simp [apply_other _ _ _ h h1]

theorem probMeas0 (u v : ℝ) :
    MeasureClass.probMeas (qs := Shor.Model.qs) r1 0 (psi u v) = u ^ 2 := by
  have : MeasureClass.measProj (qs := Shor.Model.qs) r1 0 (psi u v) = psi u 0 :=
    filter0 u v
  rw [MeasureClass.probMeas_born, this, nsq]; ring

theorem probMeas1 (u v : ℝ) :
    MeasureClass.probMeas (qs := Shor.Model.qs) r1 1 (psi u v) = v ^ 2 := by
  have : MeasureClass.measProj (qs := Shor.Model.qs) r1 1 (psi u v) = psi 0 v :=
    filter1 u v
  rw [MeasureClass.probMeas_born, this, nsq]; ring

theorem psi_sub (u v : ℝ) : psi u v - psi v u = psi (u - v) (v - u) := by
  simp only [psi, Complex.ofReal_sub, Finsupp.single_sub]
  abel

end Model.TwoLevel

private theorem sharp_scalars (c : ℝ) (hc : c < 1) :
    ∃ u v k s : ℝ, c < s ∧ 0 < k ∧ 0 < s ∧ u ^ 2 + v ^ 2 = 1 ∧ (u - v) ^ 2 = 2 * k ^ 2 ∧
      v ^ 2 - u ^ 2 = -(2 * s * k) := by
  have hcm : c ≤ max c 0 := le_max_left _ _
  have hm1 : max c 0 < 1 := max_lt hc one_pos
  have hm0 : 0 ≤ max c 0 := le_max_right _ _
  obtain ⟨m, hcm, hm1, hm0⟩ : ∃ m : ℝ, c ≤ m ∧ m < 1 ∧ 0 ≤ m := ⟨_, hcm, hm1, hm0⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (m + 1) / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; linarith
  have hs1 : s < 1 := by rw [hsdef]; linarith
  have hcs : c < s := by rw [hsdef]; linarith
  have hk : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hk2 : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have ht : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  generalize Real.sqrt (1 - s ^ 2) = k at hk hk2
  generalize Real.sqrt 2 = t at ht ht2
  refine ⟨(s + k) / t, (s - k) / t, k, s, hcs, hk, hs0, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ht2]; nlinarith
  · have : (s + k) / t - (s - k) / t = 2 * k / t := by ring
    rw [this, div_pow, ht2]; ring
  · rw [div_pow, div_pow, ht2]; ring

/-- **The factor `1` is sharp.** For every `c < 1` there are unit states (at the
standard model, one qubit) whose weighted outcome probabilities differ by more
than `c · ‖ψ - φ‖`. -/
theorem probMeas_weighted_dist_one_sharp :
    ∀ c : ℝ, c < 1 →
      ∃ (r : Reg) (Q : ℕ) (w : Fin Q → ℝ) (ψ φ : Shor.Model.qs.State),
        (∀ o, 0 ≤ w o ∧ w o ≤ 1) ∧ ‖ψ‖ = 1 ∧ ‖φ‖ = 1 ∧ 2 ^ regSize r ≤ Q ∧
        c * ‖ψ - φ‖ <
          |(∑ o : Fin Q, w o * MeasureClass.probMeas (qs := Shor.Model.qs) r o.1 ψ)
            - (∑ o : Fin Q, w o * MeasureClass.probMeas (qs := Shor.Model.qs) r o.1 φ)| := by
  intro c hc
  obtain ⟨u, v, k, s, hcs, hk, hs0, huv, hdiff, hdv⟩ := sharp_scalars c hc
  have hnormψ : ‖Model.TwoLevel.psi u v‖ = 1 := by
    have h := Model.TwoLevel.nsq u v
    rw [huv] at h
    nlinarith [norm_nonneg (Model.TwoLevel.psi u v)]
  have hnormφ : ‖Model.TwoLevel.psi v u‖ = 1 := by
    have h := Model.TwoLevel.nsq v u
    rw [add_comm, huv] at h
    nlinarith [norm_nonneg (Model.TwoLevel.psi v u)]
  have hdist : ‖Model.TwoLevel.psi u v - Model.TwoLevel.psi v u‖ = 2 * k := by
    rw [Model.TwoLevel.psi_sub]
    have h := Model.TwoLevel.nsq (u - v) (v - u)
    have e : (v - u) ^ 2 = (u - v) ^ 2 := by ring
    have h2 : ‖Model.TwoLevel.psi (u - v) (v - u)‖ ^ 2 = (2 * k) ^ 2 := by
      rw [h, e, hdiff]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp h2
  have hsum : |(∑ o : Fin 2, (fun o : Fin 2 => (o.1 : ℝ)) o *
        MeasureClass.probMeas (qs := Shor.Model.qs) Model.TwoLevel.r1 o.1 (Model.TwoLevel.psi u v))
      - (∑ o : Fin 2, (fun o : Fin 2 => (o.1 : ℝ)) o *
        MeasureClass.probMeas (qs := Shor.Model.qs) Model.TwoLevel.r1 o.1 (Model.TwoLevel.psi v u))|
      = 2 * s * k := by
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, zero_add]
    rw [Model.TwoLevel.probMeas1, Model.TwoLevel.probMeas1, hdv, abs_neg]
    exact abs_of_pos (by positivity)
  refine ⟨Model.TwoLevel.r1, 2, fun o => (o.1 : ℝ), Model.TwoLevel.psi u v, Model.TwoLevel.psi v u, ?_, hnormψ, hnormφ, ?_, ?_⟩
  · intro o
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have : o.1 ≤ 1 := Nat.lt_succ_iff.mp o.2
    show (o.1 : ℝ) ≤ 1
    exact_mod_cast this
  · rw [Model.TwoLevel.regSize_r1]; norm_num
  · rw [hsum, hdist]
    nlinarith [mul_pos (sub_pos.2 hcs) hk]

end Shor
