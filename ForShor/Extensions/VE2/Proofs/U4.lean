/-
Provenance (VE-P7 promotion). `sf_runs/VE-P7/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-VE2a`
at 5be614020; check-final PASS, every target kernel-checked, axioms [propext, Classical.choice, Quot.sound]; sf-judge
and the sonnet/opus reference judges faithful; transcript clean). Claims: U4Residual, U4Correct. Verbatim except: reference-name
aliases in `Shor.VE2.Reference` (`packages/VE-P7/_judge/Reference.lean`) and pinned `#guard_msgs` axiom checks
appended.
-/
import ForShor.Extensions.VE2.U4

namespace Shor.VE2.U4
open Shor.Cma

theorem sf_list_sum_le {α : Type*} (L : List α) (f : α → ℚ) (p : α → Bool)
    (h : ∀ x ∈ L, f x ≤ if p x then 1 else 0) :
    (L.map f).sum ≤ ((L.filter p).length : ℚ) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hp : p a = true
    · simp only [hp, ite_true] at ha ⊢
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
    · simp only [Bool.not_eq_true] at hp
      simp only [hp] at ha ⊢
      simp at ha ⊢; linarith

theorem sf_list_sum_ge {α : Type*} (L : List α) (f : α → ℚ) (p : α → Bool)
    (h : ∀ x ∈ L, -(if p x then 1 else 0) ≤ f x) :
    -((L.filter p).length : ℚ) ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hp : p a = true
    · simp only [hp, ite_true] at ha ⊢
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
    · simp only [Bool.not_eq_true] at hp
      simp only [hp] at ha ⊢
      simp at ha ⊢; linarith

/-- fractional part of the truncation, per digit -/
noncomputable def sfTheta (m g t : ℕ) (x : ℕ × ℤ) : ℚ :=
  (t : ℚ) * 2 ^ (x.1 + g) / 2 ^ m - (((t * 2 ^ (x.1 + g)) / 2 ^ m : ℕ) : ℚ)

theorem sf_theta_nonneg (m g t : ℕ) (x : ℕ × ℤ) : 0 ≤ sfTheta m g t x := by
  unfold sfTheta
  have h : (((t * 2 ^ (x.1 + g)) / 2 ^ m : ℕ) : ℚ) ≤ ((t * 2 ^ (x.1 + g) : ℕ) : ℚ) / ((2 ^ m : ℕ) : ℚ) :=
    Nat.cast_div_le
  push_cast at h
  linarith

theorem sf_theta_lt (m g t : ℕ) (x : ℕ × ℤ) : sfTheta m g t x < 1 := by
  unfold sfTheta
  have hpos : (0 : ℚ) < 2 ^ m := by positivity
  have h := Nat.lt_div_mul_add (a := t * 2 ^ (x.1 + g)) (b := 2 ^ m) (by positivity)
  have h2 : ((t * 2 ^ (x.1 + g) : ℕ) : ℚ) < (((t * 2 ^ (x.1 + g)) / 2 ^ m : ℕ) : ℚ) * 2 ^ m + 2 ^ m := by
    exact_mod_cast (by omega : t * 2 ^ (x.1 + g) < (t * 2 ^ (x.1 + g)) / 2 ^ m * 2 ^ m + 2 ^ m)
  push_cast at h2
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
  nlinarith

theorem sf_theta_zero (m g t : ℕ) (x : ℕ × ℤ) (h : m ≤ x.1 + g) : sfTheta m g t x = 0 := by
  unfold sfTheta
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  have : t * 2 ^ (x.1 + g) = (t * 2 ^ k) * 2 ^ m := by rw [hk, pow_add]; ring
  rw [this, Nat.mul_div_cancel _ (by positivity)]
  push_cast
  field_simp
  rw [hk, pow_add]; ring

theorem sf_sum_sub {α : Type*} (L : List α) (f g : α → ℚ) :
    (L.map fun x => f x - g x).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sf_identity (N m g t : ℕ) :
    (N : ℚ) * t / 2 ^ m - (Bg N m g t : ℚ) / 2 ^ g =
      (((naf N).map fun x => (x.2 : ℚ) * sfTheta m g t x).sum) / 2 ^ g := by
  have hs := sum_naf N (m + g)
  have hB : (Bg N m g t : ℚ) =
      ((naf N).map fun x => (x.2 : ℚ) * (((t * 2 ^ (x.1 + g)) / 2 ^ m : ℕ) : ℚ)).sum := by
    unfold Bg
    rw [Int.cast_list_sum, List.map_map]
    simp only [Function.comp_def, Int.cast_mul, Int.cast_natCast]
  have hA : ((naf N).map fun x => (x.2 : ℚ) * ((t : ℚ) * 2 ^ (x.1 + g) / 2 ^ m)).sum =
      (N : ℚ) * t / 2 ^ m * 2 ^ g := by
    have : ∀ x ∈ naf N, (x.2 : ℚ) * ((t : ℚ) * 2 ^ (x.1 + g) / 2 ^ m) =
        ((x.2 : ℚ) * 2 ^ ((x.1 : ℤ) - (m + g : ℕ))) * ((t : ℚ) * (2 ^ g * 2 ^ g)) := by
      intro x _
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, pow_add, pow_add]
      field_simp
    rw [List.map_congr_left this, List.sum_map_mul_right, hs]
    rw [zpow_neg, zpow_natCast, pow_add]
    field_simp
  have hsplit : ((naf N).map fun x => (x.2 : ℚ) * sfTheta m g t x).sum =
      ((naf N).map fun x => (x.2 : ℚ) * ((t : ℚ) * 2 ^ (x.1 + g) / 2 ^ m)).sum - (Bg N m g t : ℚ) := by
    rw [hB, ← sf_sum_sub]
    congr 1
    apply List.map_congr_left
    intro x _
    unfold sfTheta; ring
  rw [hsplit, hA]
  field_simp

theorem u4Residual_holds : U4Residual := by
  intro N m g t
  rw [sf_identity]
  have hpos : (0 : ℚ) < 2 ^ g := by positivity
  have hup : ((naf N).map fun x => (x.2 : ℚ) * sfTheta m g t x).sum ≤ (qPlus N m g : ℚ) := by
    unfold qPlus
    apply sf_list_sum_le
    intro x hx
    have h0 := sf_theta_nonneg m g t x
    have h1 := sf_theta_lt m g t x
    rcases digit_of_mem_naf hx with hd | hd <;> rw [hd]
    · by_cases hc : x.1 + g < m
      · simp [hc]; linarith
      · simp [hc, sf_theta_zero m g t x (by omega)]
    · by_cases hc : x.1 + g < m
      · simp [hc]; linarith
      · simp [sf_theta_zero m g t x (by omega)]
  have hlo : -(qMinus N m g : ℚ) ≤ ((naf N).map fun x => (x.2 : ℚ) * sfTheta m g t x).sum := by
    unfold qMinus
    apply sf_list_sum_ge
    intro x hx
    have h0 := sf_theta_nonneg m g t x
    have h1 := sf_theta_lt m g t x
    rcases digit_of_mem_naf hx with hd | hd <;> rw [hd]
    · by_cases hc : x.1 + g < m
      · simp [hc]; linarith
      · simp [sf_theta_zero m g t x (by omega)]
    · by_cases hc : x.1 + g < m
      · simp [hc]; linarith
      · simp [hc, sf_theta_zero m g t x (by omega)]
  constructor
  · rw [neg_div', div_le_div_iff_of_pos_right hpos]; exact hlo
  · rw [div_le_div_iff_of_pos_right hpos]; exact hup

theorem u4Correct_holds : U4Correct := by
  intro N m g x β t ε hx1 hxN hβ hε0 hgood hmargin
  have hC1 := u4Residual_holds N m g t
  have hP : (0 : ℚ) < 2 ^ g := by positivity
  have hqp : 0 ≤ (qPlus N m g : ℚ) / 2 ^ g := by positivity
  have hqm : 0 ≤ (qMinus N m g : ℚ) / 2 ^ g := by positivity
  have hsum : ((qPlus N m g : ℚ) + qMinus N m g) / 2 ^ g =
      (qPlus N m g : ℚ) / 2 ^ g + (qMinus N m g : ℚ) / 2 ^ g := by ring
  rw [hsum] at hmargin
  obtain ⟨hlo, hhi⟩ := hC1
  obtain ⟨hg1, hg2⟩ := abs_le.mp hgood
  have hlt : (Bg N m g t : ℚ) / 2 ^ g < β + 1 := by linarith
  have hgt : (β : ℚ) - 1 < (Bg N m g t : ℚ) / 2 ^ g := by linarith
  have hlt' : (Bg N m g t : ℚ) < ((β : ℚ) + 1) * 2 ^ g := by
    rwa [div_lt_iff₀ hP] at hlt
  have hgt' : ((β : ℚ) - 1) * 2 ^ g < (Bg N m g t : ℚ) := by
    rwa [lt_div_iff₀ hP] at hgt
  unfold u4Pred
  by_cases hov : x + β < N
  · rw [Nat.mod_eq_of_lt hov]
    have : ¬ (N ≤ x + β) := by omega
    simp only [this, decide_false, decide_eq_false_iff_not, not_lt]
    have h1 : (((β : ℤ) + 1) * 2 ^ g : ℤ) ≤ ((x + β : ℕ) : ℤ) * 2 ^ g := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast; omega
    have h2 : (Bg N m g t : ℚ) ≤ ((((x + β : ℕ) : ℤ) * 2 ^ g : ℤ) : ℚ) := by
      have : ((((β : ℤ) + 1) * 2 ^ g : ℤ) : ℚ) ≤ ((((x + β : ℕ) : ℤ) * 2 ^ g : ℤ) : ℚ) := by
        exact_mod_cast h1
      push_cast at this ⊢
      linarith
    exact_mod_cast h2
  · have hle : N ≤ x + β := by omega
    have hmod : (x + β) % N = x + β - N := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    simp only [hle, decide_true, decide_eq_true_iff]
    have h1 : (((x + β - N : ℕ) : ℤ) * 2 ^ g : ℤ) ≤ ((β : ℤ) - 1) * 2 ^ g := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      omega
    have h2 : ((((x + β - N : ℕ) : ℤ) * 2 ^ g : ℤ) : ℚ) < (Bg N m g t : ℚ) := by
      have : ((((x + β - N : ℕ) : ℤ) * 2 ^ g : ℤ) : ℚ) ≤ ((((β : ℤ) - 1) * 2 ^ g : ℤ) : ℚ) := by
        exact_mod_cast h1
      push_cast at this ⊢
      linarith
    exact_mod_cast h2

end Shor.VE2.U4


namespace Shor.VE2.Reference
open Shor.VE2.U4

/-- Reference-name alias (`packages/VE-P7/_judge/Reference.lean`). -/
theorem ve_p7_residual : U4Residual :=
  Shor.VE2.U4.u4Residual_holds

/-- Reference-name alias (`packages/VE-P7/_judge/Reference.lean`). -/
theorem ve_p7_main : U4Correct :=
  Shor.VE2.U4.u4Correct_holds

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p7_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p7_residual

/-- info: 'Shor.VE2.Reference.ve_p7_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p7_main
