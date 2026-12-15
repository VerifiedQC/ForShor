/-
Provenance (VE-2, the error budget's closed-form terms; by hand, V4/V7/V8 glue). IF source: OB
(`IFV/validation/variant_e_of_closure.2026-10-11T084300/error_recovery/of_budget.py`): `u4_margin` (OB:38–41),
`qft_error` (OB:43–48), `readout_omission` (OB:54–56), `budget` (OB:117–122). IF evaluates π as `22/7`; here π is
`Real.pi` (bounded by Mathlib's `Real.pi_lt_d4`), so every bound below is at most IF's own figure.
-/
import ForShor.Extensions.VE2.U4
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# VE-2 error budget: U4 margin, Eqft, Eom

* **NAF weight.** `length_nafFrom_le`: `k ≤ 2^n → |nafFrom j k| ≤ n/2 + 1`. Hence for every `N ≤ 2^2048`, at most
  1025 digits truncate, and the signed-U4 margin `1 − 2^{−21} − (q₊ + q₋)/2^g` is positive for every `g ≥ 14`
  (`u4_margin_e`), so `U4Correct` (VE-P7) applies at (e) for every modulus (`u4_correct_e`).
* **Eom** (`eomSum`, IF `readout_omission` without `2π`): `eomSum L c ≤ (L − c)/2^c`;
  `2π · eomSum 4096 26 ≤ 3.81121e-4` (`eom_e`).
* **Eqft** (`qftCensus`, IF `qft_error` without `π`, the pinned parity-gradient layer census): exact closed form
  `(w + 2 − p)/2^p − 2^{−(w+1)}` for `3 ≤ p ≤ w + 1` (`qftCensus_eq`);
  `2 · 157 · π · (q(2106, 31) + q(2049, 31)) ≤ 1.88274e-3` (`eqft_e`).
-/

namespace Shor.VE2.Budget

open Shor.Cma Shor.VE2.U4

/-! ## NAF weight -/

theorem nafFrom_zero (j : ℕ) : nafFrom j 0 = [] := by
  rw [nafFrom]; simp

theorem nafFrom_even {j k : ℕ} (h0 : k ≠ 0) (h2 : k % 2 ≠ 1) : nafFrom j k = nafFrom (j + 1) (k / 2) := by
  rw [nafFrom]; simp [h0, h2]

theorem nafFrom_odd_one {j k : ℕ} (h0 : k ≠ 0) (h2 : k % 2 = 1) (h4 : k % 4 = 1) :
    nafFrom j k = (j, 1) :: nafFrom (j + 1) (k / 2) := by
  rw [nafFrom]; simp [h0, h2, h4]

theorem nafFrom_odd_three {j k : ℕ} (h0 : k ≠ 0) (h2 : k % 2 = 1) (h4 : k % 4 ≠ 1) :
    nafFrom j k = (j, -1) :: nafFrom (j + 1) ((k + 1) / 2) := by
  rw [nafFrom]; simp [h0, h2, h4]

/-- After an odd digit the remainder is even, so the next step is a zero digit. -/
theorem length_nafFrom_even_le {j k1 : ℕ} (hk1 : k1 % 2 = 0) :
    (nafFrom j k1).length = (nafFrom (j + 1) (k1 / 2)).length := by
  by_cases hz : k1 = 0
  · subst hz; simp [nafFrom_zero]
  · rw [nafFrom_even hz (by omega)]

/-- **NAF weight.** A number `≤ 2^n` has at most `n/2 + 1` nonzero NAF digits. -/
theorem length_nafFrom_le (k : ℕ) : ∀ (j n : ℕ), k ≤ 2 ^ n → (nafFrom j k).length ≤ n / 2 + 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j n hk
    by_cases h0 : k = 0
    · subst h0; simp [nafFrom_zero]
    by_cases h2 : k % 2 = 1
    · by_cases hn : n < 2
      · -- k ≤ 2 and odd: k = 1, a single digit
        have hk1 : k = 1 := by interval_cases n <;> simp at hk <;> omega
        subst hk1
        rw [nafFrom_odd_one (by norm_num) (by norm_num) (by norm_num)]
        simp [nafFrom_zero]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hp : (2 : ℕ) ^ (m + 2) = 2 ^ m * 4 := by rw [pow_add]; norm_num
      rw [hp] at hk
      by_cases h4 : k % 4 = 1
      · rw [nafFrom_odd_one h0 h2 h4, List.length_cons, length_nafFrom_even_le (by omega)]
        have := ih (k / 2 / 2) (by omega) (j + 1 + 1) m (by omega)
        omega
      · rw [nafFrom_odd_three h0 h2 h4, List.length_cons, length_nafFrom_even_le (by omega)]
        have := ih ((k + 1) / 2 / 2) (by omega) (j + 1 + 1) m (by omega)
        omega
    · rw [nafFrom_even h0 h2]
      have hn : 1 ≤ n := by
        by_contra hn
        interval_cases n; simp at hk; omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ] at hk
      have := ih (k / 2) (by omega) (j + 1) m (by omega)
      omega

theorem length_naf_le {N n : ℕ} (hN : N ≤ 2 ^ n) : (naf N).length ≤ n / 2 + 1 :=
  length_nafFrom_le N 0 n hN

/-! ## Signed U4 at (e) -/

theorem filter_sign_le (l : List (ℕ × ℤ)) (P : ℕ × ℤ → Bool) :
    (l.filter fun x => P x && decide (0 < x.2)).length +
      (l.filter fun x => P x && decide (x.2 < 0)).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons]
    by_cases h1 : 0 < x.2 <;> by_cases h2 : x.2 < 0 <;> cases P x <;>
      simp [h1, h2] <;> omega

theorem qPlus_add_qMinus_le (N m g : ℕ) : qPlus N m g + qMinus N m g ≤ (naf N).length :=
  filter_sign_le _ _

/-- **The signed-U4 margin at (e)** (`ε = 2^{−21}`, `g ≥ 14`), for every modulus `N ≤ 2^2048`. -/
theorem u4_margin_e {N : ℕ} (hN : N ≤ 2 ^ 2048) (m : ℕ) {g : ℕ} (hg : 14 ≤ g) :
    (1 / 2 ^ 21 : ℚ) + ((qPlus N m g : ℚ) + qMinus N m g) / 2 ^ g < 1 := by
  have hc : ((qPlus N m g : ℚ) + qMinus N m g) ≤ 1025 := by
    have := le_trans (qPlus_add_qMinus_le N m g) (length_naf_le hN)
    clear hN
    exact_mod_cast (by omega : qPlus N m g + qMinus N m g ≤ 1025)
  clear hN
  have hg' : (2 : ℚ) ^ 14 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hg
  have h0 : (0 : ℚ) ≤ (qPlus N m g : ℚ) + qMinus N m g := by positivity
  have : ((qPlus N m g : ℚ) + qMinus N m g) / 2 ^ g ≤ 1025 / 2 ^ 14 := by
    calc ((qPlus N m g : ℚ) + qMinus N m g) / 2 ^ g ≤ ((qPlus N m g : ℚ) + qMinus N m g) / 2 ^ 14 :=
          div_le_div_of_nonneg_left h0 (by positivity) hg'
      _ ≤ 1025 / 2 ^ 14 := div_le_div_of_nonneg_right hc (by positivity)
  have : (1 / 2 ^ 21 : ℚ) + 1025 / 2 ^ 14 < 1 := by norm_num
  linarith

/-- **The comparator is the overflow flag at (e)**, given VE-P7's `U4Correct`: on a label within `2^{−21}`. -/
theorem u4_correct_e (hU : U4Correct) {N : ℕ} (hN : N ≤ 2 ^ 2048) (m : ℕ) {g : ℕ} (hg : 14 ≤ g)
    {x β t : ℕ} (hx1 : 1 ≤ x) (hx : x < N) (hβ : β < N)
    (hgood : |(N : ℚ) * t / 2 ^ m - β| ≤ 1 / 2 ^ 21) :
    u4Pred N m g ((x + β) % N) t = decide (N ≤ x + β) :=
  hU N m g x β t _ hx1 hx hβ (by positivity) hgood (u4_margin_e hN m hg)

/-! ## Eom: the readout omission -/

/-- IF's `readout_omission(L, c)` without the factor `2π`: `Σ_{k=c+1}^{L} (L − k + 1) 2^{−k}`. -/
def eomSum (L c : ℕ) : ℚ := ∑ k ∈ Finset.Icc (c + 1) L, ((L + 1 - k : ℕ) : ℚ) / 2 ^ k

theorem sum_Icc_inv_pow {c L : ℕ} (h : c ≤ L) :
    ∑ k ∈ Finset.Icc (c + 1) L, (1 : ℚ) / 2 ^ k = 1 / 2 ^ c - 1 / 2 ^ L := by
  induction L, h using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by omega)]; simp
  | succ L hL ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
    field_simp
    ring

theorem eomSum_le (L c : ℕ) : eomSum L c ≤ ((L - c : ℕ) : ℚ) / 2 ^ c := by
  by_cases h : c ≤ L
  · unfold eomSum
    calc ∑ k ∈ Finset.Icc (c + 1) L, ((L + 1 - k : ℕ) : ℚ) / 2 ^ k
        ≤ ∑ k ∈ Finset.Icc (c + 1) L, ((L - c : ℕ) : ℚ) * (1 / 2 ^ k) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Icc] at hk
          rw [mul_one_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast (by omega : L + 1 - k ≤ L - c)
      _ = ((L - c : ℕ) : ℚ) * (1 / 2 ^ c - 1 / 2 ^ L) := by rw [← Finset.mul_sum, sum_Icc_inv_pow h]
      _ ≤ ((L - c : ℕ) : ℚ) / 2 ^ c := by
          rw [mul_sub, mul_one_div]
          have : (0 : ℚ) ≤ ((L - c : ℕ) : ℚ) * (1 / 2 ^ L) := by positivity
          linarith
  · unfold eomSum
    rw [Finset.Icc_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    positivity

theorem eomSum_nonneg (L c : ℕ) : 0 ≤ eomSum L c := by
  unfold eomSum
  exact Finset.sum_nonneg fun k _ => by positivity

/-- **Eom at (e)** (`2n = 4096`, cutoff 26): at most IF's admitted `3.81121e-4`. -/
theorem eom_e : 2 * Real.pi * (eomSum 4096 26 : ℝ) ≤ 3.81121e-4 := by
  have h1 : eomSum 4096 26 ≤ 4070 / 2 ^ 26 := by
    have := eomSum_le 4096 26
    norm_num at this ⊢
    exact this
  have hR : (eomSum 4096 26 : ℝ) ≤ 4070 / 2 ^ 26 := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this
    exact this
  have h0 : (0 : ℝ) ≤ (eomSum 4096 26 : ℝ) := by exact_mod_cast eomSum_nonneg 4096 26
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  calc 2 * Real.pi * (eomSum 4096 26 : ℝ) ≤ 2 * 3.1416 * (4070 / 2 ^ 26) := by
        have := mul_le_mul hpi.le hR h0 (by norm_num)
        linarith
    _ ≤ 3.81121e-4 := by norm_num

/-! ## Eqft: the pinned parity-gradient QFT census -/

/-- One layer of IF's census: full precision `f`, kept precision `min(f, p)`; charge `2^{−p} − 2^{−f}` if `f > p`. -/
def qftTerm (p f : ℕ) : ℚ := if p < f then 1 / 2 ^ p - 1 / 2 ^ f else 0

/-- IF's `qft_error(w, p)` without `π`: two layers at `f = w + 1`, then `f = w − i + 1` for `i < w − 1`. -/
def qftCensus (w p : ℕ) : ℚ := 2 * qftTerm p (w + 1) + ∑ i ∈ Finset.range (w - 1), qftTerm p (w - i + 1)

theorem qftTerm_nonneg (p f : ℕ) : 0 ≤ qftTerm p f := by
  unfold qftTerm
  split_ifs with h
  · rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h.le)
  · exact le_rfl

theorem qftCensus_nonneg (w p : ℕ) : 0 ≤ qftCensus w p := by
  unfold qftCensus
  exact add_nonneg (mul_nonneg (by norm_num) (qftTerm_nonneg _ _))
    (Finset.sum_nonneg fun _ _ => qftTerm_nonneg _ _)

theorem qftLayers_eq {p w : ℕ} (hp : 3 ≤ p) (hw : p - 1 ≤ w) :
    ∑ i ∈ Finset.range (w - 1), qftTerm p (w - i + 1) =
      ((w : ℚ) + 1 - p) / 2 ^ p + 1 / 2 ^ (w + 1) - 1 / 2 ^ p := by
  induction w, hw using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero (fun i _ => by unfold qftTerm; exact ite_eq_right (by omega))]
    rw [show p - 1 + 1 = p by omega, Nat.cast_sub (by omega)]
    push_cast
    ring
  | succ w hw ih =>
    rw [show w + 1 - 1 = (w - 1) + 1 by omega, Finset.sum_range_succ']
    have e : ∀ i, w + 1 - (i + 1) + 1 = w - i + 1 := fun i => by omega
    simp only [e]
    rw [ih, show w + 1 - 0 + 1 = w + 2 by omega]
    unfold qftTerm
    rw [ite_eq_left (by omega)]
    push_cast
    rw [show w + 1 + 1 = w + 2 by omega, pow_succ 2 (w + 1)]
    field_simp
    ring

/-- **Exact closed form of the census.** -/
theorem qftCensus_eq {p w : ℕ} (hp : 3 ≤ p) (hw : p ≤ w + 1) :
    qftCensus w p = ((w : ℚ) + 2 - p) / 2 ^ p - 1 / 2 ^ (w + 1) := by
  unfold qftCensus
  rw [qftLayers_eq hp (by omega)]
  unfold qftTerm
  split_ifs with h
  · ring
  · obtain rfl : p = w + 1 := by omega
    push_cast
    ring

theorem qftCensus_le {p w : ℕ} (hp : 3 ≤ p) (hw : p ≤ w + 1) :
    qftCensus w p ≤ ((w : ℚ) + 2 - p) / 2 ^ p := by
  rw [qftCensus_eq hp hw]
  have : (0 : ℚ) < 1 / 2 ^ (w + 1) := by positivity
  linarith

/-- **Eqft at (e)** (W = 157 windows, `m = 2106`, `n + 1 = 2049`, `p = 31`): at most IF's admitted `1.88274e-3`. -/
theorem eqft_e : 2 * 157 * Real.pi * ((qftCensus 2106 31 + qftCensus 2049 31 : ℚ) : ℝ) ≤ 1.88274e-3 := by
  have h1 : qftCensus 2106 31 + qftCensus 2049 31 ≤ 4097 / 2 ^ 31 := by
    have a := qftCensus_le (p := 31) (w := 2106) (by norm_num) (by norm_num)
    have b := qftCensus_le (p := 31) (w := 2049) (by norm_num) (by norm_num)
    norm_num at a b ⊢
    linarith
  have hR : ((qftCensus 2106 31 + qftCensus 2049 31 : ℚ) : ℝ) ≤ 4097 / 2 ^ 31 := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this ⊢
    exact this
  have h0 : (0 : ℝ) ≤ ((qftCensus 2106 31 + qftCensus 2049 31 : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ qftCensus 2106 31 + qftCensus 2049 31 :=
      add_nonneg (qftCensus_nonneg _ _) (qftCensus_nonneg _ _)
    exact_mod_cast this
  have hpi := Real.pi_lt_d4
  calc 2 * 157 * Real.pi * ((qftCensus 2106 31 + qftCensus 2049 31 : ℚ) : ℝ)
      ≤ 2 * 157 * 3.1416 * (4097 / 2 ^ 31) := by
        have := mul_le_mul hpi.le hR h0 (by norm_num)
        nlinarith
    _ ≤ 1.88274e-3 := by norm_num

end Shor.VE2.Budget
