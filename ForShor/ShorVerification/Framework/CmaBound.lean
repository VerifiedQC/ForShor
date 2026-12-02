import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
import ForShor.ShorVerification.Submission.Audit

/-! # Rounding bound of a constant-multiply-accumulate phase leaf

A leaf has computed an `n`-bit two's-complement product `p` and owes the phase `exp(2πi·τ·p)`.
It realises that phase by adding shifted copies of `p` into a `W`-qubit phase-gradient register:

* `K = ⌊frac(τ)·2^(W+G) + 1/2⌋ mod 2^(W+G)` (`cmaConstant`), with non-adjacent form
  `K = Σ d_j 2^j` (`naf`);
* one row per nonzero digit with `j − G < W` (`rowsOf`), adding `d·(p shifted by j − G)` with
  an arithmetic floor when the shift is negative; the register holds the sum mod `2^W`
  (`realised`).

`cma_error_le` bounds the error, in units of `2^-W` turn and up to whole turns, by
`2^(n−2−G) + ν_lo`, where `ν_lo` (`nuLo`) counts the rows with `j < G`.
-/

namespace Shor.Cma

/-- The non-adjacent form of `k`, digits from position `j` upwards, as `(position, digit)` with
digit `±1`, positions ascending. -/
def nafFrom (j k : ℕ) : List (ℕ × ℤ) :=
  if k = 0 then []
  else if k % 2 = 1 then
    if k % 4 = 1 then (j, 1) :: nafFrom (j + 1) (k / 2)
    else (j, -1) :: nafFrom (j + 1) ((k + 1) / 2)
  else nafFrom (j + 1) (k / 2)
termination_by k
decreasing_by all_goals omega

/-- The non-adjacent form of `k`: `k = Σ d · 2^j` over the returned `(j, d)`. -/
def naf (k : ℕ) : List (ℕ × ℤ) := nafFrom 0 k

/-- `K = ⌊frac(τ)·2^(W+G) + 1/2⌋ mod 2^(W+G)`. -/
def cmaConstant (τ : ℚ) (W G : ℕ) : ℕ :=
  (⌊Int.fract τ * 2 ^ (W + G) + 1 / 2⌋ % 2 ^ (W + G)).toNat

/-- The digits that become rows: those with `j − G < W`. -/
def rowsOf (digits : List (ℕ × ℤ)) (W G : ℕ) : List (ℕ × ℤ) :=
  digits.filter fun r => (r.1 : ℤ) - G < W

/-- `p` shifted by `s`: `p·2^s` for `s ≥ 0`, `⌊p / 2^(-s)⌋` otherwise. -/
def shift (p s : ℤ) : ℤ :=
  if 0 ≤ s then p * 2 ^ s.toNat else p / 2 ^ (-s).toNat

/-- The sum the rows add, before reduction mod `2^W`. -/
def rowSum (rows : List (ℕ × ℤ)) (p : ℤ) (G : ℕ) : ℤ :=
  (rows.map fun r => r.2 * shift p ((r.1 : ℤ) - G)).sum

/-- The rows of the leaf with turn `τ`. -/
def leafRows (τ : ℚ) (W G : ℕ) : List (ℕ × ℤ) :=
  rowsOf (naf (cmaConstant τ W G)) W G

/-- The value the rows add into the register for the product `p`, mod `2^W`. -/
def realised (τ : ℚ) (W G : ℕ) (p : ℤ) : ℤ :=
  rowSum (leafRows τ W G) p G % 2 ^ W

/-- `ν_lo`: the rows with `j < G`, each one floored shift. -/
def nuLo (τ : ℚ) (W G : ℕ) : ℕ :=
  ((leafRows τ W G).filter fun r => (r.1 : ℤ) - G < 0).length

/-- AND count of the rows: `Σ max(L − 2, 0)`, `L = W − max(j − G, 0)`. -/
def ands (τ : ℚ) (W G : ℕ) : ℕ :=
  ((leafRows τ W G).map fun r => ((W : ℤ) - max ((r.1 : ℤ) - G) 0 - 2).toNat).sum

/-- Error units of the leaf, in `2^-W` turn: `2^(n−2−G) + ν_lo`. -/
def units (τ : ℚ) (n W G : ℕ) : ℚ :=
  2 ^ ((n : ℤ) - 2 - G) + nuLo τ W G

/-! Golden vectors: `(τ, n, W, G) ↦ (K, rows, ands, ν_lo, units)`. -/

#guard cmaConstant (1/3) 6 2 = 85 ∧ leafRows (1/3) 6 2 = [(0, 1), (2, 1), (4, 1), (6, 1)] ∧
  ands (1/3) 6 2 = 10 ∧ nuLo (1/3) 6 2 = 1 ∧ units (1/3) 4 6 2 = 2
#guard cmaConstant (5/7) 5 1 = 46 ∧ leafRows (5/7) 5 1 = [(1, -1), (4, -1)] ∧
  ands (5/7) 5 1 = 3 ∧ nuLo (5/7) 5 1 = 0 ∧ units (5/7) 3 5 1 = 1
#guard cmaConstant (1/2) 4 0 = 8 ∧ leafRows (1/2) 4 0 = [(3, 1)] ∧
  ands (1/2) 4 0 = 0 ∧ nuLo (1/2) 4 0 = 0 ∧ units (1/2) 2 4 0 = 1
#guard cmaConstant 0 6 2 = 0 ∧ leafRows 0 6 2 = [] ∧
  ands 0 6 2 = 0 ∧ nuLo 0 6 2 = 0 ∧ units 0 4 6 2 = 1
#guard cmaConstant (3/8) 5 3 = 96 ∧ leafRows (3/8) 5 3 = [(5, -1), (7, 1)] ∧
  ands (3/8) 5 3 = 1 ∧ nuLo (3/8) 5 3 = 0 ∧ units (3/8) 4 5 3 = 1/2
#guard cmaConstant (11/13) 8 4 = 3466 ∧
  leafRows (11/13) 8 4 = [(1, 1), (3, 1), (7, -1), (9, -1)] ∧
  ands (11/13) 8 4 = 16 ∧ nuLo (11/13) 8 4 = 2 ∧ units (11/13) 6 8 4 = 3
#guard cmaConstant (-1/9) 7 2 = 455 ∧ leafRows (-1/9) 7 2 = [(0, -1), (3, 1), (6, -1)] ∧
  ands (-1/9) 7 2 = 10 ∧ nuLo (-1/9) 7 2 = 1 ∧ units (-1/9) 5 7 2 = 3
#guard cmaConstant (1099511627775/1099511627776) 10 6 = 0 ∧
  leafRows (1099511627775/1099511627776) 10 6 = [] ∧
  ands (1099511627775/1099511627776) 10 6 = 0 ∧ nuLo (1099511627775/1099511627776) 10 6 = 0 ∧
  units (1099511627775/1099511627776) 8 10 6 = 1

/-! ## Non-adjacent form -/

theorem digit_of_mem_nafFrom {j k : ℕ} {x : ℕ × ℤ} (hx : x ∈ nafFrom j k) :
    x.2 = 1 ∨ x.2 = -1 := by
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    rw [nafFrom] at hx
    split_ifs at hx with h0 h2 h4
    · simp at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · left; rfl
      · exact ih _ (by omega) hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · right; rfl
      · exact ih _ (by omega) hx
    · exact ih _ (by omega) hx

theorem digit_of_mem_naf {k : ℕ} {x : ℕ × ℤ} (hx : x ∈ naf k) : x.2 = 1 ∨ x.2 = -1 :=
  digit_of_mem_nafFrom hx

/-- The digits from position `j` reconstruct `k · 2^j`, at any common scale `2^-c`. -/
theorem sum_nafFrom (j k : ℕ) (c : ℤ) :
    ((nafFrom j k).map fun x => (x.2 : ℚ) * 2 ^ ((x.1 : ℤ) - c)).sum =
      k * 2 ^ ((j : ℤ) - c) := by
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    have hstep : (2 : ℚ) ^ (((j + 1 : ℕ) : ℤ) - c) = 2 ^ ((j : ℤ) - c) * 2 := by
      rw [show ((j + 1 : ℕ) : ℤ) - c = ((j : ℤ) - c) + 1 by push_cast; ring,
        zpow_add_one₀ two_ne_zero]
    rw [nafFrom]
    split_ifs with h0 h2 h4
    · simp [h0]
    · have hk : (k : ℚ) = 2 * ((k / 2 : ℕ) : ℚ) + 1 := by
        exact_mod_cast (by omega : k = 2 * (k / 2) + 1)
      rw [List.map_cons, List.sum_cons, ih _ (by omega), hstep, hk]
      push_cast
      ring
    · have hk : (k : ℚ) = 2 * (((k + 1) / 2 : ℕ) : ℚ) - 1 := by
        have : k + 1 = 2 * ((k + 1) / 2) := by omega
        have : ((k + 1 : ℕ) : ℚ) = 2 * (((k + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast this
        push_cast at this
        linarith
      rw [List.map_cons, List.sum_cons, ih _ (by omega), hstep, hk]
      push_cast
      ring
    · have hk : (k : ℚ) = 2 * ((k / 2 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : k = 2 * (k / 2))
      rw [ih _ (by omega), hstep, hk]
      ring

theorem sum_naf (k G : ℕ) :
    ((naf k).map fun x => (x.2 : ℚ) * 2 ^ ((x.1 : ℤ) - G)).sum = k * 2 ^ (-(G : ℤ)) := by
  rw [naf, sum_nafFrom]
  simp

/-! ## The rounded constant -/

theorem abs_floor_add_half_sub_le (x : ℚ) : |(⌊x + 1 / 2⌋ : ℚ) - x| ≤ 1 / 2 := by
  have h1 := Int.floor_le (x + 1 / 2)
  have h2 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

/-- `K` is `frac(τ)·2^(W+G)` up to a rounding error `r` and a whole multiple of `2^(W+G)`. -/
theorem exists_cmaConstant_eq (τ : ℚ) (W G : ℕ) :
    ∃ c : ℤ, ∃ r : ℚ, |r| ≤ 1 / 2 ∧
      (cmaConstant τ W G : ℚ) = Int.fract τ * 2 ^ (W + G) + r - c * 2 ^ (W + G) := by
  set x : ℚ := Int.fract τ * 2 ^ (W + G)
  set K₀ : ℤ := ⌊x + 1 / 2⌋
  have hpos : (2 : ℤ) ^ (W + G) ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨K₀ / 2 ^ (W + G), K₀ - x, abs_floor_add_half_sub_le x, ?_⟩
  have hK : (cmaConstant τ W G : ℤ) = K₀ % 2 ^ (W + G) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos)
  have hK' : (cmaConstant τ W G : ℚ) = ((K₀ % 2 ^ (W + G) : ℤ) : ℚ) := by
    rw [← hK, Int.cast_natCast]
  rw [hK', Int.emod_def]
  push_cast
  ring

/-! ## Shifts and rows -/

theorem shift_of_nonneg (p : ℤ) {s : ℤ} (hs : 0 ≤ s) : (shift p s : ℚ) = p * 2 ^ s := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hs
  simp [shift]

theorem abs_shift_sub_lt (p : ℤ) {s : ℤ} (hs : s < 0) :
    |(shift p s : ℚ) - p * 2 ^ s| < 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = -k := ⟨(-s).toNat, by omega⟩
  have hk : ¬ (0 ≤ -(k : ℤ)) := by omega
  have hfl : (shift p (-k) : ℚ) = ⌊(p : ℚ) / ((2 ^ k : ℕ) : ℚ)⌋ := by
    rw [Rat.floor_intCast_div_natCast]
    simp only [shift, hk, ↓reduceIte]
    simp
  have hpow : (p : ℚ) * 2 ^ (-(k : ℤ)) = (p : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
    rw [zpow_neg, zpow_natCast]
    push_cast
    ring
  rw [hfl, hpow, abs_sub_lt_iff]
  constructor
  · linarith [Int.floor_le ((p : ℚ) / ((2 ^ k : ℕ) : ℚ))]
  · linarith [Int.lt_floor_add_one ((p : ℚ) / ((2 ^ k : ℕ) : ℚ))]

/-- Up to multiples of `2^W`, the rows of digits `L` add `p · Σ d · 2^(j−G)`, within one unit
per row with `j < G`. -/
theorem exists_rowSum_sub_le (p : ℤ) (W G : ℕ) (L : List (ℕ × ℤ))
    (hL : ∀ x ∈ L, x.2 = 1 ∨ x.2 = -1) :
    ∃ m : ℤ, |(rowSum (rowsOf L W G) p G : ℚ) -
        p * (L.map fun x => (x.2 : ℚ) * 2 ^ ((x.1 : ℤ) - G)).sum - m * 2 ^ W| ≤
      ((rowsOf L W G).filter fun r => (r.1 : ℤ) - G < 0).length := by
  induction L with
  | nil => exact ⟨0, by simp [rowsOf, rowSum]⟩
  | cons x L ih =>
    obtain ⟨m, hm⟩ := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
    have hx := hL x List.mem_cons_self
    set s : ℤ := (x.1 : ℤ) - G
    by_cases hW : s < W
    · have hrows : rowsOf (x :: L) W G = x :: rowsOf L W G :=
        List.filter_cons_of_pos (decide_eq_true hW)
      have hsum : (rowSum (x :: rowsOf L W G) p G : ℚ) =
          x.2 * shift p s + rowSum (rowsOf L W G) p G := by
        simp [rowSum, s]
      rw [hrows, hsum, List.map_cons, List.sum_cons]
      by_cases h0 : s < 0
      · refine ⟨m, ?_⟩
        rw [List.filter_cons_of_pos (p := fun r : ℕ × ℤ => decide ((r.1 : ℤ) - G < 0))
          (decide_eq_true h0), List.length_cons]
        have hd : |(x.2 : ℚ)| = 1 := by
          rcases hx with h | h <;> simp [h]
        have hrow : |(x.2 : ℚ) * shift p s - p * (x.2 * 2 ^ s)| < 1 := by
          rw [show (x.2 : ℚ) * shift p s - p * (x.2 * 2 ^ s) = x.2 * (shift p s - p * 2 ^ s) by
            ring, abs_mul, hd, one_mul]
          exact abs_shift_sub_lt p h0
        calc |(x.2 : ℚ) * shift p s + rowSum (rowsOf L W G) p G -
                p * (x.2 * 2 ^ s + (L.map fun x => (x.2 : ℚ) * 2 ^ ((x.1 : ℤ) - G)).sum) -
                m * 2 ^ W|
            = |((x.2 : ℚ) * shift p s - p * (x.2 * 2 ^ s)) +
                ((rowSum (rowsOf L W G) p G : ℚ) -
                p * (L.map fun x => (x.2 : ℚ) * 2 ^ ((x.1 : ℤ) - G)).sum - m * 2 ^ W)| := by
              congr 1
              ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by
              push_cast
              linarith
      · refine ⟨m, ?_⟩
        rw [List.filter_cons_of_neg (p := fun r : ℕ × ℤ => decide ((r.1 : ℤ) - G < 0))
          fun h => h0 (of_decide_eq_true h), shift_of_nonneg p (not_lt.mp h0)]
        convert hm using 2
        ring
    · have hrows : rowsOf (x :: L) W G = rowsOf L W G := List.filter_cons_of_neg
        fun h => hW (of_decide_eq_true h)
      rw [hrows, List.map_cons, List.sum_cons]
      obtain ⟨t, ht⟩ : ∃ t : ℕ, s = t + W := ⟨(s - W).toNat, by omega⟩
      refine ⟨m - p * x.2 * 2 ^ t, ?_⟩
      have he : (2 : ℚ) ^ s = 2 ^ t * 2 ^ W := by
        rw [ht, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast]
      rw [he]
      convert hm using 2
      push_cast
      ring

end Shor.Cma

namespace Shor

open Cma in
/-- Up to whole turns, the rows realise `τ·p·2^W` within `2^(n−2−G) + ν_lo`. -/
theorem cma_error_le (τ : ℚ) (n W G : ℕ) (p : ℤ) (hn : 1 ≤ n)
    (hp : -(2 : ℤ) ^ (n - 1) ≤ p ∧ p < 2 ^ (n - 1)) :
    ∃ m : ℤ, |(realised τ W G p : ℚ) - τ * p * 2 ^ W - m * 2 ^ W| ≤
      (2 : ℚ) ^ ((n : ℤ) - 2 - G) + nuLo τ W G := by
  set K := cmaConstant τ W G
  set S : ℤ := rowSum (leafRows τ W G) p G
  set z : ℚ := (2 : ℚ) ^ (-(G : ℤ))
  obtain ⟨m, hm⟩ := exists_rowSum_sub_le p W G (naf K) fun x hx => digit_of_mem_naf hx
  rw [sum_naf] at hm
  obtain ⟨c, r, hr, hK⟩ := exists_cmaConstant_eq τ W G
  have hz : 0 < z := zpow_pos two_pos _
  have hpow : (2 : ℚ) ^ (W + G) * z = 2 ^ W := by
    rw [pow_add, mul_assoc, ← zpow_natCast (2 : ℚ) G, ← zpow_add₀ two_ne_zero]
    simp
  have hreal : (realised τ W G p : ℚ) = S - 2 ^ W * (S / 2 ^ W : ℤ) := by
    rw [realised, Int.emod_def]
    push_cast
    ring
  have hfr : Int.fract τ = τ - ⌊τ⌋ := rfl
  refine ⟨m - p * ⌊τ⌋ - p * c - S / 2 ^ W, ?_⟩
  have hsplit : (realised τ W G p : ℚ) - τ * p * 2 ^ W -
      ((m - p * ⌊τ⌋ - p * c - S / 2 ^ W : ℤ) : ℚ) * 2 ^ W =
      ((S : ℚ) - p * (K * z) - m * 2 ^ W) + p * r * z := by
    rw [hreal, hK, hfr]
    push_cast
    linear_combination (p * (τ - ⌊τ⌋) - p * c) * hpow
  have hp' : |(p : ℚ)| ≤ 2 ^ (n - 1) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2.le⟩
  have hround : |(p : ℚ) * r * z| ≤ 2 ^ ((n : ℤ) - 2 - G) := by
    have he : (2 : ℚ) ^ ((n : ℤ) - 2 - G) = 2 ^ (n - 1) * (1 / 2) * z := by
      rw [show (n : ℤ) - 2 - G = ((n - 1 : ℕ) : ℤ) + (-1) + (-(G : ℤ)) by omega,
        zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast, zpow_neg_one, one_div]
    rw [he, abs_mul, abs_mul, abs_of_pos hz]
    gcongr
  rw [hsplit]
  calc _ ≤ |(S : ℚ) - p * (K * z) - m * 2 ^ W| + |(p : ℚ) * r * z| := abs_add_le _ _
    _ ≤ _ := by
      rw [add_comm (2 ^ _ : ℚ)]
      exact add_le_add hm hround

end Shor

#assert_axioms Shor.cma_error_le
