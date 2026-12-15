/-
Provenance (VE-P9 promotion). `sf_runs/VE-P9/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-VE2b`
at 0bd8c06ab, $3.81; check-final PASS 8/8, every target kernel-checked, axioms [propext, Classical.choice,
Quot.sound]; sf-judge and both reference judges faithful; transcript clean). Claims C1–C8: leaf allowance, phase
distance, site from leaves, diagonal norm, PTP spec, Ephase table / bound / real. Verbatim except: reference-name
aliases in `Shor.VE2.Reference` (`packages/VE-P9/_judge/Reference.lean`) and pinned `#guard_msgs` axiom checks
appended. Reported options: C6 evaluates the 155-record table in 16 chunks of `decide +kernel` (ForShor
precedent; no `native_decide`) under a section-scoped `set_option maxRecDepth 1000000`.
-/
import ForShor.Extensions.VE2.LeafRecords
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Rat.Floor
namespace Shor.VE2.Leaf
open Shor
section

/-!
# VE-P9 sketch skeleton: C1 (`LeafAllowanceClaim`), nodes N0..N12.

Notation in comments: X = sval wx x, Z = sval wz z, Y = encY τ wz A z, f_i = fpart A Y i.
`L0` (the leaf turn with rows unrounded) is `leafTurn τ wx wz A A x z`, since
`rowRound A A i f = f` (`A < A - i` is false).
-/


open scoped BigOperators

/-! ## N0 toolkit -/

theorem sf_N0a (q η : ℚ) (k : ℤ) (h : |q - (k : ℚ)| ≤ η) : distZ q ≤ η := by
  unfold distZ; exact (round_le q k).trans h

theorem sf_N0b (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sf_fpart_nonneg (A Y i : ℕ) : 0 ≤ fpart A Y i := by
  unfold fpart; split_ifs
  · exact Int.fract_nonneg _
  · exact le_refl _

theorem sf_N0c_qbit (A Y i : ℕ) : (qbit A Y i : ℚ) = ((⌊2 * fpart A Y i⌋ : ℤ) : ℚ) := by
  unfold qbit
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith [sf_fpart_nonneg A Y i]))]

theorem sf_N0c_encC (τ : ℚ) (wz A j : ℕ) :
    (encC τ wz A j : ℚ) = ((⌊Int.fract (τ * (sw wz j : ℚ)) * 2 ^ A⌋ : ℤ) : ℚ) := by
  unfold encC
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr
    (mul_nonneg (Int.fract_nonneg _) (by positivity)))]

/-! ## N1 encoder residual -/

theorem sf_N1 (τ : ℚ) (wz A j : ℕ) :
    0 ≤ encDelta τ wz A j ∧
      (encC τ wz A j : ℚ) / 2 ^ A = Int.fract (τ * (sw wz j : ℚ)) - encDelta τ wz A j := by
  constructor
  · unfold encDelta
    rw [sf_N0c_encC, sub_nonneg, div_le_iff₀ (by positivity)]
    exact Int.floor_le _
  · unfold encDelta; ring

/-! ## N2 weight range -/

theorem sf_sval_succ (n : ℕ) (x : ℕ → Bool) :
    sval (n+1) x = ∑ j ∈ Finset.range n, (if x j then (2:ℤ)^j else 0)
      + (if x n then -(2:ℤ)^n else 0) := by
  unfold sval
  rw [List.range_succ, List.map_append, List.sum_append]
  have h : ∀ f : ℕ → ℤ, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [h]
  congr 1
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have : j ≠ n := by have := Finset.mem_range.mp hj; omega
    simp [sw, this]
  · simp [sw]

theorem sf_low_bounds (n : ℕ) (x : ℕ → Bool) :
    0 ≤ ∑ j ∈ Finset.range n, (if x j then (2:ℤ)^j else 0) ∧
      ∑ j ∈ Finset.range n, (if x j then (2:ℤ)^j else 0) ≤ 2^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_range_succ, pow_succ]
    have : (0:ℤ) < 2^n := by positivity
    split_ifs <;> constructor <;> linarith

theorem sf_sval_bounds (w : ℕ) (x : ℕ → Bool) :
    -(2:ℤ)^(w-1) ≤ sval w x ∧ sval w x ≤ 2^(w-1) - 1 := by
  cases w with
  | zero => simp [sval]
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [sf_sval_succ]
    obtain ⟨h1, h2⟩ := sf_low_bounds n x
    have : (0:ℤ) < 2^n := by positivity
    split_ifs <;> constructor <;> linarith

theorem sf_N2 (wx : ℕ) (x : ℕ → Bool) :
    -(2 : ℚ) ^ (wx - 1) ≤ (sval wx x : ℚ) ∧ (sval wx x : ℚ) ≤ (2 : ℚ) ^ (wx - 1) - 1 := by
  obtain ⟨h1, h2⟩ := sf_sval_bounds wx x
  have a : ((-(2:ℤ)^(wx-1) : ℤ):ℚ) ≤ (sval wx x : ℚ) := by exact_mod_cast h1
  have b : (sval wx x : ℚ) ≤ (((2:ℤ)^(wx-1) - 1 : ℤ) : ℚ) := by exact_mod_cast h2
  push_cast at a b
  exact ⟨a, b⟩

theorem sf_N2b_sw (w j : ℕ) (hj : j < w) : (sw w j : ℚ) = rowSign w j * 2 ^ j := by
  have _ := hj
  unfold sw rowSign; split_ifs <;> push_cast <;> ring

theorem sf_N2b (wx : ℕ) (x : ℕ → Bool) :
    (sval wx x : ℚ) =
      ∑ i ∈ Finset.range wx, rowSign wx i * (if x i then (1 : ℚ) else 0) * 2 ^ i := by
  have h : ∀ (n : ℕ) (f : ℕ → ℤ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  unfold sval
  rw [h, Int.cast_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  split_ifs
  · rw [sf_N2b_sw wx j hj']; ring
  · simp

/-! ## N4 encoder error bound -/

theorem sf_N4 (τ : ℚ) (wx wz A : ℕ) (x z : ℕ → Bool) :
    |(sval wx x : ℚ) *
        ∑ j ∈ Finset.range wz, (if z j then (1 : ℚ) else 0) * encDelta τ wz A j|
      ≤ (2 : ℚ) ^ (wx - 1) * ∑ j ∈ Finset.range wz, encDelta τ wz A j := by
  have hS0 : 0 ≤ ∑ j ∈ Finset.range wz, (if z j then (1 : ℚ) else 0) * encDelta τ wz A j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (by split_ifs <;> norm_num) (sf_N1 τ wz A j).1)
  have hS1 : ∑ j ∈ Finset.range wz, (if z j then (1 : ℚ) else 0) * encDelta τ wz A j
      ≤ ∑ j ∈ Finset.range wz, encDelta τ wz A j := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := (sf_N1 τ wz A j).1
    split_ifs <;> simp [this]
  obtain ⟨a, b⟩ := sf_N2 wx x
  have hX : |(sval wx x : ℚ)| ≤ (2 : ℚ) ^ (wx - 1) := by
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_nonneg hS0]
  exact mul_le_mul hX hS1 hS0 (by positivity)

/-! ## N9 one-row rounding error -/

theorem sf_N9 (A b i : ℕ) (f : ℚ) :
    |rowRound A b i f - f| ≤ (if b < A - i then 1 / (2 : ℚ) ^ (b + 1) else 0) := by
  unfold rowRound
  split_ifs with h
  · have hp : (0:ℚ) < 2 ^ b := by positivity
    have h1 := Int.floor_le (f * 2 ^ b + 1 / 2)
    have h2 := Int.lt_floor_add_one (f * 2 ^ b + 1 / 2)
    have e : (⌊f * 2 ^ b + 1 / 2⌋ : ℚ) / 2 ^ b - f = ((⌊f * 2 ^ b + 1 / 2⌋ : ℚ) - f * 2 ^ b) / 2 ^ b := by
      field_simp
    have key : |(⌊f * 2 ^ b + 1 / 2⌋ : ℚ) - f * 2 ^ b| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    rw [e, abs_div, abs_of_pos hp, pow_succ]
    calc _ ≤ (1 / 2) / (2 : ℚ) ^ b := by gcongr
      _ = _ := by field_simp
  · simp

theorem sf_N9_zero (A b i : ℕ) : rowRound A b i 0 = 0 := by
  unfold rowRound
  split_ifs
  · have : ⌊(0:ℚ) * 2 ^ b + 1 / 2⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [this]; simp
  · rfl

/-! ## N11 encLive case split -/

theorem sf_N11 (τ : ℚ) (wz A : ℕ) :
    encLive τ wz A = false ↔ ∀ j, j < wz → encC τ wz A j = 0 := by
  unfold encLive
  simp [List.any_eq_false]

/-! ## N3 encoder congruence -/

theorem sf_enc_lsr {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sf_enc_sval (w : ℕ) (x : ℕ → Bool) :
    (sval w x : ℚ) = ∑ j ∈ Finset.range w, if x j then (sw w j : ℚ) else 0 := by
  unfold sval
  rw [sf_enc_lsr, Int.cast_sum]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)

theorem sf_N3 (τ : ℚ) (wx wz A : ℕ) (x z : ℕ → Bool) :
    ∃ k : ℤ, (sval wx x : ℚ) * (encY τ wz A z : ℚ) / 2 ^ A =
      τ * (sval wx x : ℚ) * (sval wz z : ℚ)
        - (sval wx x : ℚ) *
            ∑ j ∈ Finset.range wz, (if z j then (1 : ℚ) else 0) * encDelta τ wz A j + k := by
  set S : ℕ := ∑ j ∈ Finset.range wz, if z j then encC τ wz A j else 0 with hSdef
  have hY : encY τ wz A z = S % 2 ^ A := by
    unfold encY; rw [sf_enc_lsr]
  have hYq : (encY τ wz A z : ℚ) = (S : ℚ) - 2 ^ A * ((S / 2 ^ A : ℕ) : ℚ) := by
    have := Nat.mod_add_div S (2 ^ A)
    have h' : ((S % 2 ^ A : ℕ) : ℚ) + 2 ^ A * ((S / 2 ^ A : ℕ) : ℚ) = S := by exact_mod_cast this
    rw [hY]; linarith
  set F : ℤ := ∑ j ∈ Finset.range wz, if z j then ⌊τ * (sw wz j : ℚ)⌋ else 0 with hF
  have hS : (S : ℚ) / 2 ^ A = τ * (sval wz z : ℚ) - (F : ℚ) -
      ∑ j ∈ Finset.range wz, (if z j then (1 : ℚ) else 0) * encDelta τ wz A j := by
    rw [sf_enc_sval, hSdef, Nat.cast_sum, Finset.sum_div, Finset.mul_sum, hF, Int.cast_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    obtain ⟨_, h1⟩ := sf_N1 τ wz A j
    have h2 := Int.self_sub_floor (τ * (sw wz j : ℚ))
    by_cases hz : z j
    · simp only [hz, ite_true, one_mul]
      linarith
    · simp [hz]
  generalize S / 2 ^ A = m at hYq
  refine ⟨-((sval wx x : ℤ) * (F + (m : ℤ))), ?_⟩
  rw [hYq]
  have e : (sval wx x : ℚ) * ((S : ℚ) - 2 ^ A * (m : ℚ)) / 2 ^ A =
      (sval wx x : ℚ) * ((S : ℚ) / 2 ^ A) - (sval wx x : ℚ) * (m : ℚ) := by
    field_simp
  rw [e, hS]
  push_cast
  ring

/-! ## N5 shift recursion -/

theorem sf_rows_list_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sf_rows_fpart_of_le {A Y i : ℕ} (h : A ≤ i) : fpart A Y i = 0 := by
  simp [fpart, Nat.not_lt.2 h]

theorem sf_rows_fpart_nonneg (A Y i : ℕ) : 0 ≤ fpart A Y i := by
  unfold fpart; split_ifs
  · exact Int.fract_nonneg _
  · exact le_refl _

theorem sf_rows_fpart_lt_one (A Y i : ℕ) : fpart A Y i < 1 := by
  unfold fpart; split_ifs
  · exact Int.fract_lt_one _
  · exact zero_lt_one

theorem sf_rows_qbit_cast (A Y i : ℕ) : (qbit A Y i : ℚ) = ((⌊2 * fpart A Y i⌋ : ℤ) : ℚ) := by
  have h0 : 0 ≤ ⌊2 * fpart A Y i⌋ := Int.floor_nonneg.2 (by linarith [sf_rows_fpart_nonneg A Y i])
  unfold qbit
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]

theorem sf_rows_fpart_succ (A Y i : ℕ) :
    fpart A Y (i + 1) = 2 * fpart A Y i - (qbit A Y i : ℚ) := by
  rw [sf_rows_qbit_cast, Int.self_sub_floor]
  by_cases hA : A ≤ i
  · rw [sf_rows_fpart_of_le hA, sf_rows_fpart_of_le (Nat.le_succ_of_le hA)]; simp
  · have hi : i < A := Nat.lt_of_not_le hA
    have e1 : fpart A Y i = Int.fract ((2 ^ i * Y : ℚ) / 2 ^ A) := by simp [fpart, hi]
    have e2 : 2 * Int.fract ((2 ^ i * Y : ℚ) / 2 ^ A) =
        2 * ((2 ^ i * Y : ℚ) / 2 ^ A) + ((-(2 * ⌊(2 ^ i * Y : ℚ) / 2 ^ A⌋) : ℤ) : ℚ) := by
      push_cast; rw [← Int.self_sub_floor]; ring
    have e3 : 2 * ((2 ^ i * Y : ℚ) / 2 ^ A) = (2 ^ (i + 1) * Y : ℚ) / 2 ^ A := by
      rw [pow_succ]; ring
    rw [e1, e2, Int.fract_add_intCast, e3]
    by_cases hB : i + 1 < A
    · simp [fpart, hB]
    · have hAe : A = i + 1 := by omega
      rw [sf_rows_fpart_of_le (by omega : A ≤ i + 1)]
      have : (2 ^ (i + 1) * Y : ℚ) / 2 ^ A = (Y : ℚ) := by
        rw [hAe]; field_simp
      rw [this, Int.fract_natCast]

theorem sf_N5 (A Y i : ℕ) :
    fpart A Y (i + 1) = 2 * fpart A Y i - (qbit A Y i : ℚ) ∧
      0 ≤ fpart A Y i ∧ fpart A Y i < 1 ∧
      (qbit A Y i = 0 ∨ qbit A Y i = 1) ∧
      (A ≤ i → fpart A Y i = 0) := by
  refine ⟨sf_rows_fpart_succ A Y i, sf_rows_fpart_nonneg A Y i, sf_rows_fpart_lt_one A Y i, ?_,
    fun h => sf_rows_fpart_of_le h⟩
  have h1 := sf_rows_fpart_nonneg A Y i
  have h2 := sf_rows_fpart_lt_one A Y i
  have : ⌊2 * fpart A Y i⌋ = 0 ∨ ⌊2 * fpart A Y i⌋ = 1 := by
    have a : 0 ≤ ⌊2 * fpart A Y i⌋ := Int.floor_nonneg.2 (by linarith)
    have b : ⌊2 * fpart A Y i⌋ < 2 := by
      rw [Int.floor_lt]; push_cast; linarith
    omega
  unfold qbit
  omega

/-! ## N6 telescoping -/

theorem sf_rows_telescope (A Y n : ℕ) :
    fpart A Y n = fpart A Y 0 + ∑ i ∈ Finset.range n, fpart A Y i
      - ∑ i ∈ Finset.range n, (qbit A Y i : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, sf_rows_fpart_succ A Y n]
    linarith

theorem sf_rows_rowSign_lt {n i : ℕ} (h : i < n) : rowSign (n + 1) i = 1 := by
  unfold rowSign; rw [ite_eq_right (by omega)]

theorem sf_rows_rowSign_last (n : ℕ) : rowSign (n + 1) n = -1 := by
  unfold rowSign; rw [ite_eq_left rfl]

theorem sf_rows_N6 (A Y n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), rowSign (n + 1) i * fpart A Y i =
      (∑ i ∈ Finset.range n, (qbit A Y i : ℚ)) - fpart A Y 0 := by
  rw [Finset.sum_range_succ, sf_rows_rowSign_last]
  have : ∑ i ∈ Finset.range n, rowSign (n + 1) i * fpart A Y i =
      ∑ i ∈ Finset.range n, fpart A Y i :=
    Finset.sum_congr rfl (fun i hi => by rw [sf_rows_rowSign_lt (Finset.mem_range.1 hi), one_mul])
  rw [this]
  linarith [sf_rows_telescope A Y n]

theorem sf_N6 (A Y wx : ℕ) (hwx : 1 ≤ wx) :
    ∑ i ∈ Finset.range wx, rowSign wx i * fpart A Y i =
      (∑ i ∈ Finset.range (wx - 1), (qbit A Y i : ℚ)) - fpart A Y 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, wx = n + 1 := ⟨wx - 1, by omega⟩
  simpa using sf_rows_N6 A Y n

/-! ## N7 row sum versus `X*Y/2^A` mod 1 -/

theorem sf_rows_shift (A Y i : ℕ) :
    (2 : ℚ) ^ i * Y / 2 ^ A = fpart A Y i +
      ((if i < A then ⌊(2 ^ i * Y : ℚ) / 2 ^ A⌋ else (2 : ℤ) ^ (i - A) * Y : ℤ) : ℚ) := by
  by_cases h : i < A
  · rw [ite_eq_left h]
    have : fpart A Y i = Int.fract ((2 ^ i * Y : ℚ) / 2 ^ A) := by simp [fpart, h]
    rw [this, Int.fract_add_floor]
  · rw [ite_eq_right h, sf_rows_fpart_of_le (Nat.le_of_not_lt h)]
    have h2 : (2 : ℚ) ^ i = 2 ^ (i - A) * 2 ^ A := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_not_lt h)]
    rw [h2]; push_cast; field_simp; ring

theorem sf_N7 (A Y wx : ℕ) (x : ℕ → Bool) :
    ∃ k : ℤ, (sval wx x : ℚ) * (Y : ℚ) / 2 ^ A =
      ∑ i ∈ Finset.range wx, rowSign wx i * (if x i then (1 : ℚ) else 0) * fpart A Y i + k := by
  have hc : ∀ i, ((if x i then (if i + 1 = wx then (-1 : ℤ) else 1) else 0 : ℤ) : ℚ) =
      rowSign wx i * (if x i then (1 : ℚ) else 0) := by
    intro i; unfold rowSign; split_ifs <;> simp
  refine ⟨∑ i ∈ Finset.range wx, (if x i then (if i + 1 = wx then (-1 : ℤ) else 1) else 0) *
      (if i < A then ⌊(2 ^ i * Y : ℚ) / 2 ^ A⌋ else (2 : ℤ) ^ (i - A) * Y : ℤ), ?_⟩
  rw [sf_N2b, Finset.sum_mul, Finset.sum_div, Int.cast_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Int.cast_mul, hc i]
  have := sf_rows_shift A Y i
  linear_combination (rowSign wx i * (if x i then (1 : ℚ) else 0)) * this

theorem sf_N7b (A Y wx : ℕ) (g : ℕ → ℚ) :
    ∑ i ∈ Finset.range (min wx A), g i * fpart A Y i =
      ∑ i ∈ Finset.range wx, g i * fpart A Y i := by
  apply Finset.sum_subset (Finset.range_subset_range.2 (min_le_left wx A))
  intro i hi hni
  simp only [Finset.mem_range, lt_min_iff, not_and] at hi hni
  rw [sf_rows_fpart_of_le (by omega), mul_zero]

/-! ## N8 unrounded leaf turn (`L0 = leafTurn τ wx wz A A x z`) -/

theorem sf_rows_rowRound_self (A i : ℕ) (f : ℚ) : rowRound A A i f = f := by
  unfold rowRound; rw [ite_eq_right (by omega)]

theorem sf_rows_N8core (wx A Y : ℕ) (x : ℕ → Bool) (hwx : 1 ≤ wx) : ∃ k : ℤ,
    ((List.range (min wx A)).map fun i =>
        (1 / 2) * rowSign wx i * (2 * (if x i then 1 else 0) - 1) * fpart A Y i).sum
      - (1 / 2) * fpart A Y 0
      + ((((List.range (wx - 1)).map fun i => qbit A Y i).sum % 2 : ℕ) : ℚ) / 2
    = ((sval wx x : ℤ) : ℚ) * (Y : ℚ) / 2 ^ A + k := by
  obtain ⟨k7, h7⟩ := sf_N7 A Y wx x
  have h6 := sf_N6 A Y wx hwx
  rw [sf_rows_list_sum, sf_rows_list_sum]
  have hm : ∑ i ∈ Finset.range (min wx A),
      (1 / 2 * rowSign wx i * (2 * (if x i then (1 : ℚ) else 0) - 1)) * fpart A Y i =
      ∑ i ∈ Finset.range wx,
      (1 / 2 * rowSign wx i * (2 * (if x i then (1 : ℚ) else 0) - 1)) * fpart A Y i :=
    sf_N7b A Y wx _
  rw [hm]
  have hs : ∑ i ∈ Finset.range wx,
      (1 / 2 * rowSign wx i * (2 * (if x i then (1 : ℚ) else 0) - 1)) * fpart A Y i =
      ∑ i ∈ Finset.range wx, rowSign wx i * (if x i then (1 : ℚ) else 0) * fpart A Y i
        - 1 / 2 * ∑ i ∈ Finset.range wx, rowSign wx i * fpart A Y i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs, h6]
  have hQ : (∑ i ∈ Finset.range (wx - 1), (qbit A Y i : ℚ)) =
      ((∑ i ∈ Finset.range (wx - 1), qbit A Y i : ℕ) : ℚ) := by push_cast; rfl
  rw [hQ]
  set Q : ℕ := ∑ i ∈ Finset.range (wx - 1), qbit A Y i with hQdef
  have hq := Nat.div_add_mod Q 2
  have hq' : (Q : ℚ) = 2 * ((Q / 2 : ℕ) : ℚ) + ((Q % 2 : ℕ) : ℚ) := by exact_mod_cast hq.symm
  refine ⟨-k7 - ((Q / 2 : ℕ) : ℤ), ?_⟩
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast]
  linarith

theorem sf_N8 (τ : ℚ) (wx wz A : ℕ) (x z : ℕ → Bool) (hwx : 1 ≤ wx) :
    ∃ k : ℤ, leafTurn τ wx wz A A x z =
      (sval wx x : ℚ) * (encY τ wz A z : ℚ) / 2 ^ A + k := by
  have := sf_rows_N8core wx A (encY τ wz A z) x hwx
  unfold leafTurn
  simp only [sf_rows_rowRound_self]
  exact this


/-! ## N10 total rounding error -/

theorem sf_enc_rr_self (A i : ℕ) (f : ℚ) : rowRound A A i f = f := by
  unfold rowRound
  rw [ite_eq_right]
  omega

theorem sf_enc_g_abs (wx i : ℕ) (x : ℕ → Bool) :
    |(1 / 2 : ℚ) * rowSign wx i * (2 * (if x i then 1 else 0) - 1)| = 1 / 2 := by
  unfold rowSign
  split_ifs <;> norm_num

theorem sf_enc_count (m A b : ℕ) :
    (((List.range m).filter fun i => b < A - i).length : ℕ) =
      ∑ i ∈ Finset.range m, if b < A - i then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih]
    by_cases h : b < A - m <;> simp [h]

theorem sf_N10_live (τ : ℚ) (wx wz A b : ℕ) (x z : ℕ → Bool) (h : encLive τ wz A = true) :
    |leafTurn τ wx wz A b x z - leafTurn τ wx wz A A x z| ≤
      (roundedRows wx A b : ℚ) / 2 ^ (b + 2) := by
  have _ := h
  set Y := encY τ wz A z with hYdef
  have hrow : ∀ i : ℕ, |(1 / 2 : ℚ) * rowSign wx i * (2 * (if x i then 1 else 0) - 1) *
        (rowRound A b i (fpart A Y i) - fpart A Y i)| ≤
      if b < A - i then 1 / (2 : ℚ) ^ (b + 2) else 0 := by
    intro i
    rw [abs_mul, sf_enc_g_abs]
    have h9 := sf_N9 A b i (fpart A Y i)
    have hb : (1 / 2 : ℚ) * |rowRound A b i (fpart A Y i) - fpart A Y i| ≤
        (1 / 2 : ℚ) * (if b < A - i then 1 / (2 : ℚ) ^ (b + 1) else 0) :=
      mul_le_mul_of_nonneg_left h9 (by norm_num)
    refine hb.trans (le_of_eq ?_)
    split_ifs
    · rw [pow_succ (2 : ℚ) (b + 1)]; field_simp
    · simp
  have hsum : ∑ i ∈ Finset.range (min wx A), |(1 / 2 : ℚ) * rowSign wx i *
        (2 * (if x i then 1 else 0) - 1) * (rowRound A b i (fpart A Y i) - fpart A Y i)| ≤
      (((List.range (min wx A)).filter fun i => b < A - i).length : ℚ) / 2 ^ (b + 2) := by
    calc _ ≤ ∑ i ∈ Finset.range (min wx A), (if b < A - i then 1 / (2 : ℚ) ^ (b + 2) else 0) :=
          Finset.sum_le_sum (fun i _ => hrow i)
      _ = (∑ i ∈ Finset.range (min wx A), (if b < A - i then (1 : ℚ) else 0)) / 2 ^ (b + 2) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp)
      _ = _ := by
          rw [sf_enc_count]
          push_cast
          rfl
  have hcorr : |(1 / 2 : ℚ) * (rowRound A b 0 (fpart A Y 0) - fpart A Y 0)| ≤
      (if b < A then (1 : ℚ) else 0) / 2 ^ (b + 2) := by
    have h9 := sf_N9 A b 0 (fpart A Y 0)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)]
    have hb : (1 / 2 : ℚ) * |rowRound A b 0 (fpart A Y 0) - fpart A Y 0| ≤
        (1 / 2 : ℚ) * (if b < A - 0 then 1 / (2 : ℚ) ^ (b + 1) else 0) :=
      mul_le_mul_of_nonneg_left h9 (by norm_num)
    refine hb.trans (le_of_eq ?_)
    rw [Nat.sub_zero]
    split_ifs
    · rw [pow_succ (2 : ℚ) (b + 1)]; field_simp
    · simp
  have E : leafTurn τ wx wz A b x z - leafTurn τ wx wz A A x z =
      ∑ i ∈ Finset.range (min wx A), (1 / 2 : ℚ) * rowSign wx i *
        (2 * (if x i then 1 else 0) - 1) * (rowRound A b i (fpart A Y i) - fpart A Y i)
      - (1 / 2 : ℚ) * (rowRound A b 0 (fpart A Y 0) - fpart A Y 0) := by
    unfold leafTurn
    simp only [sf_enc_lsr, sf_enc_rr_self, ← hYdef]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [E]
  have hR : (roundedRows wx A b : ℚ) / 2 ^ (b + 2) =
      (((List.range (min wx A)).filter fun i => b < A - i).length : ℚ) / 2 ^ (b + 2) +
        (if b < A then (1 : ℚ) else 0) / 2 ^ (b + 2) := by
    unfold roundedRows
    push_cast
    rw [add_div]
  rw [hR]
  refine (abs_sub _ _).trans ?_
  have := Finset.abs_sum_le_sum_abs
    (fun i => (1 / 2 : ℚ) * rowSign wx i * (2 * (if x i then 1 else 0) - 1) *
      (rowRound A b i (fpart A Y i) - fpart A Y i)) (Finset.range (min wx A))
  linarith

theorem sf_N10_dead (τ : ℚ) (wx wz A b : ℕ) (x z : ℕ → Bool) (h : encLive τ wz A = false) :
    leafTurn τ wx wz A b x z = leafTurn τ wx wz A A x z := by
  have hC : ∀ j, j < wz → encC τ wz A j = 0 := by
    intro j hj
    unfold encLive at h
    rw [List.any_eq_false] at h
    have := h j (List.mem_range.mpr hj)
    simpa using this
  have hY : encY τ wz A z = 0 := by
    unfold encY
    rw [sf_enc_lsr, Finset.sum_eq_zero (fun j hj => by simp [hC j (Finset.mem_range.mp hj)]),
      Nat.zero_mod]
  have hf : ∀ i, fpart A 0 i = 0 := by
    intro i; unfold fpart; split_ifs <;> simp
  have hq : ∀ i, qbit A 0 i = 0 := by
    intro i; simp [qbit, hf]
  unfold leafTurn
  simp only [hY, hf, hq, sf_N9_zero]

/-! ## N12 assembly = C1 -/

theorem sf_C1 : LeafAllowanceClaim := by
  intro τ wx wz A b hwx x z
  obtain ⟨k1, h1⟩ := sf_N8 τ wx wz A x z hwx
  obtain ⟨k2, h2⟩ := sf_N3 τ wx wz A x z
  have h4 := sf_N4 τ wx wz A x z
  have hid : (idealTurn τ wx wz x z) = τ * (sval wx x : ℚ) * (sval wz z : ℚ) := rfl
  have hal : allowance τ wx wz A b =
      (2 : ℚ) ^ (wx - 1) * ∑ j ∈ Finset.range wz, encDelta τ wz A j
        + if encLive τ wz A then (roundedRows wx A b : ℚ) / 2 ^ (b + 2) else 0 := by
    unfold allowance
    rw [sf_N0b]
  rw [hal]
  have hE : |leafTurn τ wx wz A b x z - leafTurn τ wx wz A A x z| ≤
      (if encLive τ wz A then (roundedRows wx A b : ℚ) / 2 ^ (b + 2) else 0) := by
    by_cases hl : encLive τ wz A = true
    · rw [ite_eq_left hl]
      exact sf_N10_live τ wx wz A b x z hl
    · have hf : encLive τ wz A = false := by simpa using hl
      rw [sf_N10_dead τ wx wz A b x z hf, hf]
      simp
  refine sf_N0a _ _ (k1 + k2) ?_
  have hsplit : leafTurn τ wx wz A b x z - idealTurn τ wx wz x z - ((k1 + k2 : ℤ) : ℚ) =
      (leafTurn τ wx wz A b x z - leafTurn τ wx wz A A x z) +
        -((sval wx x : ℚ) *
          ∑ j ∈ Finset.range wz, (if z j then (1 : ℚ) else 0) * encDelta τ wz A j) := by
    rw [hid]; push_cast; linarith
  rw [hsplit]
  calc _ ≤ |leafTurn τ wx wz A b x z - leafTurn τ wx wz A A x z| +
        |-((sval wx x : ℚ) *
          ∑ j ∈ Finset.range wz, (if z j then (1 : ℚ) else 0) * encDelta τ wz A j)| :=
        abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; linarith

end
section



theorem sf_C2 : PhaseDistClaim := by
  intro t s
  set n : ℤ := round (t - s) with hn
  set d : ℝ := (((t - s - n : ℚ)) : ℝ) with hd
  have hdist : ((distZ (t - s) : ℚ) : ℝ) = |d| := by
    simp only [distZ, hd, ← hn]
    push_cast
    rfl
  have hts : (t : ℝ) = s + d + n := by
    simp only [hd]; push_cast; ring
  have key : Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))
      - Complex.exp (2 * Real.pi * Complex.I * ((s : ℝ) : ℂ))
      = Complex.exp (2 * Real.pi * Complex.I * ((s : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((2 * Real.pi * d : ℝ) : ℂ)) - 1) := by
    have h1 : 2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)
        = 2 * Real.pi * Complex.I * ((s : ℝ) : ℂ)
          + Complex.I * ((2 * Real.pi * d : ℝ) : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hts]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    ring
  rw [key, norm_mul, hdist]
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((s : ℝ) : ℂ))‖ = 1 := by
    have : 2 * Real.pi * Complex.I * ((s : ℝ) : ℂ) = Complex.I * ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
    exact Complex.norm_exp_I_mul_ofReal _
  rw [h1, one_mul]
  refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

section Quantum
variable {qs : QSemantics}

theorem sf_diag_op_zero (U : DiagPhase qs) : U.op 0 = 0 := by
  have h := U.op_smul 0 (0 : qs.State)
  simpa using h

theorem sf_diag_op_sum (U : DiagPhase qs) (s : Finset qs.Basis) (a : qs.Basis → ℂ) :
    U.op (∑ b ∈ s, a b • qs.ket b) = ∑ b ∈ s, (a b * Complex.exp (2 * Real.pi * Complex.I * ((U.turn b : ℝ) : ℂ))) • qs.ket b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sf_diag_op_zero U
  | insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc, U.op_add, ih, U.op_smul, U.op_ket, smul_smul]

theorem sf_orth (qs : QSemantics) : Orthonormal ℂ (fun b : qs.Basis => qs.ket b) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j
  · subst h; simpa using qs.ket_inner_eq_of_eq rfl
  · simpa [h] using qs.ket_inner_eq_zero_of_ne h

theorem sf_norm_sq_sum (qs : QSemantics) (s : Finset qs.Basis) (a : qs.Basis → ℂ) :
    ‖∑ b ∈ s, a b • qs.ket b‖ ^ 2 = ∑ b ∈ s, ‖a b‖ ^ 2 := by
  have h := (sf_orth qs).inner_sum a a s
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖∑ b ∈ s, a b • qs.ket b‖ ^ 2 : ℝ) : ℂ) = ((∑ b ∈ s, ‖a b‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine h.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  exact_mod_cast h2

theorem sf_C4 (qs : QSemantics) : DiagNormClaim qs := by
  intro U V η hη ψ
  have hpt : ∀ b, ‖Complex.exp (2 * Real.pi * Complex.I * ((U.turn b : ℝ) : ℂ))
      - Complex.exp (2 * Real.pi * Complex.I * ((V.turn b : ℝ) : ℂ))‖ ≤ 2 * Real.pi * (η : ℝ) := by
    intro b
    refine le_trans (sf_C2 _ _) ?_
    have := hη b
    have h2 : ((distZ (U.turn b - V.turn b) : ℚ) : ℝ) ≤ (η : ℝ) := by exact_mod_cast this
    nlinarith [Real.pi_pos]
  have main : ∀ ψ : qs.State, ∃ (s : Finset qs.Basis) (a : qs.Basis → ℂ), ψ = ∑ b ∈ s, a b • qs.ket b := by
    classical
    refine qs.state_induction _ ⟨∅, fun _ => 0, by simp⟩ ?_ ?_ ?_
    · rintro ψ φ ⟨s, a, rfl⟩ ⟨s', a', rfl⟩
      refine ⟨s ∪ s', fun b => (if b ∈ s then a b else 0) + (if b ∈ s' then a' b else 0), ?_⟩
      simp only [add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left (f := fun b => (if b ∈ s then a b else 0) • qs.ket b)]
        · exact Finset.sum_congr rfl fun b hb => by simp [hb]
        · intro b _ hb; simp [hb]
      · rw [← Finset.sum_subset Finset.subset_union_right (f := fun b => (if b ∈ s' then a' b else 0) • qs.ket b)]
        · exact Finset.sum_congr rfl fun b hb => by simp [hb]
        · intro b _ hb; simp [hb]
    · rintro c ψ ⟨s, a, rfl⟩
      exact ⟨s, fun b => c * a b, by simp [Finset.smul_sum, smul_smul]⟩
    · intro b
      exact ⟨{b}, fun _ => 1, by simp⟩
  obtain ⟨s, a, rfl⟩ := main ψ
  rw [sf_diag_op_sum, sf_diag_op_sum, ← Finset.sum_sub_distrib]
  simp only [← sub_smul, ← mul_sub]
  by_cases hs : s = ∅
  · subst hs; simp
  obtain ⟨b0, hb0⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  have hc : 0 ≤ 2 * Real.pi * (η : ℝ) := le_trans (norm_nonneg _) (hpt b0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sf_norm_sq_sum, sf_norm_sq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hpt b) 2) (by positivity)

end Quantum

theorem sf_C5 (qs : QSemantics) [RegEncoding qs.Basis] : PTPSpecClaim qs := by
  intro X φ P U η hU ψ
  let V : DiagPhase qs :=
    { op := P.op
      op_add := P.op_add
      op_smul := P.op_smul
      turn := fun b => φ / 2 * (extToInt (X 0) b : ℚ) * (extToInt (X 1) b : ℚ) * (extToInt (X 2) b : ℚ)
      op_ket := by
        intro b
        rw [P.op_ket]
        congr 1
        unfold PTP.ptpEigenphase Angle.toReal
        congr 1
        push_cast
        ring }
  exact sf_C4 qs U V η hU ψ

end
section



/-! ## distZ helper lemmas (shared with C1) -/

theorem sf_distZ_nonneg (q : ℚ) : 0 ≤ distZ q := abs_nonneg _

theorem sf_distZ_zero : distZ 0 = 0 := by simp [distZ]

theorem sf_distZ_le_abs_sub_int (q : ℚ) (k : ℤ) : distZ q ≤ |q - k| := round_le q k

theorem sf_distZ_add_le (p q : ℚ) : distZ (p + q) ≤ distZ p + distZ q := by
  have h := sf_distZ_le_abs_sub_int (p + q) (round p + round q)
  refine h.trans ?_
  have : p + q - ((round p + round q : ℤ) : ℚ) = (p - round p) + (q - round q) := by
    push_cast; ring
  rw [this]
  exact abs_add_le _ _

theorem sf_distZ_add_int (q : ℚ) (k : ℤ) : distZ (q + k) = distZ q := by
  unfold distZ
  rw [round_add_intCast]
  congr 1
  push_cast; ring

theorem sf_distZ_neg (q : ℚ) : distZ (-q) = distZ q := by
  have h1 : ∀ r : ℚ, distZ (-r) ≤ distZ r := by
    intro r
    have h := sf_distZ_le_abs_sub_int (-r) (-round r)
    refine h.trans (le_of_eq ?_)
    unfold distZ
    rw [← abs_neg]
    congr 1
    push_cast; ring
  exact le_antisymm (h1 q) (by simpa using h1 (-q))

theorem sf_distZ_sub_le (p q : ℚ) : distZ (p - q) ≤ distZ p + distZ q := by
  rw [sub_eq_add_neg]
  have := sf_distZ_add_le p (-q)
  rwa [sf_distZ_neg] at this

theorem sf_distZ_sub_int (q : ℚ) (k : ℤ) : distZ (q - k) = distZ q := by
  have := sf_distZ_add_int q (-k)
  simpa [sub_eq_add_neg] using this

/-! ## C3 -/

theorem sf_opsComp_smul {qs : QSemantics} (Ls : List (DiagPhase qs)) (a : ℂ) (ψ : qs.State) :
    opsComp Ls (a • ψ) = a • opsComp Ls ψ := by
  induction Ls generalizing ψ with
  | nil => simp [opsComp]
  | cons L Ls ih =>
    simp only [opsComp, List.foldr_cons, Function.comp_apply] at ih ⊢
    rw [L.op_smul, ih]

theorem sf_opsComp_ket {qs : QSemantics} (Ls : List (DiagPhase qs)) (b : qs.Basis) :
    opsComp Ls (qs.ket b) =
      Complex.exp (2 * Real.pi * Complex.I * (((Ls.map fun L => L.turn b).sum : ℚ) : ℝ) : ℂ) • qs.ket b := by
  induction Ls with
  | nil => simp [opsComp]
  | cons L Ls ih =>
    have h1 : opsComp (L :: Ls) (qs.ket b) = opsComp Ls (L.op (qs.ket b)) := rfl
    rw [h1, L.op_ket, sf_opsComp_smul, ih, smul_smul, ← Complex.exp_add]
    congr 2
    simp only [List.map_cons, List.sum_cons]
    push_cast
    ring

theorem sf_sum_distZ_le {qs : QSemantics} (Ls : List (LeafGate qs)) (b : qs.Basis) :
    distZ ((Ls.map fun L => L.gate.turn b).sum - (Ls.map fun L => L.ideal b).sum)
      ≤ (Ls.map (·.eta)).sum := by
  induction Ls with
  | nil => simp [sf_distZ_zero]
  | cons L Ls ih =>
    simp only [List.map_cons, List.sum_cons]
    have : L.gate.turn b + (Ls.map fun L => L.gate.turn b).sum
        - (L.ideal b + (Ls.map fun L => L.ideal b).sum)
        = (L.gate.turn b - L.ideal b) +
          ((Ls.map fun L => L.gate.turn b).sum - (Ls.map fun L => L.ideal b).sum) := by ring
    rw [this]
    exact (sf_distZ_add_le _ _).trans (add_le_add (L.within b) ih)

theorem sf_C3 (qs : QSemantics) : SiteFromLeavesClaim qs := by
  intro U Ls ideal hop hid b
  have hket := qs.ket_ne_zero b
  have h1 : U.op (qs.ket b) = opsComp (Ls.map (·.gate)) (qs.ket b) := hop _
  have hmap : (Ls.map (·.gate)).map (fun L => L.turn b) = Ls.map fun L => L.gate.turn b := by
    simp [List.map_map, Function.comp_def]
  rw [U.op_ket, sf_opsComp_ket, hmap] at h1
  have h2 := smul_left_injective ℂ hket h1
  rw [Complex.exp_eq_exp_iff_exists_int] at h2
  obtain ⟨n, hn⟩ := h2
  set S : ℚ := (Ls.map fun L => L.gate.turn b).sum with hS
  have hpi : (2 * Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h3 : ((U.turn b : ℝ) : ℂ) = ((S : ℝ) : ℂ) + (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    rw [mul_add, hn]; ring
  have h4 : (U.turn b : ℝ) = (S : ℝ) + (n : ℝ) := by exact_mod_cast h3
  have h5 : U.turn b = S + n := by exact_mod_cast h4
  obtain ⟨k, hk⟩ := hid b
  have h6 : U.turn b - ideal b =
      (S - (Ls.map fun L => L.ideal b).sum) + ((n + k : ℤ) : ℚ) := by
    rw [h5, hk]; push_cast; ring
  show distZ (U.turn b - ideal b) ≤ _
  rw [h6, sf_distZ_add_int]
  exact sf_sum_distZ_le Ls b

end
section


set_option maxRecDepth 1000000

def sf_c0 : ℚ := ((1225466869311869003767507296590106815764036158457411478164974526075364339668863254963873545730998664682819874056380646968897836378172840616768804897130690193610334841248895782179005534528564327946146226569185745063496849676672706573523026044553537481729638777297006744654737031691967488989298506274525943278365683787313042959989759454696103321046889375815826328817312896924239095766812428044983531571792134967873982700490209307589100997951700345791300990052539905884630155999200289542299783695209541313804036630938720935594513886855163952598935817424619496897734220695160213899964275037591531981278835205626135008319703211 : ℤ) : ℚ) / ((2934606398284018023776278651321031862306733658500046355935036330142225503038700113245041738140485359445137539403024215660827420002828817060719477778121256240735452652024069869019784763788617892261081229991469799705850239715251329353887874155782914779025550157947496258381567318400828672186206358065482578778676937528491936302930053771995385799610509414768366701496869932477839833391272917141236591487153033957855155719217051470818743142752566854696824542705759073783091837977772853326282854748507991680003662384818991614915368308414469550329434245555972930195792210660021518439664482204165701146375512756175002800214384928882688 : ℕ) : ℚ)

def sf_c1 : ℚ := ((732396977384355161448644288105479861110973744024088243023137387289445835701223734999423692895189265732204187623568943624507948866175496819370445019346584475924371766848400470638957841992453362198372704693516100500739240164150065953750738662099833947113386530040533171318278287608098914390069757698460811346247520570301433994560251342728181897054712245652105736454851555741383137256866977606716690870051057793678464316425996797036012048121020934757034611824620840403285227316469399427821894297222501087038092899929674932404442479940318289034937369697362539488754922942558019256064779245147448617571156972839270265551814351027 : ℤ) : ℚ) / ((657351833215620037325886417895911137156708339504010383729448137951858512680668825366889349343468720515710808826277424308025342080633655021601163022299161397924741394053391650660431787088650407866482195518089235134110453696216297775270883810895372910501723235380239161877471079321785622569710224206668097646423634006382193731856332044926966419112754108908114141135298864875036122679645133439636996493122279606559554881104619529463398463976574975452088697566090032527412571707021119145087359463665790136320820374199454121741042501084841179273793271004537936363857455187844820130484844013733117056788114857383200627248022224069722112 : ℕ) : ℚ)

def sf_c2 : ℚ := ((274531253869644767137177883578405595713168472594212322513311540063929570934393502131995174579958561133463368500312427689299401155482473569369471718914045550663904132133784255124295303610020442647822488403932826542967970072468134855157754904322525236375260530983261746779825309589120243247389055641143393588948088570277255132981358054887158883300285891510648536335291660822092771168985727507501743446846989858608419569523207399050286801245396861673166268344164830167194042418614159454199218698692315098100930605622707781785747936825320898586274921188836683528150851125170697295476669039590600567330568102525487884548877521399 : ℤ) : ℚ) / ((657351833215620037325886417895911137156708339504010383729448137951858512680668825366889349343468720515710808826277424308025342080633655021601163022299161397924741394053391650660431787088650407866482195518089235134110453696216297775270883810895372910501723235380239161877471079321785622569710224206668097646423634006382193731856332044926966419112754108908114141135298864875036122679645133439636996493122279606559554881104619529463398463976574975452088697566090032527412571707021119145087359463665790136320820374199454121741042501084841179273793271004537936363857455187844820130484844013733117056788114857383200627248022224069722112 : ℕ) : ℚ)

def sf_c3 : ℚ := ((27157479438003284018162689831109579600694436451851519679520488281418500175584550173301841966556805931206918558684092858638730803431016640802437689997690150588950998699089741666421988518205820361176813516225508696280058290242352534417856188149933774088807281453730461923733642826003560272595176444742953198716461728782686049117321915155562438753847692283360472391516509845181335675088108336941534717333613834151002235723891911453496703712745512793948677955013317343890495066962460032258258413129490350274034175110049597118503227585629410868029797054273504521701907465743087568551195195567488725659802276486968797819226943469 : ℤ) : ℚ) / ((82168979151952504665735802236988892144588542438001297966181017243982314085083603170861168667933590064463851103284678038503167760079206877700145377787395174740592674256673956332553973386081300983310274439761154391763806712027037221908860476361921613812715404422529895234683884915223202821213778025833512205802954250797774216482041505615870802389094263613514267641912358109379515334955641679954624561640284950819944360138077441182924807997071871931511087195761254065926571463377639893135919932958223767040102546774931765217630312635605147409224158875567242045482181898480602516310605501716639632098514357172900078406002778008715264 : ℕ) : ℚ)

def sf_c4 : ℚ := ((274536988988206171804384243930582163751215546868261237061829932250306145551571191387222089683905047066802280725739542447609375125579903098416620992137061611210046599218396409352974941398778357620124007790194345091390232490244981674715758313630762579187466143000319000743067244288964009770012215232064051795766238365159601257790042095897826076583643138513205701087738584160300251621227329417541980807997048791432157260899340872492121221703823527368386159462721327388934981667518880461719449183547266178903283657204655798537533679600889577585078395080796689609402518055176648423927101346034908068924598276581671061527740238529 : ℤ) : ℚ) / ((657351833215620037325886417895911137156708339504010383729448137951858512680668825366889349343468720515710808826277424308025342080633655021601163022299161397924741394053391650660431787088650407866482195518089235134110453696216297775270883810895372910501723235380239161877471079321785622569710224206668097646423634006382193731856332044926966419112754108908114141135298864875036122679645133439636996493122279606559554881104619529463398463976574975452088697566090032527412571707021119145087359463665790136320820374199454121741042501084841179273793271004537936363857455187844820130484844013733117056788114857383200627248022224069722112 : ℕ) : ℚ)

def sf_c5 : ℚ := ((116975081532988331353366965562309199664574719856899725110546163100873367140100254805262891075576826774158055899467813900249995111138076316240251344022402436798085050004537548670024323214626993066167642185367951850993695297116562878532529141276002289353737141072588042986108914467687619224551870168942120962458146681956418625675623372848993097140782832238433505794151842915403997167336995541427087325738255586790202311413349980184812889168181785673948357400906391385525707874015156280178574781383488881203115300965445301345574585840828662766717289575639065396772708618433636841186872811518958100368774300090877904255797155810523356923280032905914082836252779672815671978343233691620146773597109073160636995997702121513133755779180927649612881198741208147074875033012305002471685648516267472956136144615027385771384555742582615570350120354231045982994391073372387443172236834790173349962640776537554623618221239980590813027461355539291669357192250669141781660540777150376673933489741534613778940958813713080924223089847064186017517088058546360880049011751519468227133971642195266628292218062137533641568764901193780270395357483299182705776493534903929111006893179894138480186570973151293819340662498346885331405429129569370760103249569425242352716921194588235480844848271814762547879174562548066360286113191059981619045631849867965013193730750435842243836758519854513131989795822299977279477247905786347733136781513335999192482137113020843832172216123173421609418793541217586573770389726460122832212787300368015909054302933182901735115311648386667426780828061848980871641632966177927224809708833693689387094786927735747938613664718218451445075869335021488243537600102432944363909667652175411965589956591464597710831648409529664397030228835508400866225024571755588544534297077413 : ℤ) : ℚ) / ((180938628115981357296449165702079595579955658624174058547945059163823189861756423727618874224148821294851657755887996305002953529153055236811567032214528349132764494672245903021496619759285929293636031188444357780398682555084682672801854805756780845195641813772366324457408899095227811817936349778085918563931729140773835423159918497506155665907557537495051156196383458423578057843313319201084724246643742065751264629682186070815071270555959096193635329991595381095150112652857206148253734391038134574229431795389424086777069552566578949877641140952129578966939705942433406210979091899980137987622584929392261697148151115796525568238261658902832560920270568780384007412594998068191762681177859911068161258180538181111313959003705190006484222692028105911588575433938704955680323986860678031788356351662710581442681961470285842982275139033585394340851653737058014779387868621660350659620622469416724945119951908583358118673697895186937799238892492934478664638153275209615924011006664780047717282107274804387981617137731131287534148529026137583777509146167444658063380690335165003599058252799948161429434887582720623652563786548737139948558742754218920290338856498029842997652362461914061850181761259759567486779176373497168575914814340138153993238177651628229886941435973859964236740674089881780939538855007320016136607945812181091575069431910798585311624254251180010224904690006437657522852439059704938712628926223465010946219763613656672629771827178446200763526674513253237676177989249565613435835256063154528702243046111925191676184820960212574155120574948481816688207756182278040582489173419160104576227749616952445046825735983618128318034535350532330515712918531499208683890457886325698970787288245730771294661459559558907824585126274209456543399028183425377596094599963170832384 : ℕ) : ℚ)

def sf_c6 : ℚ := ((667525340659407873268661378118851433367904281172583519873468077584606759197425072126676156060592121209378547624684579054086655213089281653649657972557229535519631103309111613314857966858162437709174487638247831548629897142941529125161342434922579750160197109802357977478385925370138299806585653491105400842439887535431336666447479830938224939487493573692587987692264470066447651994632037193616238595218831682256638457102717388425999140581400534545937352291589410749176801965675592721293982034741591436647127464079120135797565150422811262082944323594783545123034424976466948776508816244831352610835774364222592674886342931161855338246209471058218091372404903422724589687809599295408259802684105296795727772909059167382925966627666140384131891045179222954685174859017991604419391269108800116870421046734772406754748068734260649387825112300849477845181849569998277041032830996836903751972146152658882335874571231366413108756600223023473515377267859447133999633085567844177788726839981429901168534907201670687574340758546733886972350319595699080792763811678208746907290885642680135282802605814782564191676536881758976623434835703744511518640333 : ℤ) : ℚ) / ((1837517743658207470685428317100118979947301672587597358810971621921056935321678363039133276409651944086475014167742039318897292072688891692154978684937200621282594831340582418074960076553499837035822112763277851266134768838506292183264339269204532429712943339942393792587887124451918168081465493071321939774039184986737377755044511214439555200206091602428900216854668654622435938452317317276720807418427318352304627343865796355028152535613988983452161466167799152271039773795276023388538996284675362825064408209786882757936091716670375552296850773496825572156336928944231459109636144769745192471052605898080065261837401401531198108976107511257826239445603975091935386982641651220813066887397212551020934969589170279847936704061020381253909368391122786335093697580598077051786116037857096872403738092766156002282756441338885402053696191698383762664391759808314045891459622774178941455860799827153859743938135270389717801025723593163575697328272008627222948211885958781315132776719757259521357775349503866875052420687911668661388267612039517122800411668766970252316444939265192642781773469948400940959294168748478283249198054495902467157636073652224 : ℕ) : ℚ)

def sf_c7 : ℚ := ((21363869038806215099771154244708266272384008523732786013813673305447810829201333737911216302321286046477723661392681609041584454540483660328205322481385393240635460291522141624873021874522597669459335864138319863934131850985823576417887132219937626892811884474588998167283660792704273939763714503036008238821848327990883113592106825419973899161121933456453839244740185135501509759755119678406647334234528815360524158190623387014531926628451096176005370805941834958523490191647726687154051476110656399535586125953794083812971219172523624140640989721121772659266140646695103854955663913628357433320845842774263109363600623836375058438196834988033524646819152337657202751105201027477587817412212275081210691697371230790767875658695906212391311963814671098676574490208160727094409937463677555460790578687980684356352897666209887956679316072100546188009423936560902524104672189779317093583866152146368583885258691441314330871730301397004712360242297849919641405508860218093953833082122214241716062139489891578544027634631513490456903428022350257318764429753044648335425028599412513977707398726696517681991013678553101572141403270616404993786208909 : ℤ) : ℚ) / ((58800567797062639061933706147203807358313653522803115481951091901473821930293707617252264845108862210767200453367745258204713346326044534148959317917990419881043034602898637378398722449711994785146307608424891240516312602832201349864458856614545037750814186878156601362812387982461381378606895778282302072769253919575596088161424358862065766406594931277724806939349396947917950030474154152855065837389674187273748075003705483360900881139647647470469166917369572872673272761448832748433247881109611610402061062713180248253954934933452017673499224751898418309002781726215406691508356632631846159073683388738562088378796844848998339487235440360250439662259327202941932383444532839066018140396710801632669919026853448955133974529952652200125099788515929162722998322579138465657155713211427099916919618968516992073048206122844332865718278134348280405260536313866049468526707928773726126587545594468923511806020328652470969632823154981234422314504704276071134342780350681002084248855032232304683448811184123740001677462013173397164424563585264547929613173400543048074126238056486164569016751038348830110697413399951305063974337743868878949044354356871168 : ℕ) : ℚ)

def sf_c8 : ℚ := ((972763213100497887484823041849249793473021266646499111297991715546715231710256488714260217164063634557232324207095920545016959082576244760543800281956712810380660696957509109920172753565696399250403758352597672537551625753950589504931871266010751898470365616155954111042499449688290044483773517414192353602791708117137745334626490674585757520251713921711853208111832280165935818767988563366597572090689529199812762777245447116621476682399164253280440351699099822185066852578101034067154828105135258088282002723043744789313529949008462977161903145624267121457315439379698083480226772533006295776853499065075051415897197876091692873702209905406428125568141113096869340215480178268958838096750044492425777251349616182567951268118827978760778911977674564083458795336869548997817584970583384228788468449526554030847103876347576789772058222602417623911011024303802654596080862782673001522302429556592134708785725596654197909620058643298390571905977103878084684344732017066520985320026628130098897327051343406930628613741587955886947760071396531112576382453583189301464765069406361399054796587868053979051004096310284589986931974130497925556973075179 : ℤ) : ℚ) / ((1881618169506004449981878596710521835466036912729699695422434940847162301769398643752072475043483590744550414507767848262550827082433425092766698173375693436193377107292756396108759118390783833124681843469596519696522003290630443195662683411665441208026053980101011243609996415438764204115420664905033666328616125426419074821165579483586104525011037800887193822059180702333374400975172932891362106796469573992759938400118575467548828196468724719055013341355826331925544728366362647949863932195507571532865954006821767944126557917870464565551975192060749385888089015238893014128267412244219077090357868439633986828121499035167946863591534091528014069192298470494141836270225050850112580492694745652245437408859310366564287184958484870404003193232509733207135946322532430901028982822765667197341427806992543746337542595931018651702984900299144972968337162043713582992854653720759236050801459023005552377792650516879071028250340959399501514064150536834276298968971221792066695963361031433749870361957891959680053678784421548709261586034728465533747621548817377538372039617807557266208536033227162563542317228798441762047178807803804126369419339419877376 : ℕ) : ℚ)

def sf_c9 : ℚ := ((473208467986582574556638802666680057796714163969442681689250802979126278556122140263958429699492742618781845307538831994083046270888456069475611428610485833455963465469990500158654489658972438341244216017174283087944956811415508076137282195898501962404598228803035682592397403782202869911895433090429998125528989842681061965381209720701587506194120114700212359420405574005683901552298051233654823311801558565139043869001661670511323032992106467381404259087776765417662821980125791629841516518595870094834218008347779937999235936812415667765780196650791806262094821898151075610206535710484586936470814715478707648659599972204010398239063921426461234927883842784775273345432986505858263220913905701008534981609531733916866570876104222273098438672317437275903867099946709872078414504752190772102366581725846910575074531491458520455229269357461306707061946592263363249576759274999581824322185662203686133679094914985316190687867134181195826543512761138166676997291942607176198027062126247166340346044151038423813696221591316279352288602601962897256848706284710676896576828853075787339063506086930077560185778298005817555050313 : ℤ) : ℚ) / ((796896291861956310982878988599369370395736029538158693747469152116505847605088653298379060105372285359481068677560948852960648021042209606932303410435463045456431891980136902398669551565680706331071828427864878919655182795735460104066963412697855418228141668640637868247948336618591874021902363968134089504940017074035339057007945254996141015802484966144879793513550118268949960473808649187542691325417866500667724079185002207451473759363363365727517898220218554978660953790092432309664133764594355472988578777902014624111332959737602987932933255474041144421147989517040703638330455594520302718969300336190914594186856992311800708471460904053316614862810865782857550665523754816066519804806418561796191560304436097356806406626179668991958701149449882286275288054057246265708904317301906578866155453340946666509149992505547499740653577407135840549898854384827855597385654225121741640820022181659317242447919771293189401568294625932155913226991043452073175840397692591911242555487055105323846305726997960581300785944076076695424584213026593522248742571658761407528261182964774840361144316534629658612925201163628507343947837734912 : ℕ) : ℚ)

def sf_c10 : ℚ := ((137277126476745083185975276890253586067105781066861828887424551391966452448605880149102195885599365080302277871927492424528591055209837773666993828200108421864056418037476757118526057489485306837361586127366445929118965736425737766784784328489660593256470823459236764111129882578165519510569229696469048360210786489800492659228506047181829113883693827682886949611773732497926670047098768858200960590658381527739653108792119140636588983655725040117953536287823979977857735705024593318232750652814996526174056323323510401783545177956629923281034132105092324223201203937721182486490807919872020662331128301230426466719137526785 : ℤ) : ℚ) / ((328675916607810018662943208947955568578354169752005191864724068975929256340334412683444674671734360257855404413138712154012671040316827510800581511149580698962370697026695825330215893544325203933241097759044617567055226848108148887635441905447686455250861617690119580938735539660892811284855112103334048823211817003191096865928166022463483209556377054454057070567649432437518061339822566719818498246561139803279777440552309764731699231988287487726044348783045016263706285853510559572543679731832895068160410187099727060870521250542420589636896635502268968181928727593922410065242422006866558528394057428691600313624011112034861056 : ℕ) : ℚ)

def sf_c11 : ℚ := ((732413949521598153817663296079415262040322552522836391761146146357875046581361318681402839187269274327366232733996925741883401553759870723178048615773221248131098414238274002428849681214839335301609750608879180878617189777295879603439750640435976473325072854566248584326135797927959224972484286179308750336399765578123905327668285992208456619506743904112298574132281374110367942740926456708401644940145337158134688670713917203384793007144652114396085169902275370359570971392559493814397629947858223418912094328841649048112469811130258938197202162488117256543557991546640237553423496623130529032295775893700708288021339827839 : ℤ) : ℚ) / ((657351833215620037325886417895911137156708339504010383729448137951858512680668825366889349343468720515710808826277424308025342080633655021601163022299161397924741394053391650660431787088650407866482195518089235134110453696216297775270883810895372910501723235380239161877471079321785622569710224206668097646423634006382193731856332044926966419112754108908114141135298864875036122679645133439636996493122279606559554881104619529463398463976574975452088697566090032527412571707021119145087359463665790136320820374199454121741042501084841179273793271004537936363857455187844820130484844013733117056788114857383200627248022224069722112 : ℕ) : ℚ)

def sf_c12 : ℚ := ((331810666046691975808348052564654101910640139914204751708993079421011665649986207423295011453828031196446207971079236138211703424742969205674855338070654320995750619477947826383593970042949466952687901537877171971020552598725796916731141814665188534418228842641304011062510471758224572492189940654999342132859334024580955269411265448315698949955770508195610547100347192780778971362439060726190857633840122691918675012092255207674548017469076476467111617377733393429354947408480761057182976212305409492682904304099018588654974218646848148403614546808237407804941582868822764289164333287560647987670647935599979105397305695289 : ℤ) : ℚ) / ((657351833215620037325886417895911137156708339504010383729448137951858512680668825366889349343468720515710808826277424308025342080633655021601163022299161397924741394053391650660431787088650407866482195518089235134110453696216297775270883810895372910501723235380239161877471079321785622569710224206668097646423634006382193731856332044926966419112754108908114141135298864875036122679645133439636996493122279606559554881104619529463398463976574975452088697566090032527412571707021119145087359463665790136320820374199454121741042501084841179273793271004537936363857455187844820130484844013733117056788114857383200627248022224069722112 : ℕ) : ℚ)

def sf_c13 : ℚ := ((54317069817020234606965475708983487284292220026300886570278619206089481133139367703382253988285844565653754306233611494590029637933917657095802914610234389335763304490817550314664648570588431431011827876496482124962654578934549875844137555220091864097366883677676909097282570890244480428599427694576239968781300908862363883999753612255445355203143867080233239599041825631027003266878919350484343111525737573014401257335893362399355262401342402663144101535860005073527395765519938427977058699271526066293275492262362634294301614017107239996774330649483305746334820685339533887359031276680062915105839792564587028882557656319 : ℤ) : ℚ) / ((164337958303905009331471604473977784289177084876002595932362034487964628170167206341722337335867180128927702206569356077006335520158413755400290755574790349481185348513347912665107946772162601966620548879522308783527613424054074443817720952723843227625430808845059790469367769830446405642427556051667024411605908501595548432964083011231741604778188527227028535283824716218759030669911283359909249123280569901639888720276154882365849615994143743863022174391522508131853142926755279786271839865916447534080205093549863530435260625271210294818448317751134484090964363796961205032621211003433279264197028714345800156812005556017430528 : ℕ) : ℚ)

def sf_c14 : ℚ := ((331751398222747384744533433394832831422218202531158226565976419909067713446193521005832425860791422421154598193155376513494834115550851289138533921006147165356076619810271052867512740676207160290936581726051684654255357410969790088243945860722653417802315696419486380977109146951798398292540539697237103994567411987809764740556322264692826949098910429159362507834896651883658227644033437597385515994306387141600693662566725683032081634183012644615984229976718723613813757550091432186401765181441448954996258364446697372120648585205543634245392701176465990735217099609819206371061993005757625551417795327030279562631773816541 : ℤ) : ℚ) / ((657351833215620037325886417895911137156708339504010383729448137951858512680668825366889349343468720515710808826277424308025342080633655021601163022299161397924741394053391650660431787088650407866482195518089235134110453696216297775270883810895372910501723235380239161877471079321785622569710224206668097646423634006382193731856332044926966419112754108908114141135298864875036122679645133439636996493122279606559554881104619529463398463976574975452088697566090032527412571707021119145087359463665790136320820374199454121741042501084841179273793271004537936363857455187844820130484844013733117056788114857383200627248022224069722112 : ℕ) : ℚ)

def sf_c15 : ℚ := ((41477194608017927711847695695557336505390194033544797252329097858981334768021958719679028290968502641121510303077202751373505812253872015171305022487802569668329713944063875829790460169009971101811850765088739054785499528468899281710169127673711520391007433628896380057125008577942538936467769568925513831639422162427604252897346245580143750183775689104746401864343635227418655516521519241482432125399339596980721132980069306171694786590858308097821314750064375926196052974680714539975222181162242380225850968395112499196066669941475734481167608861771028548192725089886775643376326056287843060245473338158816213834275041299 : ℤ) : ℚ) / ((164337958303905009331471604473977784289177084876002595932362034487964628170167206341722337335867180128927702206569356077006335520158413755400290755574790349481185348513347912665107946772162601966620548879522308783527613424054074443817720952723843227625430808845059790469367769830446405642427556051667024411605908501595548432964083011231741604778188527227028535283824716218759030669911283359909249123280569901639888720276154882365849615994143743863022174391522508131853142926755279786271839865916447534080205093549863530435260625271210294818448317751134484090964363796961205032621211003433279264197028714345800156812005556017430528 : ℕ) : ℚ)

theorem sf_chunk0 : ephasePerWindow ((selected31Records.drop 0).take 10) = sf_c0 := by decide +kernel

theorem sf_chunk1 : ephasePerWindow ((selected31Records.drop 10).take 10) = sf_c1 := by decide +kernel

theorem sf_chunk2 : ephasePerWindow ((selected31Records.drop 20).take 10) = sf_c2 := by decide +kernel

theorem sf_chunk3 : ephasePerWindow ((selected31Records.drop 30).take 10) = sf_c3 := by decide +kernel

theorem sf_chunk4 : ephasePerWindow ((selected31Records.drop 40).take 10) = sf_c4 := by decide +kernel

theorem sf_chunk5 : ephasePerWindow ((selected31Records.drop 50).take 10) = sf_c5 := by decide +kernel

theorem sf_chunk6 : ephasePerWindow ((selected31Records.drop 60).take 10) = sf_c6 := by decide +kernel

theorem sf_chunk7 : ephasePerWindow ((selected31Records.drop 70).take 10) = sf_c7 := by decide +kernel

theorem sf_chunk8 : ephasePerWindow ((selected31Records.drop 80).take 10) = sf_c8 := by decide +kernel

theorem sf_chunk9 : ephasePerWindow ((selected31Records.drop 90).take 10) = sf_c9 := by decide +kernel

theorem sf_chunk10 : ephasePerWindow ((selected31Records.drop 100).take 10) = sf_c10 := by decide +kernel

theorem sf_chunk11 : ephasePerWindow ((selected31Records.drop 110).take 10) = sf_c11 := by decide +kernel

theorem sf_chunk12 : ephasePerWindow ((selected31Records.drop 120).take 10) = sf_c12 := by decide +kernel

theorem sf_chunk13 : ephasePerWindow ((selected31Records.drop 130).take 10) = sf_c13 := by decide +kernel

theorem sf_chunk14 : ephasePerWindow ((selected31Records.drop 140).take 10) = sf_c14 := by decide +kernel

theorem sf_chunk15 : ephasePerWindow ((selected31Records.drop 150).take 10) = sf_c15 := by decide +kernel

theorem sf_eph_split (L : List Rec) (n : ℕ) :
    ephasePerWindow L = ephasePerWindow (L.take n) + ephasePerWindow (L.drop n) := by
  unfold ephasePerWindow
  conv_lhs => rw [← List.take_append_drop n L]
  rw [List.map_append, List.sum_append]

theorem sf_step (L : List Rec) (a b : ℕ) (h : a + 10 = b) :
    ephasePerWindow (L.drop a) = ephasePerWindow ((L.drop a).take 10) + ephasePerWindow (L.drop b) := by
  rw [sf_eph_split (L.drop a) 10]
  have : (L.drop a).drop 10 = L.drop b := by
    subst h; rw [List.drop_drop]
  rw [this]

theorem sf_len : selected31Records.length ≤ 160 := by decide +kernel

theorem sf_total : ephasePerWindow selected31Records =
    sf_c0 + sf_c1 + sf_c2 + sf_c3 + sf_c4 + sf_c5 + sf_c6 + sf_c7 + sf_c8 + sf_c9 + sf_c10 + sf_c11
      + sf_c12 + sf_c13 + sf_c14 + sf_c15 := by
  have s0 := sf_step selected31Records 0 10 rfl
  have c0 := sf_chunk0
  have s1 := sf_step selected31Records 10 20 rfl
  have c1 := sf_chunk1
  have s2 := sf_step selected31Records 20 30 rfl
  have c2 := sf_chunk2
  have s3 := sf_step selected31Records 30 40 rfl
  have c3 := sf_chunk3
  have s4 := sf_step selected31Records 40 50 rfl
  have c4 := sf_chunk4
  have s5 := sf_step selected31Records 50 60 rfl
  have c5 := sf_chunk5
  have s6 := sf_step selected31Records 60 70 rfl
  have c6 := sf_chunk6
  have s7 := sf_step selected31Records 70 80 rfl
  have c7 := sf_chunk7
  have s8 := sf_step selected31Records 80 90 rfl
  have c8 := sf_chunk8
  have s9 := sf_step selected31Records 90 100 rfl
  have c9 := sf_chunk9
  have s10 := sf_step selected31Records 100 110 rfl
  have c10 := sf_chunk10
  have s11 := sf_step selected31Records 110 120 rfl
  have c11 := sf_chunk11
  have s12 := sf_step selected31Records 120 130 rfl
  have c12 := sf_chunk12
  have s13 := sf_step selected31Records 130 140 rfl
  have c13 := sf_chunk13
  have s14 := sf_step selected31Records 140 150 rfl
  have c14 := sf_chunk14
  have s15 := sf_step selected31Records 150 160 rfl
  have c15 := sf_chunk15
  have hnil : ephasePerWindow (selected31Records.drop 160) = 0 := by
    rw [List.drop_eq_nil_of_le sf_len]; simp [ephasePerWindow]
  rw [List.drop_zero] at s0 c0
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, hnil, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] 
  ring

theorem sf_C6 : EphaseTableClaim := by
  unfold EphaseTableClaim
  rw [sf_total]
  unfold perWindowIF sf_c0 sf_c1 sf_c2 sf_c3 sf_c4 sf_c5 sf_c6 sf_c7 sf_c8 sf_c9 sf_c10 sf_c11 sf_c12 sf_c13 sf_c14 sf_c15
  decide +kernel

theorem sf_C7 : EphaseBoundClaim := by
  have h : ephasePerWindow selected31Records = perWindowIF := sf_C6
  unfold EphaseBoundClaim
  rw [h]
  unfold perWindowIF
  decide +kernel

end
section


theorem sf_encDelta_nonneg (τ : ℚ) (wz A j : ℕ) : 0 ≤ encDelta τ wz A j := by
  unfold encDelta encC
  set x : ℚ := Int.fract (τ * (sw wz j : ℚ)) * 2 ^ A with hx
  have hx0 : 0 ≤ x := mul_nonneg (Int.fract_nonneg _) (by positivity)
  have hf0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
  have hcast : (((⌊x⌋).toNat : ℕ) : ℚ) = ((⌊x⌋ : ℤ) : ℚ) := by
    have : (((⌊x⌋).toNat : ℕ) : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg hf0
    rw [← Int.cast_natCast, this]
  rw [hcast]
  have hle : ((⌊x⌋ : ℤ) : ℚ) ≤ x := Int.floor_le x
  have hpos : (0 : ℚ) < 2 ^ A := by positivity
  rw [sub_nonneg, div_le_iff₀ hpos]
  exact hle

theorem sf_allowance_nonneg (τ : ℚ) (wx wz A b : ℕ) : 0 ≤ allowance τ wx wz A b := by
  unfold allowance
  apply add_nonneg
  · apply mul_nonneg (by positivity)
    apply List.sum_nonneg
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact sf_encDelta_nonneg τ wz A j
  · split_ifs
    · positivity
    · exact le_rfl

theorem sf_C8 : EphaseRealClaim := by
  unfold EphaseRealClaim
  have hpi : Real.pi ≤ 22 / 7 := by
    have := Real.pi_lt_d4
    norm_num at this ⊢
    linarith
  -- termwise bound
  have key : ∀ L : List Rec,
      (L.map fun r => (r.mult : ℝ) * (2 * Real.pi * (allowance r.τ r.wx r.wz r.A r.b : ℝ))).sum
        ≤ ((ephasePerWindow L : ℚ) : ℝ) := by
    intro L
    induction L with
    | nil => simp [ephasePerWindow]
    | cons r L ih =>
      have ih' : ((L.map fun r => (r.mult : ℝ) * (2 * Real.pi * (allowance r.τ r.wx r.wz r.A r.b : ℝ))).sum)
          ≤ ((ephasePerWindow L : ℚ) : ℝ) := ih
      have hcons : ephasePerWindow (r :: L) = r.charge + ephasePerWindow L := by
        simp [ephasePerWindow]
      have ha : (0 : ℝ) ≤ (allowance r.τ r.wx r.wz r.A r.b : ℝ) := by
        exact_mod_cast sf_allowance_nonneg r.τ r.wx r.wz r.A r.b
      have hm : (0 : ℝ) ≤ (r.mult : ℝ) := Nat.cast_nonneg _
      have hone : (r.mult : ℝ) * (2 * Real.pi * (allowance r.τ r.wx r.wz r.A r.b : ℝ))
          ≤ ((r.charge : ℚ) : ℝ) := by
        unfold Rec.charge piUp
        push_cast
        have : Real.pi * (allowance r.τ r.wx r.wz r.A r.b : ℝ) ≤ 22 / 7 * (allowance r.τ r.wx r.wz r.A r.b : ℝ) :=
          mul_le_mul_of_nonneg_right hpi ha
        nlinarith [mul_le_mul_of_nonneg_left this hm]
      rw [hcons]
      simp only [List.map_cons, List.sum_cons]
      push_cast
      linarith
  have := key selected31Records
  push_cast
  have h157 : (0 : ℝ) ≤ 157 := by norm_num
  exact mul_le_mul_of_nonneg_left this h157

end
end Shor.VE2.Leaf


namespace Shor.VE2.Reference
open Shor Shor.VE2.Leaf

/-- Reference-name alias (`packages/VE-P9/_judge/Reference.lean`). -/
theorem ve_p9_leaf : LeafAllowanceClaim :=
  Shor.VE2.Leaf.sf_C1

/-- Reference-name alias (`packages/VE-P9/_judge/Reference.lean`). -/
theorem ve_p9_phase : PhaseDistClaim :=
  Shor.VE2.Leaf.sf_C2

/-- Reference-name alias (`packages/VE-P9/_judge/Reference.lean`). -/
theorem ve_p9_site (qs : QSemantics) : SiteFromLeavesClaim qs :=
  Shor.VE2.Leaf.sf_C3 qs

/-- Reference-name alias (`packages/VE-P9/_judge/Reference.lean`). -/
theorem ve_p9_norm (qs : QSemantics) : DiagNormClaim qs :=
  Shor.VE2.Leaf.sf_C4 qs

/-- Reference-name alias (`packages/VE-P9/_judge/Reference.lean`). -/
theorem ve_p9_ptp (qs : QSemantics) [RegEncoding qs.Basis] : PTPSpecClaim qs :=
  Shor.VE2.Leaf.sf_C5 qs

/-- Reference-name alias (`packages/VE-P9/_judge/Reference.lean`). -/
theorem ve_p9_table : EphaseTableClaim :=
  Shor.VE2.Leaf.sf_C6

/-- Reference-name alias (`packages/VE-P9/_judge/Reference.lean`). -/
theorem ve_p9_bound : EphaseBoundClaim :=
  Shor.VE2.Leaf.sf_C7

/-- Reference-name alias (`packages/VE-P9/_judge/Reference.lean`). -/
theorem ve_p9_real : EphaseRealClaim :=
  Shor.VE2.Leaf.sf_C8

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p9_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p9_leaf

/-- info: 'Shor.VE2.Reference.ve_p9_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p9_phase

/-- info: 'Shor.VE2.Reference.ve_p9_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p9_site

/-- info: 'Shor.VE2.Reference.ve_p9_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p9_norm

/-- info: 'Shor.VE2.Reference.ve_p9_ptp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p9_ptp

/-- info: 'Shor.VE2.Reference.ve_p9_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p9_table

/-- info: 'Shor.VE2.Reference.ve_p9_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p9_bound

/-- info: 'Shor.VE2.Reference.ve_p9_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p9_real
