import ForShor.Extensions.VE2.Proofs.Leaf
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Support.Mirror

namespace Shor.VE2.Native.D4.Interpolation
open Leaf

/-- Signed interval; width positivity is carried independently in a tree. -/
def Fits (w : ℕ) (x : ℤ) := -(2:ℤ)^(w-1) ≤ x ∧ x < 2^(w-1)

def bits (x : ℤ) (j : ℕ) := decide (x / 2^j % 2 = 1)

theorem sval_bits {w : ℕ} (hw : 0 < w) {x : ℤ} (hx : Fits w x) :
    sval w (bits x) = x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  change -(2:ℤ)^n ≤ x ∧ x < 2^n at hx
  have lo : -1 ≤ x / 2^n := by
    rw [Int.le_ediv_iff_mul_le (by positivity)]
    simpa using hx.1
  have hi : x / 2^n < 1 := by
    rw [Int.ediv_lt_iff_lt_mul (by positivity)]
    simpa using hx.2
  rw [sf_sval_succ]
  refine Eq.trans ?_ (PTP.lower_add_top 2 (by decide) x n)
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [bits, decide_eq_true_eq]
    split
    · rename_i h
      rw [h, one_mul]
    · rw [show x / 2^i % 2 = 0 by omega, zero_mul]
  · simp only [bits, decide_eq_true_eq]
    rcases show x / 2^n = -1 ∨ x / 2^n = 0 by omega with h | h <;> norm_num [h]

theorem fits_product {w : ℕ} (hw : 0 < w) {x y : ℤ} (hx : Fits w x) (hy : Fits w y) :
    Fits (2*w) (x*y) := by
  have bound {v : ℤ} (h : Fits w v) : |v| ≤ 2^(w-1) := abs_le.mpr ⟨h.1,h.2.le⟩
  have h : |x*y| < (2:ℤ)^(2*w-1) := by
    rw [abs_mul, show 2*w-1 = (w-1)+(w-1)+1 by omega, pow_succ, pow_add]
    refine lt_of_le_of_lt (mul_le_mul (bound hx) (bound hy) (abs_nonneg _) (by positivity)) ?_
    exact lt_mul_of_one_lt_right (by positivity) (by decide)
  exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩

structure Shape where
  k : ℕ
  m : ℕ
  child : ℕ

def Shape.base (s : Shape) := (2:ℤ)^s.m
def Shape.top (s : Shape) := (2:ℤ)^(s.m-1)
def Shape.radius (s : Shape) (i : Fin s.k) := if i.val+1 = s.k then s.top else s.base-1
def Shape.digit (s : Shape) (x : ℤ) := PTP.limbs s.k s.base x
def coeff (r : List ℤ) {k : ℕ} (i : Fin k) : ℤ := r[i.val]?.getD 0
def Shape.eval (s : Shape) (r : List ℤ) (x : ℤ) := ∑ i, s.digit x i * coeff r i

def Shape.Room (s : Shape) (w : ℕ) : Prop :=
  0 < s.k ∧ 0 < s.child ∧ (2:ℤ)^(w-1) ≤ s.top * s.base^(s.k-1)

def Shape.Safe (s : Shape) (r : List ℤ) : Prop :=
  ∑ i : Fin s.k, s.radius i * |coeff r i| < (2:ℤ)^(s.child-1)

theorem Shape.pack {s : Shape} {w : ℕ} (hs : s.Room w) (x : ℤ) :
    ∑ i : Fin s.k, s.digit x i * s.base^i.val = x :=
  PTP.sum_limbs _ hs.1 _ (by unfold base; positivity) _

theorem Shape.bound {s : Shape} {w : ℕ} (hs : s.Room w) {x : ℤ} (hx : Fits w x)
    (i : Fin s.k) : |s.digit x i| ≤ s.radius i := by
  have h : 0 < s.base := by unfold base; positivity
  unfold digit PTP.limbs radius
  split
  · rename_i hi
    rw [show i.val = s.k-1 by omega]
    apply abs_le.mpr
    constructor
    · rw [Int.le_ediv_iff_mul_le (by positivity), neg_mul]
      exact le_trans (neg_le_neg hs.2.2) hx.1
    · exact le_of_lt ((Int.ediv_lt_iff_lt_mul (by positivity)).mpr (hx.2.trans_le hs.2.2))
  · rw [abs_of_nonneg (Int.emod_nonneg _ h.ne')]
    exact Int.le_sub_one_of_lt (Int.emod_lt_of_pos _ h)

theorem Shape.fits {s : Shape} {w : ℕ} (hs : s.Room w) {r : List ℤ} (hr : s.Safe r)
    {x : ℤ} (hx : Fits w x) : Fits s.child (s.eval r x) := by
  have h : |s.eval r x| < (2:ℤ)^(s.child-1) := by
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) (lt_of_le_of_lt ?_ hr)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bound hs hx i) (abs_nonneg _)
  exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩

end Shor.VE2.Native.D4.Interpolation
