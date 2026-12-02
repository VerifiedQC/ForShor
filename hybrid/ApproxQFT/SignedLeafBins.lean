import ApproxQFT.PhaseFrequency
import Mathlib.Algebra.BigOperators.Intervals

namespace ArithmeticAQFT

open Shor PhaseFrequency
open scoped BigOperators

/-- Locations shared by all disjoint-wire pairs of the given control kind. -/
def signedPairBins (controlled : Bool) (θ : Angle) (n : ℕ) : List (Angle × ℕ) :=
  if controlled then [(θ / 2 / 2, 2*n), (-(θ / 2 / 2), n), (θ/2,n), (-(θ/2),n)]
  else [(θ/2, 2*n), (-(θ/2),n)]

def signedPairAngle (a b : ℕ) (φ : Angle) (i j : ℕ) : Angle :=
  φ * (signedBitWeight a i : ℚ) * (signedBitWeight b j : ℚ)

/-- Number of positions on diagonal s of the ordinary (unsigned interior) rectangle. -/
def diagonalPairs (a b s : ℕ) := min a (s+1) - (s+1-b)

/-- For two positive widths, separate the interior, last column, last row, and corner.
Each interior diagonal produces one weighted pattern. The two edges are linear in width. -/
def signedLeafBins (controlled : Bool) (φ : Angle) : ℕ → ℕ → List (Angle × ℕ)
  | 0, _ | _, 0 => []
  | a+1, b+1 =>
    let angle := signedPairAngle (a+1) (b+1) φ
    (List.range (a+b)).flatMap (fun s => signedPairBins controlled
      (φ * (2 : ℚ)^s) (diagonalPairs a b s)) ++
    (List.range a).flatMap (fun i => signedPairBins controlled (angle i b) 1) ++
    (List.range b).flatMap (fun j => signedPairBins controlled (angle a j) 1) ++
    signedPairBins controlled (angle a b) 1

def signedLeafFrequency (controlled : Bool) (φ : Angle) (a b : ℕ)
    (inverse : Bool := false) : PhaseFrequency :=
  let f := collect (signedLeafBins controlled φ a b)
  if inverse then f.inverse else f

private theorem binHistogram_flatRange (n : ℕ) (f : ℕ → List (Angle × ℕ)) :
    binHistogram ((List.range n).flatMap f) =
      ∑ i ∈ Finset.range n, binHistogram (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.range_succ, List.flatMap_append, Finset.sum_range_succ, ih]

theorem signedPairBins_scale (c : Bool) (θ : Angle) (n : ℕ) :
    binHistogram (signedPairBins c θ n) = n • binHistogram (signedPairBins c θ 1) := by
  cases c <;> simp only [signedPairBins, Bool.false_eq_true, ite_false, ite_true,
    binHistogram_cons, binHistogram_nil, one_smul, add_zero, smul_add,
    smul_smul, Nat.mul_comm]

/-- Reindex an additive rectangle by i+j, counting each diagonal in constant many
natural-number operations. The double sum is used only in this proof. -/
theorem sum_rectangle_diagonals {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (i+j)) =
      ∑ s ∈ Finset.range (a+b), diagonalPairs a b s • f s := by
  have row (i : ℕ) (hi : i ∈ Finset.range a) :
      (∑ j ∈ Finset.range b, f (i+j)) =
      ∑ s ∈ Finset.range (a+b), if i ≤ s ∧ s < i+b then f s else 0 := by
    rw [← Finset.sum_filter]
    have filt : (Finset.range (a+b)).filter (fun s => i ≤ s ∧ s < i+b) = Finset.Ico i (i+b) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at *
      omega
    rw [filt, Finset.sum_Ico_eq_sum_range]
    simp
  rw [Finset.sum_congr rfl row, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter]
  have filt : (Finset.range a).filter (fun i => i ≤ s ∧ s < i+b) =
      Finset.Ico (s+1-b) (min a (s+1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lt_min_iff]
    omega
  simp [filt, diagonalPairs]

theorem signedLeafBins_histogram (c : Bool) (φ : Angle) (a b : ℕ) :
    binHistogram (signedLeafBins c φ a b) =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
        binHistogram (signedPairBins c (signedPairAngle a b φ i j) 1) := by
  cases a with
  | zero => simp [signedLeafBins]
  | succ a =>
    cases b with
    | zero => simp [signedLeafBins]
    | succ b =>
      simp only [signedLeafBins, binHistogram_append, binHistogram_flatRange]
      rw [Finset.sum_range_succ (n := a)]
      simp_rw [Finset.sum_range_succ (n := b)]
      rw [Finset.sum_add_distrib]
      have interior : (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
          binHistogram (signedPairBins c (signedPairAngle (a+1) (b+1) φ i j) 1)) =
          ∑ s ∈ Finset.range (a+b), binHistogram
            (signedPairBins c (φ * (2 : ℚ)^s) (diagonalPairs a b s)) := by
        calc
          _ = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
              binHistogram (signedPairBins c (φ * (2 : ℚ)^(i+j)) 1) := by
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
            have h₁ : i ≠ a := by simp only [Finset.mem_range] at hi; omega
            have h₂ : j ≠ b := by simp only [Finset.mem_range] at hj; omega
            simp [signedPairAngle, signedBitWeight, h₁, h₂, pow_add, mul_assoc]
          _ = _ := by
            rw [sum_rectangle_diagonals a b (fun s => binHistogram (signedPairBins c (φ * (2 : ℚ)^s) 1))]
            exact Finset.sum_congr rfl fun s _ => (signedPairBins_scale _ _ _).symm
      rw [interior]
      abel

private theorem pairBins_mul (c : Bool) (q θ : Angle) :
    (binHistogram (signedPairBins c θ 1)).map (q * ·) =
      binHistogram (signedPairBins c (q*θ) 1) := by
  cases c <;> simp only [signedPairBins, Bool.false_eq_true, ite_false, ite_true,
    binHistogram_cons, binHistogram_nil, Multiset.map_add, Multiset.map_nsmul,
    Multiset.map_singleton, Multiset.map_zero, mul_neg, mul_div_assoc]

/-- A recursive caller may compute the unit-coefficient leaf once and reuse it for
all coefficients, including zero. The equality is extensional on signed angles. -/
theorem signedLeafFrequency_push (c : Bool) (q φ : Angle) (a b : ℕ) (inv : Bool) :
    (push q (signedLeafFrequency c φ a b inv)).histogram =
      (signedLeafFrequency c (q*φ) a b inv).histogram := by
  have forward : (binHistogram (signedLeafBins c φ a b)).map (q * ·) =
      binHistogram (signedLeafBins c (q*φ) a b) := by
    rw [signedLeafBins_histogram, signedLeafBins_histogram]
    change Multiset.mapAddMonoidHom (q * ·) _ = _
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (binHistogram _).map (q * ·) = _
    rw [pairBins_mul]
    simp [signedPairAngle, mul_assoc]
  cases inv with
  | false =>
    simpa only [signedLeafFrequency, Bool.false_eq_true, ite_false, histogram_push,
      histogram_collect, histogram_empty, zero_add] using forward
  | true =>
    simp only [signedLeafFrequency, ite_true, histogram_push, histogram_inverse,
      histogram_collect, histogram_empty, zero_add]
    rw [← forward, Multiset.map_map, Multiset.map_map]
    simp

end ArithmeticAQFT
