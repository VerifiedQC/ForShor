import StreamedComparator.StreamMath

namespace Hybrid.StreamArithmetic
open StreamedComparator.StreamMath

/-- Euclidean quotient is essential: the multiplier may be negative. -/
def low (K a L : ℤ) : ℤ := (a*L) % K
def quotient (K a L : ℤ) : ℤ := (a*L) / K
def high (K B a L V : ℤ) : ℤ := (V + quotient K a L) % B

theorem quotient_remainder (K a L : ℤ) :
    a*L - low K a L = K * quotient K a L := by
  have h := Int.emod_add_mul_ediv (a*L) K
  unfold low quotient
  nlinarith

/-- Replacing the resident low digit consumes it exactly once. -/
theorem resident_cancel (K a L V : ℤ) :
    L + K*V + (a-1)*L = K*V + a*L := by ring

/-- The split transfer implements the packed modular update with no quotient tape. -/
theorem split_packed {K B : ℤ} (hK : 0 < K) (hB : 0 < B)
    (a L V : ℤ) :
    low K a L + K * high K B a L V = (K*V+a*L) % (K*B) := by
  have hr : 0 ≤ (a*L)%K ∧ (a*L)%K < K :=
    ⟨Int.emod_nonneg _ (ne_of_gt hK), Int.emod_lt_of_pos _ hK⟩
  have hd := Int.emod_add_mul_ediv (a*L) K
  have he : K*V+a*L = (V+(a*L)/K)*K+(a*L)%K := by nlinarith
  rw [he, mul_comm K B, concatenated_mod hK hB hr]
  unfold low high quotient
  ring

/-- A disjoint high-work product is another translation of the same Fourier suffix. -/
theorem split_product {K B : ℤ} (hK : 0 < K) (hB : 0 < B)
    (M L H V : ℤ) :
    low K (-M) L + K * high K B (-M) L (V-M*H) =
      (K*V-M*(L+K*H)) % (K*B) := by
  rw [split_packed hK hB]
  congr 1
  ring

/-- The helper's toggling depends on the full strict product difference. -/
theorem helper_bit {K B D P : ℤ} (hK : 0 < K) (hB : 0 < B)
    (hD : 0 ≤ D ∧ D < B) (hP : 0 ≤ P ∧ P < B*K) (h : Bool) :
    decide (B*K ≤ ((D+(if h then B else 0))*K-P) % (2*(B*K))) =
      xor h (decide (D*K<P)) := by
  have he : (D+(if h then B else 0))*K-P =
      D*K+(if h then B*K else 0)-P := by
    cases h <;> simp
    ring
  rw [he]
  exact dirty_high_borrow (mul_pos hB hK)
    ⟨mul_nonneg hD.1 (le_of_lt hK), mul_lt_mul_of_pos_right hD.2 hK⟩ hP h

/-- A mask on the original data top bit makes the comparison full-domain. -/
theorem full_mask {K B D P : ℤ} (hK : 0 < K) (_hB : 0 < B)
    (hD : 0 ≤ D ∧ D < B) (hP : 0 ≤ P ∧ P < B*K) (top : Bool) :
    ((!top) && decide (D*K<P)) =
      decide ((D+(if top then B else 0))*K<P) := by
  cases top
  · simp
  · have hn : ¬ (D+B)*K<P := by nlinarith
    simp [hn]

/-- Two actual helper reads remove its arbitrary initial value. -/
theorem masked_flag {K B D P : ℤ} (hK : 0 < K) (hB : 0 < B)
    (hD : 0 ≤ D ∧ D < B) (hP : 0 ≤ P ∧ P < B*K)
    (f top h : Bool) :
    xor (xor f ((!top) && h))
      ((!top) && decide (B*K ≤ ((D+(if h then B else 0))*K-P) % (2*(B*K)))) =
      xor f (decide ((D+(if top then B else 0))*K<P)) := by
  rw [helper_bit hK hB hD hP, dirty_flag_cancel, full_mask hK hB hD hP]

/-- Step 3 uses a dirty high bit to expose D<N and then complements that predicate. -/
theorem step3_flag {B D N : ℤ} (hB : 0 < B)
    (hD : 0 ≤ D ∧ D < B) (hN : 0 ≤ N ∧ N < B) (f h : Bool) :
    !(xor (xor f h) (decide (B ≤ (D+(if h then B else 0)-N) % (2*B)))) =
      xor f (decide (N≤D)) := by
  rw [dirty_high_borrow hB hD hN]
  have he : decide (N≤D) = !decide (D<N) := by
    by_cases hn : D<N <;> simp [hn, show (N≤D) ↔ ¬ D<N by omega]
  rw [he]
  cases f <;> cases h <;> cases decide (D<N) <;> decide

#print axioms quotient_remainder
#print axioms resident_cancel
#print axioms split_packed
#print axioms split_product
#print axioms helper_bit
#print axioms full_mask
#print axioms masked_flag
#print axioms step3_flag
end Hybrid.StreamArithmetic
