import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace StreamedComparator.StreamMath

/-- Integer division with a nonzero low remainder changes strict comparison. -/
theorem strict_of_divmod {D B P q r : ℕ} (hB : 0 < B)
    (hP : P = q * B + r) (hr : r < B) :
    D * B < P ↔ D < q ∨ (D = q ∧ 0 < r) := by
  constructor
  · intro h
    by_cases hd : D < q
    · exact Or.inl hd
    · right
      have hle : D ≤ q := by
        by_contra hn
        have hnext : q + 1 ≤ D := by omega
        nlinarith
      have he : D = q := by omega
      exact ⟨he, by subst D; omega⟩
  · rintro (h | ⟨rfl, h⟩)
    · have hn : D + 1 ≤ q := by omega
      nlinarith
    · omega

/-- The ceiling formulation includes the lower-product remainder. -/
theorem strict_ceiling {D B P q r : ℕ} (hB : 0 < B)
    (hP : P = q * B + r) (hr : r < B) :
    D * B < P ↔ D < q + if r = 0 then 0 else 1 := by
  rw [strict_of_divmod hB hP hr]
  split_ifs with hz <;> omega

/-- A dirty high bit changes by exactly the borrow from a bounded subtraction. -/
theorem dirty_high_borrow {M D c : ℤ} (_hM : 0 < M)
    (hD : 0 ≤ D ∧ D < M) (hc : 0 ≤ c ∧ c < M) (h : Bool) :
    decide (M ≤ (D + (if h then M else 0) - c) % (2*M)) =
      xor h (decide (D < c)) := by
  cases h
  · by_cases hneg : D < c
    · have hn : (D - c) % (2*M) = D - c + 2*M := by
        rw [Int.emod_eq_add_self_emod, Int.emod_eq_of_lt] <;> omega
      simp only [Bool.false_eq_true, ite_false, add_zero, hn, Bool.false_xor]
      simp [show M ≤ D - c + 2*M by omega, hneg]
    · have hn : (D - c) % (2*M) = D - c := Int.emod_eq_of_lt (by omega) (by omega)
      simp [hn, hneg, show ¬ M ≤ D-c by omega]
  · have hn : (D + M - c) % (2*M) = D + M - c := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [ite_true, hn]
    by_cases hneg : D < c
    · simp [hneg, show ¬ M ≤ D+M-c by omega]
    · simp [hneg, show M ≤ D+M-c by omega]

/-- Two reads around a dirty borrow cancel its unknown initial value. -/
theorem dirty_flag_cancel (flag top dirty borrow : Bool) :
    xor (xor flag ((!top) && dirty)) ((!top) && xor dirty borrow) =
      xor flag ((!top) && borrow) := by
  cases flag <;> cases top <;> cases dirty <;> cases borrow <;> decide

/-- Masking the original high data bit restores the full unsigned domain. -/
theorem full_domain_mask {M D c : ℕ} (_hM : 0 < M)
    (_hD : D < M) (hc : c < M) (top : Bool) :
    decide (D + (if top then M else 0) < c) =
      ((!top) && decide (D < c)) := by
  cases top
  · simp
  · simp [show ¬ D + M < c by omega]

/-- The two classes of constant shears accumulate into the scaled difference. -/
theorem shear_identity (B D H L M dirty modulus : ℤ) :
    (L + B*(D + modulus*dirty) - M*B*H - (M+1)*L) =
      B*(D + modulus*dirty) - M*(L+B*H) := by ring

/-- Increment plus complement conjugation reverses the sign of an increment. -/
theorem complement_conjugation (modulus x increment : ℤ) :
    (modulus-1) - ((modulus-1-x) - increment) = x+increment := by ring

/-- Reduction of a concatenated word reduces the high digit and preserves its low digit. -/
theorem concatenated_mod {B K x y : ℤ} (hB : 0 < B) (hK : 0 < K)
    (hy : 0 ≤ y ∧ y < B) :
    (x*B+y) % (K*B) = (x%K)*B+y := by
  have hx0 := Int.emod_nonneg x (ne_of_gt hK)
  have hxlt := Int.emod_lt_of_pos x hK
  have hx := Int.emod_add_mul_ediv x K
  calc
    (x*B+y) % (K*B) = ((x%K)*B+y+(K*B)*(x/K)) % (K*B) := by congr 1; nlinarith
    _ = ((x%K)*B+y) % (K*B) := Int.add_mul_emod_self_left _ _ _
    _ = (x%K)*B+y := Int.emod_eq_of_lt (by nlinarith) (by nlinarith)

/-- The high-bit threshold does not depend on the lower resident remainder. -/
theorem high_threshold {B M x y : ℤ} (hB : 0 < B) (hM : 0 < M)
    (hy : 0 ≤ y ∧ y < B) :
    M*B ≤ (x*B+y) % ((2*M)*B) ↔ M ≤ x % (2*M) := by
  rw [concatenated_mod hB (by omega : 0 < 2*M) hy]
  constructor
  · intro h
    by_contra hn
    have hn' : x % (2*M) + 1 ≤ M := by omega
    nlinarith
  · intro h
    nlinarith

/-- Arithmetic statement used by the literal shear's high dirty bit. -/
theorem shear_dirty_bit {B M D c P r : ℤ} (hB : 0 < B) (hM : 0 < M)
    (hD : 0 ≤ D ∧ D < M) (hc : 0 ≤ c ∧ c < M)
    (hr : 0 ≤ r ∧ r < B) (hP : P = c*B-r) (h : Bool) :
    decide (M*B ≤ (((D+(if h then M else 0))*B-P) % ((2*M)*B))) =
      xor h (decide (D<c)) := by
  have he : (D+(if h then M else 0))*B-P =
      (D+(if h then M else 0)-c)*B+r := by rw [hP]; ring
  simp only [he, high_threshold hB hM hr]
  exact dirty_high_borrow hM hD hc h

/-- A computable natural ceiling with the remainder term retained. -/
def ceilQuot (P B : Nat) : Nat := P / B + if P % B = 0 then 0 else 1

theorem strict_ceilQuot {D P B : Nat} (hB : 0 < B) :
    D*B < P ↔ D < ceilQuot P B := by
  exact strict_ceiling hB (by simpa [Nat.mul_comm] using (Nat.div_add_mod P B).symm) (Nat.mod_lt P hB)

/-- In the standard modulus domain the ceiling fits in the d low data bits. -/
theorem ceilQuot_le_constant {N W B : Nat} (hN : 0 < N) (_hB : 0 < B)
    (hW : W < B) : ceilQuot (N*W) B ≤ N := by
  have hP : N*W < N*B := Nat.mul_lt_mul_of_pos_left hW hN
  have hdiv := Nat.div_add_mod (N*W) B
  have hq : (N*W)/B < N := by
    by_contra hn
    have hn' : N ≤ (N*W)/B := by omega
    have hm := Nat.mul_le_mul_left B hn'
    have hp : B*N = N*B := Nat.mul_comm B N
    omega
  unfold ceilQuot
  split_ifs <;> omega

#print axioms strict_ceilQuot
#print axioms ceilQuot_le_constant
#print axioms concatenated_mod
#print axioms high_threshold
#print axioms shear_dirty_bit
#print axioms strict_of_divmod
#print axioms strict_ceiling
#print axioms dirty_high_borrow
#print axioms dirty_flag_cancel
#print axioms full_domain_mask
#print axioms shear_identity
#print axioms complement_conjugation
end StreamedComparator.StreamMath






