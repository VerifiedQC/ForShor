import ForShor.Extensions.VE2.SameLease
import ForShor.Extensions.VE2.Proofs.Grad

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Fused60

open Borrowed Leaf NativeBody
open scoped Classical

/- A: physical register and exact gradient sum. -/

def catalyst33 : Reg :=
  let r := Reg.interval 9073 33
  ⟨r.qubits.reverse, List.nodup_reverse.mpr r.nodup⟩

theorem catalyst33_ports :
    catalyst33.width = 33 ∧
    (∀ i < 33, W1.Lookup.qAt catalyst33 i = 9105 - i) ∧
    (∀ i < 30, place heap.bits (226 - i) = W1.Lookup.qAt catalyst33 i) := by
  have ports : ∀ i < 33, W1.Lookup.qAt catalyst33 i = 9105 - i := by
    intro i hi
    interval_cases i <;> rfl
  refine ⟨rfl, ports, ?_⟩
  intro i hi
  rw [ports i (by omega), place, if_neg (by omega), if_neg (by omega)]
  omega

-- The top three bits are spectators, even across a low-word carry.
def shiftLow30 (a k : ℕ) : ℕ :=
  (k % 2 ^ 30 + a) % 2 ^ 30 + 2 ^ 30 * (k / 2 ^ 30)

theorem catalyst33_coeff (k : ℕ) :
    Grad.sf_c 33 33 k =
      (((1 / Real.sqrt (2 ^ 33) : ℝ) : ℂ) *
        Grad.kick 33 (-((2 ^ 30 * (k / 2 ^ 30) : ℕ) : ℤ))) *
        Grad.kick 33 (-((k % 2 ^ 30 : ℕ) : ℤ)) := by
  have split : -((2 ^ 30 * (k / 2 ^ 30) : ℕ) : ℤ) + -((k % 2 ^ 30 : ℕ) : ℤ) =
      -(k : ℤ) := by
    rw [← neg_add, add_comm, ← Nat.cast_add, Nat.mod_add_div]
  rw [mul_assoc, ← Borrowed.PhaseFuse.kick_add, split, Grad.sf_c, Grad.sf_sqrt_norm,
    Grad.kick, Int.cast_neg, Int.cast_natCast, mul_neg, neg_div, Complex.ofReal_neg]

private theorem shiftLow30_inverse (a d k : ℕ) (hd : (a + d) % 2 ^ 30 = 0) :
    shiftLow30 d (shiftLow30 a k) = k := by
  have low : shiftLow30 a k % 2 ^ 30 = (k % 2 ^ 30 + a) % 2 ^ 30 := by
    rw [shiftLow30, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have high : shiftLow30 a k / 2 ^ 30 = k / 2 ^ 30 := by
    rw [shiftLow30, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.zero_add]
  rw [shiftLow30, low, high, Nat.mod_add_mod, Nat.add_assoc,
    Nat.add_mod (k % 2 ^ 30) (a + d), hd]
  simp only [Nat.add_zero, Nat.mod_mod, Nat.mod_add_div]

theorem shiftLow30_bij (a : ℕ) :
    Set.BijOn (shiftLow30 a) (↑(Finset.range (2 ^ 33)) : Set ℕ)
      (↑(Finset.range (2 ^ 33)) : Set ℕ) := by
  let d := 2 ^ 30 - a % 2 ^ 30
  have hd : (a + d) % 2 ^ 30 = 0 := by
    rw [← Nat.mod_add_mod]
    unfold d
    rw [Nat.add_sub_of_le (Nat.mod_lt a (by positivity)).le, Nat.mod_self]
  have maps : ∀ c : ℕ, Set.MapsTo (shiftLow30 c) (↑(Finset.range (2 ^ 33)) : Set ℕ)
      (↑(Finset.range (2 ^ 33)) : Set ℕ) := by
    intro c k hk
    have bound : k < 8589934592 := Finset.mem_range.mp hk
    apply Finset.mem_range.mpr
    change (k % 1073741824 + c) % 1073741824 + 1073741824 * (k / 1073741824) < 8589934592
    omega
  refine Set.InvOn.bijOn (f' := shiftLow30 d) ?_ (maps a) (maps d)
  constructor
  · intro k _
    exact shiftLow30_inverse a d k hd
  · intro k _
    exact shiftLow30_inverse d a k (by rw [Nat.add_comm d a, hd])

theorem catalyst33_sum (b : Model.qs.Basis) :
    Grad.gradState (qs := Model.qs) catalyst33 b =
      ∑ k ∈ Finset.range (2 ^ 33), Grad.sf_c 33 33 k •
        Model.qs.ket (RegEncoding.writeNat catalyst33 k b) := by
  simp only [Grad.gradState, catalyst33_ports.1, Grad.sf_c, Grad.sf_sqrt_norm]

theorem catalyst33_reindex (b : Model.qs.Basis) (a : ℕ) (target : ℤ) :
    (∑ k ∈ Finset.range (2 ^ 33),
      (Grad.kick 33 target * Grad.sf_c 33 33 (shiftLow30 a k)) •
        Model.qs.ket (RegEncoding.writeNat catalyst33 (shiftLow30 a k) b)) =
      Grad.kick 33 target • Grad.gradState (qs := Model.qs) catalyst33 b := by
  rw [catalyst33_sum, Finset.smul_sum]
  simp_rw [smul_smul]
  have hb := shiftLow30_bij a
  exact Finset.sum_nbij (shiftLow30 a) hb.mapsTo hb.injOn hb.surjOn (fun k _ => rfl)

theorem catalyst33_ne_zero (b : Model.qs.Basis) :
    Grad.gradState (qs := Model.qs) catalyst33 b ≠ 0 := by
  have readBack (k : ℕ) (hk : k < 2 ^ 33) :
      RegEncoding.toNat catalyst33 (RegEncoding.writeNat catalyst33 k b) = k := by
    apply RegEncoding.toNat_writeNat_of_lt
    change k < 2 ^ catalyst33.width
    rwa [catalyst33_ports.1]
  have amplitude : inner ℂ (Model.qs.ket (RegEncoding.writeNat catalyst33 0 b))
      (Grad.gradState (qs := Model.qs) catalyst33 b) = Grad.sf_c 33 33 0 := by
    rw [catalyst33_sum, inner_sum, Finset.sum_eq_single 0]
    · rw [inner_smul_right, Shor.ket_inner_self Model.qs, mul_one]
    · intro k hk hne
      have distinct : RegEncoding.writeNat catalyst33 0 b ≠ RegEncoding.writeNat catalyst33 k b := by
        intro he
        have eq := congrArg (RegEncoding.toNat catalyst33) he
        rw [readBack 0 (by positivity), readBack k (Finset.mem_range.mp hk)] at eq
        exact hne eq.symm
      rw [inner_smul_right, Shor.ket_inner_ne Model.qs distinct, mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by positivity))).elim
  intro hz
  rw [hz, inner_zero_right] at amplitude
  have nonzero : Grad.sf_c 33 33 0 ≠ 0 := by
    unfold Grad.sf_c
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
  exact nonzero amplitude.symm

end Shor.VE2.Native.Fused60
