import ForShor.Extensions.VE2.SameLease

open Shor Shor.W1 Shor.VE2 Shor.VE2.Native Fused60 NativeBody

-- An actual basis input with both sign bits, low catalyst bit and a spectator set.
private def liveLabel : Model.qs.Basis := fun q =>
  decide (q = 0 ∨ q = 8996 ∨ q = 9105 ∨ q = 9137)

theorem liveDomain :
    (∀ i < 77, RegEncoding.bit (8996 + (76 - i)) liveLabel = decide (i = 76)) ∧
    (∀ j < 77, RegEncoding.bit (76 - j) liveLabel = decide (j = 76)) ∧
    (∀ r, 77 ≤ r → r < 8996 → RegEncoding.bit r liveLabel = false) ∧
    RegEncoding.bit 9106 liveLabel = false ∧
    (∀ d < 30, RegEncoding.bit (9107 + d) liveLabel = false) ∧
    Low (place heap.bits) liveLabel 1 ∧ RegEncoding.bit 9137 liveLabel = true := by
  have live (q : ℕ) : RegEncoding.bit q liveLabel =
      decide (q = 0 ∨ q = 8996 ∨ q = 9105 ∨ q = 9137) := rfl
  refine ⟨?_, ?_, ?_, rfl, ?_, ⟨by decide, ?_⟩, rfl⟩
  · intro i hi
    rw [live, decide_eq_decide]
    omega
  · intro i hi
    rw [live, decide_eq_decide]
    omega
  · intro r lo hi
    rw [live]
    exact decide_eq_false (by omega)
  · intro d hd
    rw [live]
    exact decide_eq_false (by omega)
  · intro d hd
    rw [place, if_neg (by omega : ¬226-d < 77), if_neg (by omega : ¬226-d < 194), live]
    cases d with
    | zero => rfl
    | succ d =>
      rw [show (1 : ℕ).testBit (d + 1) = false by
        change (Nat.bit true 0).testBit (d + 1) = false
        rw [Nat.testBit_bit_succ, Nat.zero_testBit]]
      exact decide_eq_false (by omega)
