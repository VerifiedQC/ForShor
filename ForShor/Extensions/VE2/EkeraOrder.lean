import ForShor.Extensions.VE2.LayoutSeed
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! Ekerå's 2047 + 2049 split at selected31. Only `g = 51` and `N = ifN`
from PUBLIC_RSA_INSTANCE.json are needed. The Jacobi character separates 3
from every power of 51, so the order is a proper divisor of φ(N). -/
namespace Shor.VE2.Native.LayoutNV

private theorem half_order {a N : ℕ} (hN : 1 < N) (ha : Nat.Coprime a N) (h3 : Nat.Coprime 3 N)
    (ja : jacobiSym a N = 1) (j3 : jacobiSym 3 N = -1) : 2 * ord a N ha < N := by
  have : NeZero N := ⟨by omega⟩
  let u := ZMod.unitOfCoprime a ha
  let v := ZMod.unitOfCoprime 3 h3
  have proper : orderOf u ≠ Fintype.card (ZMod N)ˣ := by
    intro he
    rw [← Nat.card_eq_fintype_card, ← Nat.card_zpowers, Subgroup.card_eq_iff_eq_top] at he
    have hv : v ∈ Submonoid.powers u := by rw [mem_powers_iff_mem_zpowers, he]; exact Subgroup.mem_top _
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff v u).mp hv
    have heq : (a : ℤ) ^ k ≡ 3 [ZMOD (N : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff ..).mp
      simpa [u, v, ZMod.coe_unitOfCoprime] using congrArg (fun x : (ZMod N)ˣ => (x : ZMod N)) hk
    have hj := jacobiSym.mod_left' (a₁ := (a : ℤ) ^ k) (a₂ := 3) (b := N) heq
    rw [jacobiSym.pow_left, ja, one_pow, j3] at hj
    norm_num at hj
  have hlt : orderOf u < Fintype.card (ZMod N)ˣ := lt_of_le_of_ne orderOf_le_card_univ proper
  have hd : 2 * orderOf u ≤ Fintype.card (ZMod N)ˣ := by
    obtain ⟨k, hk⟩ := (orderOf_dvd_card : orderOf u ∣ Fintype.card (ZMod N)ˣ)
    rw [hk] at hlt ⊢
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  rw [ZMod.card_units_eq_totient] at hd
  exact hd.trans_lt (Nat.totient_lt N hN)

set_option maxRecDepth 100000 in
theorem fixture_order_lt : ord fixture.a fixture.N fixture.coprime < 2 ^ 2047 := by
  have odd : Odd ifN := Nat.odd_iff.mpr (by decide +kernel)
  have h51 : jacobiSym 51 ifN = 1 := by
    rw [jacobiSym.mod_right _ odd, show ifN % (4 * (51 : ℤ).natAbs) = 173 by decide +kernel]
    norm_num
  have h3 : jacobiSym 3 ifN = -1 := by
    rw [jacobiSym.mod_right _ odd, show ifN % (4 * (3 : ℤ).natAbs) = 5 by decide +kernel]
    norm_num
  have h := (half_order (a := 51) (N := ifN) (by decide +kernel) fixture.coprime
    (by decide +kernel) h51 h3).trans ifN_bits.2
  rw [pow_succ' 2 2047] at h
  exact lt_of_mul_lt_mul_left h (by decide)

end Shor.VE2.Native.LayoutNV

#print axioms Shor.VE2.Native.LayoutNV.fixture_order_lt
