import ForShor.Extensions.VE2.ParticipantRun
import ForShor.Extensions.VE2.LayoutProvider

/-! Participant lookup arithmetic, independent of any fixed schedule or setup family. -/

namespace Shor.VE2.Native.Participant

/-- Address bit zero has weight `2^s` where `s` counts all later exponent bits. -/
theorem multiplier_eq (ws : List ℕ) (i v : ℕ) (hv : v < 2 ^ (ws.getD i 0)) :
    multiplier ws i v = 51 ^ (v * 2 ^ (ws.drop (i + 1)).sum) % ifN := by
  let s := (ws.drop (i + 1)).sum
  let bits := (Finset.range (ws.getD i 0)).filter (fun j => v.testBit j)
  have hsum : ∑ j ∈ bits, 2 ^ j = v := by
    unfold bits
    rw [Finset.sum_filter]
    refine Eq.trans ?_ (sum_two_pow_toNat_testBit (ws.getD i 0) v hv)
    apply Finset.sum_congr rfl
    intro j _
    cases v.testBit j <;> simp
  have hprod : (∏ j ∈ bits, bitPower (s + j)) ≡
      ∏ j ∈ bits, (51 ^ (2 ^ s)) ^ (2 ^ j) [MOD ifN] := by
    apply Nat.ModEq.prod
    intro j _
    rw [bitPower_eq, pow_add, pow_mul]
    exact Nat.mod_mod _ _
  rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul, Nat.mul_comm (2 ^ s) v] at hprod
  exact hprod

/-- The existing two-stage provider evaluated at the selected layout's exponent offset. -/
theorem provider_multiplier (R : RunLayout) (ws : List ℕ) (i : ℕ) (hi : i < ws.length)
    (v : ℕ) (hv : v < 2 ^ (ws.getD i 0)) :
    multiplier ws i v = LayoutNV.providerK 51 ifN
      (ws.sum - (select R ws).offset i - ws.getD i 0) v := by
  have h := (select R ws).provider_suffix i hi
  change ws.sum - (select R ws).offset i - ws.getD i 0 = (ws.drop (i + 1)).sum at h
  rw [h, multiplier_eq ws i v hv, LayoutNV.providerK, ← Nat.pow_mod,
    Nat.mul_comm v, pow_mul]

private theorem coefficients {k N : ℕ} (hN : 1 < N) (hk : k < N) (cop : Nat.Coprime k N) :
    ∃ inv < N, (k * inv) % N = 1 ∧
      (∀ u < N, (k * u) % N = 1 → u = inv) ∧
      (k + N - 1) % N = k - 1 ∧ step5Constant k N = (1 + N - inv) % N := by
  obtain ⟨inv, bound, inverse, h5⟩ := W1.Alg1W.step5Constant_ok k N hN cop
  rw [Nat.mod_eq_of_lt hN] at inverse
  refine ⟨inv, bound, inverse, ?_, ?_, ?_⟩
  · intro u hu e
    have eq : k * u ≡ k * inv [MOD N] := e.trans inverse.symm
    exact (eq.cancel_left_of_coprime cop.symm).eq_of_lt_of_lt hu bound
  · have hpos : 0 < k := Nat.pos_of_ne_zero (fun e => by simp [e] at inverse)
    rw [show k + N - 1 = k - 1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show k - 1 < N by omega)]
  · have hlt : step5Constant k N < N := by
      unfold step5Constant
      split_ifs
      · exact Nat.mod_lt _ (by omega)
      · omega
    exact (Nat.mod_eq_of_lt hlt).symm.trans h5

private theorem unpack {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    let t := x + 2 ^ n * y
    t < 2 ^ (n + n) ∧ t % 2 ^ n = x ∧ t / 2 ^ n = y ∧
      LayoutNV.ifPack n t = (x <<< n) ||| y := by
  refine ⟨W1.Lookup.jointTable_lt (T₁ := fun _ => x) (T₂ := fun _ => y) (v := 0) hx hy, ?_⟩
  simp only [LayoutNV.ifPack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ n), Nat.div_eq_of_lt hx, zero_add, and_self]

set_option exponentiation.threshold 4096 in
/-- Native step 1 is low, step 5 high. IF transport reverses the two halves. -/
theorem provider_table (ws : List ℕ) (i v : ℕ) (hv : v < 2 ^ (ws.getD i 0)) :
    let k := 51 ^ (v * 2 ^ (ws.drop (i + 1)).sum) % ifN
    multiplier ws i v = k ∧ ∃ inv < ifN, (k * inv) % ifN = 1 ∧
      (∀ u < ifN, (k * u) % ifN = 1 → u = inv) ∧
      table ws i v = k - 1 + 2 ^ 2048 * ((1 + ifN - inv) % ifN) ∧
      table ws i v < 2 ^ 4096 ∧
      table ws i v % 2 ^ 2048 = k - 1 ∧
      table ws i v / 2 ^ 2048 = (1 + ifN - inv) % ifN ∧
      LayoutNV.ifPack 2048 (table ws i v) = ((k - 1) <<< 2048) ||| ((1 + ifN - inv) % ifN) := by
  let k := 51 ^ (v * 2 ^ (ws.drop (i + 1)).sum) % ifN
  have hm : multiplier ws i v = k := multiplier_eq ws i v hv
  obtain ⟨hbase, hlt, cop⟩ := LayoutNV.fixture_unit
  have hN : 1 < ifN := hbase.trans hlt
  have hpos : 0 < ifN := lt_trans zero_lt_one hN
  have hk : k < ifN := Nat.mod_lt _ hpos
  have hc : Nat.Coprime k ifN := W1.Setup.coprime_mod (Nat.Coprime.pow_left _ cop)
  obtain ⟨inv, bound, inverse, unique, low, high⟩ := coefficients hN hk hc
  have word : table ws i v = k - 1 + 2 ^ 2048 * ((1 + ifN - inv) % ifN) := by
    simp only [table, W1.Lookup.jointTable, hm, low, high]
  have hx : k - 1 < 2 ^ 2048 := (lt_of_le_of_lt (Nat.sub_le k 1) hk).trans ifN_bits.2
  have hy : (1 + ifN - inv) % ifN < 2 ^ 2048 := (Nat.mod_lt _ hpos).trans ifN_bits.2
  refine ⟨hm, inv, bound, inverse, unique, word, ?_⟩
  rw [word]
  exact unpack hx hy

end Shor.VE2.Native.Participant
