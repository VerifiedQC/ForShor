import ForShor.Extensions.VE2.LayoutProviderData
import ForShor.Extensions.VE2.NativeSlots
import ForShor.ShorVerification.Implementation.Shor.Proofs.NaiveShor.OrderFindingAnalysis
import Mathlib.Algebra.BigOperators.ModEq

/-! C1. Compare the actual joint lookup against IF CoefficientProvider for
    every in-domain address, without evaluating RSA-sized exponentials.
    The physical operands agree by name; the two integer packing orders differ. -/
namespace Shor.VE2.Native.LayoutNV

/-- `rsa_coefficients...py:26–30,43`: pow(pow(g, 1 << offset, N), v, N). -/
def providerK (g N offset v : ℕ) := ((g ^ (2 ^ offset) % N) ^ v) % N

private theorem binary_power {g N o w v : ℕ} {k : ℕ → ℕ}
    (hk : ∀ j < w, k j = g ^ (2 ^ (o + j)) % N) (hv : v < 2 ^ w) :
    (∏ j ∈ (Finset.range w).filter (fun j => v.testBit j), k j) % N = providerK g N o v := by
  let bits := (Finset.range w).filter (fun j => v.testBit j)
  have hsum : ∑ j ∈ bits, 2 ^ j = v := by
    unfold bits
    rw [Finset.sum_filter]
    refine Eq.trans ?_ (sum_two_pow_toNat_testBit w v hv)
    apply Finset.sum_congr rfl
    intro j _
    cases v.testBit j <;> simp
  have eq : (∏ j ∈ bits, k j) ≡ ∏ j ∈ bits, (g ^ (2 ^ o)) ^ (2 ^ j) [MOD N] := by
    apply Nat.ModEq.prod
    intro j hj
    rw [hk j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1), pow_add, pow_mul]
    exact Nat.mod_mod _ _
  unfold providerK
  rw [Finset.prod_pow_eq_pow_sum, hsum] at eq
  exact eq.trans ((show g ^ (2 ^ o) % N ≡ g ^ (2 ^ o) [MOD N] from Nat.mod_mod _ _).pow v).symm

def descriptor (i : ℕ) := providerRows.getD i (0, 0, 0)

set_option maxRecDepth 10000 in
private theorem descriptor_check : providerRows.length = 157 ∧
    ∀ i : Fin 157, (descriptor i).2 = (Slots.width i, 4096 - Slots.offset i - Slots.width i) := by
  decide +kernel

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}

theorem provider_index (f : R.ForInstance S fixture) (hi : i < R.sched.length) :
    i < providerRows.length ∧ (descriptor i).2 = ((S i).w.A.width, providerOffset i) := by
  have hs := f.linked.shape
  have hn : R.sched.length = 157 := by rw [hs.sched]; simp [sched31]
  have hn' : R.sched.sum = 4096 := by rw [hs.sched]; simp [sched31]
  refine ⟨by rw [descriptor_check.1, ← hn]; exact hi, ?_⟩
  rw [descriptor_check.2 ⟨i, hi.trans_eq hn⟩, ← (f.linked.window i hi).width, providerOffset,
    ← hs.sched, hn', ← RunLayout.offset, Slots.offset_at hs hi.le, Slots.width_at hs hi]

theorem provider_multiplier (f : R.ForInstance S fixture) (hi : i < R.sched.length)
    {v : ℕ} (hv : v < 2 ^ (descriptor i).2.1) :
    (S i).w.K v = providerK 51 ifN (descriptor i).2.2 v := by
  have w := f.linked.window i hi
  rw [(provider_index f hi).2] at hv ⊢
  unfold W1.Setup.K
  rw [← w.modulus, f.linked.shape.N]
  apply binary_power _ hv
  intro j hj
  rw [f.powers i hi j (by rwa [w.width]), RunLayout.offset, f.linked.shape.sched]
  rfl

/-- One canonical inverse, exactly IF's `pow(value, -1, N)` contract. -/
private theorem coefficients (w : W1.Setup η) (v : ℕ) :
    ∃ inv < w.env.N, (w.K v * inv) % w.env.N = 1 ∧
      w.T₁ v = w.K v - 1 ∧ w.T₂ v = (1 + w.env.N - inv) % w.env.N := by
  obtain ⟨inv, bound, inverse, h5⟩ := W1.Alg1W.step5Constant_ok _ _ w.env.modulus_gt_one (w.K_coprime v)
  rw [Nat.mod_eq_of_lt w.env.modulus_gt_one] at inverse
  have hpos : 0 < w.K v := Nat.pos_of_ne_zero (fun e => by simp [e] at inverse)
  have hlt : w.K v < w.env.N := Nat.mod_lt _ w.N_pos
  refine ⟨inv, bound, inverse, ?_, ?_⟩
  · rw [W1.Setup.T₁, show w.K v + w.env.N - 1 = w.K v - 1 + w.env.N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact (Nat.mod_eq_of_lt (w.T₂_lt v)).symm.trans h5

/-- Convert the Lean L1-low, L5-high joint register to IF's big-endian word. -/
def ifPack (n t : ℕ) := ((t % 2 ^ n) <<< n) ||| (t / 2 ^ n)

private theorem halves {n x y : ℕ} (hx : x < 2 ^ n) :
    let t := x + 2 ^ n * y
    t % 2 ^ n = x ∧ t / 2 ^ n = y ∧ ifPack n t = (x <<< n) ||| y := by
  simp only [ifPack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ n), Nat.div_eq_of_lt hx, zero_add, and_self]

/-- The loaded multipliers and both named coefficients, including the exact
    transport packing of `joint_lookup...py:34–39`. No raw-word equality is
    asserted across opposite endian conventions. -/
theorem provider_table (f : R.ForInstance S fixture) (hi : i < R.sched.length)
    (v : ℕ) (hv : v < 2 ^ (descriptor i).2.1) :
    let k := providerK 51 ifN (descriptor i).2.2 v
    (S i).w.K v = k ∧ ∃ inv < ifN, (k * inv) % ifN = 1 ∧
      (∀ u < ifN, (k * u) % ifN = 1 → u = inv) ∧
      R.T i v % 2 ^ 2048 = k - 1 ∧ R.T i v / 2 ^ 2048 = (1 + ifN - inv) % ifN ∧
      ifPack 2048 (R.T i v) = ((k - 1) <<< 2048) ||| ((1 + ifN - inv) % ifN) := by
  have w := f.linked.window i hi
  have hn : (S i).w.env.N = ifN := w.modulus.symm.trans f.linked.shape.N
  have hw : (S i).w.L1.width = 2048 := (S i).w.L1_width.trans (by
    rw [regSize, ← w.data, f.linked.shape.data])
  have low := (S i).w.T₁_lt v
  have cop := (S i).w.K_coprime v
  obtain ⟨inv, bound, inverse, a1, a5⟩ := coefficients (S i).w v
  rw [hn] at low cop bound inverse a5
  refine ⟨provider_multiplier f hi hv, ?_⟩
  rw [← provider_multiplier f hi hv]
  refine ⟨inv, bound, inverse, ?_, ?_⟩
  · intro u hu e
    have eq : (S i).w.K v * u ≡ (S i).w.K v * inv [MOD ifN] := e.trans inverse.symm
    exact (eq.cancel_left_of_coprime cop.symm).eq_of_lt_of_lt hu bound
  · rw [w.table, W1.Setup.Tj, W1.Lookup.jointTable, hw, ← a1, ← a5]
    exact halves (low.trans ifN_bits.2)

private theorem last_window {inst : ShorOrderFindingInstance} (f : R.ForInstance S inst) :
    (S 156).w.k 0 = inst.a ∧ (S 156).w.K 1 = inst.a ∧
    R.T 156 1 % 2 ^ 2048 = inst.a - 1 := by
  have h := f.linked.shape
  have hi : 156 < R.sched.length := by rw [h.sched]; simp [sched31]
  have w := f.linked.window 156 hi
  have origin : R.sched.sum - R.offset 156 - R.sched.getD 156 0 = 0 := by
    rw [Slots.offset_at h hi.le, Slots.width_at h hi, h.sched]
    decide +kernel
  have bit (j : ℕ) (hj : j < (S 156).w.A.width) :
      (S 156).w.k j = inst.a ^ (2 ^ (0 + j)) % inst.N := by
    rw [f.powers _ hi j (by rwa [w.width]), origin]
  have hw := (S 156).w.A_pos
  have hk : (S 156).w.K 1 = inst.a := by
    unfold W1.Setup.K
    rw [← w.modulus, f.modulus, binary_power bit (Nat.one_lt_two_pow hw.ne')]
    simp [providerK, Nat.mod_eq_of_lt inst.range.2]
  refine ⟨by rw [bit 0 hw]; simp [Nat.mod_eq_of_lt inst.range.2], hk, ?_⟩
  have hw1 : (S 156).w.L1.width = 2048 := (S 156).w.L1_width.trans (by rw [regSize, ← w.data, h.data])
  have low := (S 156).w.T₁_lt 1
  rw [← w.modulus, h.N] at low
  obtain ⟨_, _, _, a1, _⟩ := coefficients (S 156).w 1
  rw [w.table, W1.Setup.Tj, W1.Lookup.jointTable, hw1, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (low.trans ifN_bits.2), a1, hk]

theorem final_multiplier (f : R.ForInstance S fixture) :
    descriptor 156 = (7337, 26, 0) ∧ (S 156).w.k 0 = 51 ∧ (S 156).w.K 1 = 51 ∧
    R.T 156 1 % 2 ^ 2048 = 50 := ⟨by decide +kernel, last_window f⟩

/-- Even replacing the whole setup family cannot make a base-two provider
    consistent with the very same table: the final low word would be 1. -/
theorem reject_base_two (f : R.ForInstance S fixture) {δ : ℝ} (T : ℕ → Setup δ)
    (inst : ShorOrderFindingInstance) (ha : inst.a = 2) : ¬ R.ForInstance T inst := by
  intro old
  have e := (last_window old).2.2
  rw [(final_multiplier f).2.2.2, ha] at e
  contradiction

#print axioms provider_index
#print axioms provider_multiplier
#print axioms provider_table
#print axioms final_multiplier
#print axioms reject_base_two
end Shor.VE2.Native.LayoutNV
