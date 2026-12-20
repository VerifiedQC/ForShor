import ForShor.Extensions.VE2.Windowed.Accumulate
import ForShor.Extensions.VE2.FamilyDefs
import ForShor.Extensions.VE2.LoweredWindow

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.PTPMultiply

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]

omit [LowerGateClass qs] in
theorem shifted_input (r : Reg) (d n : ℕ) (x : qs.Basis) (h : d + n ≤ r.width) :
    ∀ i < n, RegEncoding.bit (gq r.qubits (d + i)) x =
      (RegEncoding.toNat r x / 2 ^ d).testBit i := by
  intro i hi
  rw [sf_bit_gq_toNat r x (d + i) (by omega), Nat.testBit_div_two_pow] <;>
    simp only [Nat.add_comm]

theorem rec0_runs (R : RunLayout) (s y c : Reg) (f : ℕ) (x : qs.Basis)
    (hw : Workspace qs s y c f x) (hy : y.width = 654) (hz : RegEncoding.toNat y x = 0)
    (ha : 301 ≤ R.data.width) (hb : 301 ≤ (R.bank.take R.n).width)
    (hd : ∀ i < 301, ∀ j < 301,
      Separated s y c f (gq R.data.qubits i) (gq R.L1 j)) :
    EncodeY.Runs qs (accumulate s y c f (gq R.data.qubits) (gq R.L1) 301 301) x
      (RegEncoding.writeNat y ((RegEncoding.toNat R.data x % 2 ^ 301) *
        (RegEncoding.toNat (R.bank.take R.n) x % 2 ^ 301)) x) := by
  have run := accumulate_runs qs s y c f (gq R.data.qubits) (gq R.L1) 301 301
    (RegEncoding.toNat R.data x) (RegEncoding.toNat (R.bank.take R.n) x) x hw hd
    (fun i hi => sf_bit_gq_toNat R.data x i (lt_of_lt_of_le hi ha))
    (fun j hj => sf_bit_gq_toNat (R.bank.take R.n) x j (lt_of_lt_of_le hj hb))
  have fits (a b : ℕ) : a % 2 ^ 301 * (b % 2 ^ 301) < 2 ^ 654 := by
    calc
      _ ≤ 2 ^ 301 * (b % 2 ^ 301) :=
        Nat.mul_le_mul_right _ (Nat.mod_lt a (Nat.two_pow_pos 301)).le
      _ < 2 ^ 301 * 2 ^ 301 :=
        Nat.mul_lt_mul_of_pos_left (Nat.mod_lt b (Nat.two_pow_pos 301)) (Nat.two_pow_pos 301)
      _ = 2 ^ (301 + 301) := (pow_add (2 : ℕ) 301 301).symm
      _ ≤ 2 ^ 654 := Nat.pow_le_pow_right (by decide) (by decide)
  rw [hz, Nat.add_zero, hy, Nat.mod_eq_of_lt (fits _ _)] at run
  exact run

omit [LowerGateClass qs] in
theorem materialize (y : Reg) (x : qs.Basis) (v : ℕ) (hy : y.width = 654)
    (hp : ∀ j < 654, gq y.qubits j = GeneralLeaf.zWire 654 j) (hv : v < 2 ^ 654) :
    ∀ j < 654, RegEncoding.bit (GeneralLeaf.zWire 654 j)
      (RegEncoding.writeNat y v x) = v.testBit j := by
  intro j hj
  rw [← hp j hj]
  exact sf_bit_gq_writeNat y v x j (by rw [hy]; exact hj) (by rw [hy]; exact hv)

#print axioms shifted_input
#print axioms rec0_runs
#print axioms materialize

end Shor.VE2.Native.PTPMultiply
