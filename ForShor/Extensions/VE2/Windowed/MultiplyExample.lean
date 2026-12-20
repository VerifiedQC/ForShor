import ForShor.Extensions.VE2.Windowed.Materialize
import ForShor.ShorVerification.Model.Standard.LowGates

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.PTPMultiply.Example

def scratch : Reg := ⟨[0, 1, 2, 3], by decide⟩
def target : Reg := ⟨[4, 5, 6, 7], by decide⟩
def carries : Reg := ⟨[8, 9, 10], by decide⟩

-- Flag 11 starts clear. Both two-bit inputs and spectator 16 start high.
def lhsWire (i : ℕ) := 12 + i
def rhsWire (j : ℕ) := 14 + j
def input : Model.qs.Basis := fun q => decide (12 ≤ q ∧ q ≤ 16)

private theorem ready : Workspace Model.qs scratch target carries 11 input := by
  refine ⟨⟨rfl, by decide, rfl, by decide⟩, ?_, by decide, rfl, rfl, rfl⟩
  unfold EncodeY.Free
  decide

private theorem apart : ∀ i < 2, ∀ j < 2,
    Separated scratch target carries 11 (lhsWire i) (rhsWire j) := by
  intro i hi j hj
  have li : i = 0 ∨ i = 1 := by omega
  have rj : j = 0 ∨ j = 1 := by omega
  unfold Separated EncodeY.Free
  rcases li with rfl | rfl <;> rcases rj with rfl | rfl <;> decide

/-- Four enabled pairs give 1 + 2 + 2 + 4 = 9, including a carry. -/
theorem multiply_witness :
    ∃ z : Model.qs.Basis,
      EncodeY.Runs Model.qs (accumulate scratch target carries 11 lhsWire rhsWire 2 2) input z ∧
      RegEncoding.toNat target z = 3 * 3 ∧
      (∀ i < 4, RegEncoding.bit (gq target.qubits i) z = (9 : ℕ).testBit i) ∧
      Workspace Model.qs scratch target carries 11 z ∧
      RegEncoding.bit 16 z = true ∧
      ∀ q ∉ target.qubits, RegEncoding.bit q z = RegEncoding.bit q input := by
  have run := accumulate_runs Model.qs scratch target carries 11 lhsWire rhsWire
    2 2 3 3 input ready apart
    (by
      intro i hi
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> decide)
    (by
      intro j hj
      have h : j = 0 ∨ j = 1 := by omega
      rcases h with rfl | rfl <;> decide)
  have value : ((3 % 2 ^ 2) * (3 % 2 ^ 2) + RegEncoding.toNat target input) %
      2 ^ target.width = 9 := by decide
  rw [value] at run
  refine ⟨RegEncoding.writeNat target 9 input, run, ?_, ?_, ?_, ?_, ?_⟩
  · exact sf_toNat_writeNat target 9 input (by decide)
  · intro i hi
    exact sf_bit_gq_writeNat target 9 input i hi (by decide)
  · exact ⟨ready.layout, ready.free, ready.outsideCarry, rfl, rfl, rfl⟩
  · exact (sf_bit_writeNat_out target 9 input 16 (by decide)).trans rfl
  · exact fun q hq => sf_bit_writeNat_out target 9 input q hq

#print axioms multiply_witness

end Shor.VE2.Native.PTPMultiply.Example
