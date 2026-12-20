import ForShor.Extensions.VE2.Windowed.ChunkResult

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.ChunkProgram

#print axioms Shor.VE2.Native.ChunkProgram.requery_cancel
#print axioms gateAnd
#print axioms gateUndo

-- Address [true, false] selects the nonzero mask on output wire 4.
theorem requery_nonzero :
    let x : Model.qs.Basis := fun q => decide (q = 0)
    let T : List Bool → ℕ := fun a => if a = [true, false] then 1 else 0
    ([0, 1, 2, 3, 4] : List ℕ).Nodup ∧
    T ([0, 1].map fun q => RegEncoding.bit q x) = 1 ∧
    RegEncoding.bit 4 x = false ∧
    EncodeY.Runs Model.qs
      (query 0 [1] [2] [4] T ++ query 0 [1] [3] [4] T) x x := by
  intro x T
  have clean : ∀ i ∈ [2], RegEncoding.bit i x = false := by
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  have fresh : ∀ i ∈ [3], RegEncoding.bit i x = false := by
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  exact ⟨by decide, rfl, rfl, requery_cancel 0 [1] [2] [3] [4] T
    (by decide) (by decide) (by decide) (by decide) x clean fresh⟩

#print axioms requery_nonzero

end Shor.VE2.Native.ChunkProgram
