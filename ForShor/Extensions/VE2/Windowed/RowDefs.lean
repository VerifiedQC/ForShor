import ForShor.Extensions.VE2.D4Operands
import ForShor.Extensions.VE2.LoweredRunT
import ForShor.Extensions.VE2.LeafRecords
import ForShor.Extensions.VE2.Windowed.Materialize
import ForShor.Extensions.VE2.Windowed.GatherLive
import Mathlib.Tactic.IrreducibleDef

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic
noncomputable section

def work (R : RunLayout) : Wires := fun j => R.work.qubits.getD j 0
def dcR (R : RunLayout) : Wires := fun j => R.dcQ.getD j 0

def padded (v j : ℕ) : Bool := if j < 72 then v.testBit (1848 + j) else false

-- Sealed: the kernel ignores `[local irreducible]`, and any check such as `catStart 77 heap56 + k`
-- against a numeral made it evaluate the compiled rec56 heap (~25 s and several GB per hit).
-- Use `heap56_def` to unfold.
irreducible_def heap56 : Wired.Heap := GeneralLeaf.direct Leaf.rec56.τ 77 117

structure Placement (R : RunLayout) (b : Model.qs.Basis) : Prop where
  outside : ∀ j < 72, catStart 77 heap56 + 64 ≤ work R (1848 + j) ∧
    catStart 77 heap56 + 64 ≤ dcR R (1848 + j)
  low : ∀ q < catStart 77 heap56, RegEncoding.bit q b = false
  high : ∀ q, catStart 77 heap56 + 33 ≤ q → q < catStart 77 heap56 + 64 →
    RegEncoding.bit q b = false

end
end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic
