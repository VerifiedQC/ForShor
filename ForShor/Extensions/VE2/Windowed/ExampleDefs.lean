import ForShor.Extensions.VE2.Windowed.ChunkResult
import ForShor.Extensions.VE2.Windowed.BorrowedJoin

namespace Shor.VE2.Native.SparseJoin.BorrowedExample

def B : List ℕ := [0, 1]

def source (_ : List ℕ) (_ : ℕ) : ℕ := 2

/-- Traversing wires [1, 0] reads the low bit first, then the sign. -/
noncomputable def T (bits : List Bool) : ℕ :=
  ChunkLaw.lookup (1 / 5) 2 1 B (fun j => bits.getD j false)

noncomputable def Q : NProg := ChunkProgram.query 1 [0] [3] [2] T

end Shor.VE2.Native.SparseJoin.BorrowedExample
