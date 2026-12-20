import ForShor.Extensions.VE2.Windowed.ExampleDefs

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.SparseJoin.BorrowedExample

set_option maxRecDepth 4096 in
theorem witness :
    BorrowedQuery source (1 / 5) 2 1 3 1 [B] Q ∧
    (¬ Within (fun q => q < 3) Q) ∧
    0 < ChunkLaw.lookup (1 / 5) 2 1 B (fun j => j == 1) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hp, hc, hw, _, _, _, _, run⟩ :=
      ChunkProgram.query_correct 1 [0] [3] [2] T (by decide) (by decide)
    refine ⟨by decide, hp, hc, within_mono ?_ hw, ?_⟩
    · intro q hq
      change q ∈ [1, 0, 3, 2] at hq
      simp at hq
      omega
    · intro a clean
      have ready : ∀ q ∈ ([3] : List ℕ), RegEncoding.bit q a = false := by
        intro q hq
        rw [List.mem_singleton.mp hq]
        exact clean 3 (by decide)
      obtain ⟨y, runs, word, frame⟩ := run a ready
      refine ⟨y, runs, ?_, ?_⟩
      · intro q hq
        have hout : q ∉ ([2] : List ℕ) := by
          rw [List.mem_singleton]
          omega
        exact (frame q hout).trans (clean q (by omega))
      · intro C hC j hj _
        have hB := List.mem_singleton.mp hC
        subst C
        have hzero : j = 0 := by omega
        subst j
        refine ⟨by decide, ?_⟩
        have addr : T ([1, 0].map fun q => RegEncoding.bit q a) =
            ChunkLaw.lookup (1 / 5) 2 1 B (fun i => RegEncoding.bit (GeneralLeaf.zWire 2 i) a) := by
          simp only [T, ChunkLaw.lookup, B, List.map_cons, List.map_nil] <;> rfl
        have bit := word 0 (by decide)
        change RegEncoding.bit 2 y = (RegEncoding.bit 2 a ^^
          (T ([1, 0].map fun q => RegEncoding.bit q a)).testBit 0) at bit
        rw [clean 2 (by decide), Bool.false_xor, addr] at bit
        exact bit
  · intro bound
    have used : NOp.and 1 0 3 true true ∈ Q :=
      List.Mem.tail (NOp.x 1) (List.Mem.tail (NOp.x 0) (List.Mem.head _))
    exact (Nat.lt_irrefl 3) (bound _ used 3 (by decide))
  · -- The sign weight is −2, so the scaled fractional part is 6/5.
    have sign : Leaf.encC (1 / 5) 2 1 1 = 1 := by decide +kernel
    simp [ChunkLaw.lookup, B, sign] <;> decide +kernel

#print axioms witness

end Shor.VE2.Native.SparseJoin.BorrowedExample
