import ForShor.Extensions.VE2.Windowed.BorrowedQuery

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.SparseJoin

open GeneralLeaf

theorem borrowed_sparse_realized (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A n δ : ℕ)
    (chunks : List (List ℕ)) (Q : NProg)
    (partition : chunks.flatten.Perm (List.range wz)) (fits : δ ≤ A)
    (hq : BorrowedQuery source τ wz A n δ chunks Q) :
    let H := joined source τ wz A n chunks Q
    let cols := ChunkLaw.columns τ wz A chunks (fun _ => false)
    let counts := Leaf.HeapProfile.census (cols.map List.length) 0
    GeneralLeaf.Realized τ wz A H ∧ H.next = n + A + counts.2 ∧
      H.prog.tcost = Q.tcost + 4 * counts.1 ∧
      (NProg.adj H.prog).tcost = (NProg.adj Q).tcost ∧
      H.prog.numMeas = Q.numMeas ∧
      (NProg.adj H.prog).numMeas = counts.1 + (NProg.adj Q).numMeas := by
  intro H cols counts
  let zero : Model.qs.Basis := fun _ => false
  obtain ⟨x, _, clean, live⟩ := hq.run zero (fun _ _ => rfl)
  obtain ⟨_, good, len, ports, _, _, _, _, frontier, _, t, rev, meas, erase⟩ :=
    Wired.sparse_native (qs := Model.qs) source τ wz A n chunks partition
      (fun _ => false) x clean live
  -- Only the query's support needs the extra space. Its output is clean from n.
  have room : n + δ ≤ (Wired.compileSparse source τ wz A n chunks).next := calc
    n + δ ≤ n + A := Nat.add_le_add (Nat.le_refl n) fits
    _ ≤ n + A + counts.2 := Nat.le_add_right _ _
    _ = _ := frontier.symm
  refine ⟨?_, frontier, ?_, ?_, ?_, ?_⟩
  · refine ⟨le_trans hq.mono good.mono, ⟨len, ports.1, fun q h => (ports.2 q h).2⟩,
      fun q h => le_trans hq.mono (ports.2 q h).1, pure_append hq.pure good.pure, ?_,
      within_append (within_mono (fun _ h => lt_of_lt_of_le h room) hq.bound) good.bound, ?_⟩
    · intro o ho
      change o ∈ Q ++ (Wired.compileSparse source τ wz A n chunks).prog at ho
      rcases List.mem_append.mp ho with left | right
      · exact hq.cl o left
      · exact good.cl o right
    · intro a ha
      obtain ⟨mid, run, hm, values⟩ := hq.run a ha
      let z := fun j => RegEncoding.bit (zWire wz j) a
      obtain ⟨y, heap, _, _, _, _, value, _⟩ :=
        Wired.sparse_native (qs := Model.qs) source τ wz A n chunks partition z mid hm values
      exact ⟨y, EncodeY.Runs.append run heap.run, value⟩
  · dsimp only [H, joined]
    rw [NProg.tcost_append, t]
  · dsimp only [H, joined]
    rw [adj_append, NProg.tcost_append, rev, Nat.zero_add]
  · dsimp only [H, joined]
    rw [NProg.numMeas_append, meas, Nat.add_zero]
  · dsimp only [H, joined]
    rw [adj_append, NProg.numMeas_append, erase]

end Shor.VE2.Native.SparseJoin
