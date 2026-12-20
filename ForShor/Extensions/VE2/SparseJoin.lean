import ForShor.Extensions.VE2.GeneralLeaf
import ForShor.Extensions.VE2.SparseNative

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.SparseJoin

open GeneralLeaf
noncomputable section

variable (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A n : ℕ)
  (chunks : List (List ℕ)) (query : NProg)

/-- Forward query obligation only. The address is read before running the query. -/
structure Query : Prop where
  mono : wz ≤ n
  pure : query.Pure
  cl : ∀ o ∈ query, sf_Cl o
  bound : Within (fun q => q < n) query
  run : ∀ a : Model.qs.Basis, Wired.Clean wz a → ∃ x,
    EncodeY.Runs Model.qs query a x ∧ Wired.Clean n x ∧
      ∀ B ∈ chunks, ∀ j < A, ChunkLaw.possible τ wz A B j →
        source B j < n ∧ RegEncoding.bit (source B j) x =
          (ChunkLaw.lookup τ wz A B (fun i => RegEncoding.bit (zWire wz i) a)).testBit j

def joined : Wired.Heap :=
  let r := Wired.compileSparse source τ wz A n chunks
  { r with prog := query ++ r.prog }

theorem sparse_realized (partition : chunks.flatten.Perm (List.range wz))
    (hq : Query source τ wz A n chunks query) :
    let H := joined source τ wz A n chunks query
    let cols := ChunkLaw.columns τ wz A chunks (fun _ => false)
    let counts := Leaf.HeapProfile.census (cols.map List.length) 0
    Realized τ wz A H ∧ H.next = n + A + counts.2 ∧
      H.prog.tcost = query.tcost + 4 * counts.1 ∧
      (NProg.adj H.prog).tcost = (NProg.adj query).tcost ∧
      H.prog.numMeas = query.numMeas ∧
      (NProg.adj H.prog).numMeas = counts.1 + (NProg.adj query).numMeas := by
  intro H cols counts
  -- A single clean input suffices for the fixed word's ports, frontier and costs.
  let zero : Model.qs.Basis := fun _ => false
  obtain ⟨x, _, clean, live⟩ := hq.run zero (fun _ _ => rfl)
  obtain ⟨_, good, len, ports, _, _, _, _, frontier, _, t, rev, meas, erase⟩ :=
    Wired.sparse_native (qs := Model.qs) source τ wz A n chunks partition
      (fun _ => false) x clean live
  refine ⟨?_, frontier, ?_, ?_, ?_, ?_⟩
  · refine ⟨le_trans hq.mono good.mono, ⟨len, ports.1, fun q h => (ports.2 q h).2⟩,
      fun q h => le_trans hq.mono (ports.2 q h).1, pure_append hq.pure good.pure, ?_,
      within_append (within_mono (fun _ h => lt_of_lt_of_le h good.mono) hq.bound) good.bound, ?_⟩
    · intro o ho
      change o ∈ query ++ (Wired.compileSparse source τ wz A n chunks).prog at ho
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

theorem measured_sparse (w : ℕ) (hw : 77 ≤ w) (hA : w + 40 ≤ A)
    (partition : chunks.flatten.Perm (List.range wz))
    (hq : Query source τ wz A n chunks query) :
    let H := joined source τ wz A n chunks query
    let p := program w A H
    let cols := ChunkLaw.columns τ wz A chunks (fun _ => false)
    let counts := Leaf.HeapProfile.census (cols.map List.length) 0
    let m := query.numMeas + 30 * (w + 1) + (counts.1 + (NProg.adj query).numMeas)
    Within (fun q => q < n + A + counts.2 + w + 64) p ∧
      p.tcost = query.tcost + 4 * counts.1 + 122 * (w + 1) + (NProg.adj query).tcost ∧
      p.numMeas = m ∧ Measured τ w wz A 32 H m := by
  intro H p cols counts m
  obtain ⟨realized, frontier, t, rev, meas, erase⟩ :=
    sparse_realized source τ wz A n chunks query partition hq
  obtain ⟨bound, cost, records, measured⟩ := measured_realized τ w wz A H hw hA realized
  change H.next = n + A + counts.2 at frontier
  change H.prog.tcost = query.tcost + 4 * counts.1 at t
  change (NProg.adj H.prog).tcost = (NProg.adj query).tcost at rev
  change H.prog.numMeas = query.numMeas at meas
  change (NProg.adj H.prog).numMeas = counts.1 + (NProg.adj query).numMeas at erase
  rw [catStart, frontier] at bound
  rw [t, rev] at cost
  rw [meas, erase] at records
  have hm : p.numMeas = m := records
  exact ⟨bound, cost, hm, (congrArg (Measured τ w wz A 32 H) hm).mp measured⟩

theorem nonvacuous :
    let src := fun (_ : List ℕ) (_ : ℕ) => 0
    let cs : List (List ℕ) := [[0]]
    let H := joined src 0 1 117 1 cs []
    cs.flatten.Perm (List.range 1) ∧ Query src 0 1 117 1 cs [] ∧
      Live 77 1 H (fun _ => false) (fun _ => false) (fun _ => false) ∧
      Measured 0 77 1 117 32 H (program 77 117 H).numMeas := by
  intro src cs H
  have partition : cs.flatten.Perm (List.range 1) := List.Perm.refl _
  have hq : Query src 0 1 117 1 cs [] := by
    refine ⟨le_rfl, pure_nil, by simp, within_nil _, ?_⟩
    intro a ha
    refine ⟨a, (Wired.idle (qs := Model.qs) ha).run, ha, ?_⟩
    intro B hB j _ hp
    change B ∈ [[0]] at hB
    obtain rfl := List.mem_singleton.mp hB
    obtain ⟨u, hu⟩ := hp
    have zero : ChunkLaw.lookup 0 1 117 [0] u = 0 := by
      simp [ChunkLaw.lookup, Leaf.encC, Int.fract]
    rw [zero, Nat.zero_testBit] at hu
    contradiction
  have live : Live 77 1 H (fun _ => false) (fun _ => false) (fun _ => false) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨_, _, hm, measured⟩ :=
    measured_sparse src 0 1 117 1 cs [] 77 le_rfl (by decide) partition hq
  exact ⟨partition, hq, live, (congrArg (Measured 0 77 1 117 32 H) hm).mpr measured⟩

end
end Shor.VE2.Native.SparseJoin
