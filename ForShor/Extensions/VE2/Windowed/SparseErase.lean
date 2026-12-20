import ForShor.Extensions.VE2.Windowed.MeasuredErase

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.SparseJoin

open GeneralLeaf
noncomputable section

/-- U may borrow released heap wires up to H.next. Its two costs are
independent of those of Q and of the syntactic adjoint of Q. -/
theorem measured_sparse_erase (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A n : ℕ)
    (chunks : List (List ℕ)) (Q U : NProg) (w : ℕ) (hw : 77 ≤ w) (hA : w + 40 ≤ A)
    (partition : chunks.flatten.Perm (List.range wz))
    (hq : Query source τ wz A n chunks Q) (hp : U.Pure)
    (bound : Within (fun q => q < (joined source τ wz A n chunks Q).next) U)
    (trip : ∀ (t : Model.qs.Basis) (x z : ℕ → Bool),
      Live w wz (joined source τ wz A n chunks Q) x z t →
      EncodeY.Runs Model.qs (Q ++ U) t t) :
    let H := joined source τ wz A n chunks Q
    let G := (Wired.compileSparse source τ wz A n chunks).prog
    let p := eraseProgram w A H G U
    let cols := ChunkLaw.columns τ wz A chunks (fun _ => false)
    let counts := Leaf.HeapProfile.census (cols.map List.length) 0
    H.next = n + A + counts.2 ∧
      Within (fun q => q < n + A + counts.2 + w + 64) p ∧
      p.tcost = Q.tcost + 4 * counts.1 + 122 * (w + 1) + U.tcost ∧
      p.numMeas = Q.numMeas + 30 * (w + 1) + counts.1 + U.numMeas ∧
      MeasuredOn τ w wz A H p := by
  intro H G p cols counts
  obtain ⟨hr, frontier, t, rev, meas, erase⟩ :=
    sparse_realized source τ wz A n chunks Q partition hq
  change H.next = n + A + counts.2 at frontier
  change H.prog.tcost = Q.tcost + 4 * counts.1 at t
  change (NProg.adj H.prog).tcost = (NProg.adj Q).tcost at rev
  change H.prog.numMeas = Q.numMeas at meas
  change (NProg.adj H.prog).numMeas = counts.1 + (NProg.adj Q).numMeas at erase
  obtain ⟨foot, cost, records⟩ := program_ledger w A H τ wz hw hA hr
  let P : NProg := H.prog ++ body w A H ++ NProg.adj G
  have splitProg : H.prog = Q ++ G := rfl
  have old : program w A H = P ++ NProg.adj Q := by
    have suffix : NProg.adj H.prog = NProg.adj G ++ NProg.adj Q := by
      rw [splitProg, adj_append]
    rw [program, suffix, ← List.append_assoc]
    <;> rfl
  rw [old, catStart, frontier] at foot
  rw [old, NProg.tcost_append, t, rev] at cost
  rw [old, NProg.numMeas_append, meas, erase,
    ← Nat.add_assoc _ counts.1 (NProg.adj Q).numMeas] at records
  refine ⟨frontier, ?_, ?_, ?_, measured_erase τ w wz A H Q G U hw hA hr splitProg hp trip⟩
  · change Within (fun q => q < n + A + counts.2 + w + 64) (P ++ U)
    refine within_append (fun o ho => foot o (List.mem_append.mpr (.inl ho))) ?_
    intro o ho q hq'
    have h : q < H.next := bound o ho q hq'
    rw [frontier] at h
    omega
  · change NProg.tcost (P ++ U) = _
    rw [NProg.tcost_append, Nat.add_right_cancel cost]
  · change NProg.numMeas (P ++ U) = _
    rw [NProg.numMeas_append, Nat.add_right_cancel records]

#print axioms measured_sparse_erase

end
end Shor.VE2.Native.SparseJoin
