import ForShor.Extensions.VE2.Windowed.ExactPrefixDefs

namespace Shor.VE2.Native.Installed
open Shor W1

variable {P : Installed} {R : RunLayout} {i j : ℕ}

theorem exactSeed_support (R : RunLayout) (x : Record) (hx : x.length ≠ 0) :
    exactSeed R x = 0 := by
  have hne : x ≠ [] := fun e => hx (by simp [e])
  have hz : tvInput R x = 0 := by simp [tvInput, MState.init, hne]
  unfold exactSeed
  rw [Words.prep_measured, hz, MGate.lowGate_evalL_zero_state]

theorem exactPrefix_zero (P : Installed) (R : RunLayout) :
    P.ExactPrefixSim R 0 := by
  unfold ExactPrefixSim exactLowPrefix exactRefPrefix
  rw [pulseFold_zero, pulseFold_zero]
  exact ⟨fun _ => 1, Sim.init (exactSeed_support R), FiberNorm.init 0⟩

theorem exactComponent_zero (h : P.ExactPrefixSim R i) :
    P.ExactComponentSim R i 0 := by
  have start (w : NWindow) (Ψ : MState Model.qs) :
      componentEntry w 0 Ψ = w.pre.toX.eval Ψ := by
    change (MLowGateX.unitary LowGate.id).eval (w.pre.toX.eval Ψ) = w.pre.toX.eval Ψ
    exact funext fun r => LowerGateClass.evalL_id (w.pre.toX.eval Ψ r)
  have emptyMask : P.componentMask R i 0 = P.prefixMask R i := by
    simp [componentMask]
  unfold ExactComponentSim exactRawAt exactRefAt
  rw [emptyMask, start, start]
  exact NormalizedSim.hadamards h ((R.A (R.sched.getD i 0)).qubits ++ R.work.qubits)

theorem exactComponent_cut {p : NProg} {g : LowGate} (hc : CutAt P R i j p g)
    (t : CutTerms p g (exactRefAt R i j)) (h : P.ExactComponentSim R i j) :
    P.ExactComponentSim R i (j + 1) := by
  have low : (P.window (P.retime R) i).comps[j]? = some (.native p R.iface) := by
    cases hc <;> rfl
  have privateBit : (j == 1 || j == 4 || j == 9) = true := by
    cases hc <;> rfl
  obtain ⟨amp, sim, norm⟩ := h
  obtain ⟨_, _, _, site⟩ := (installed_cut hc sim t).2.1
  unfold ExactComponentSim exactRawAt exactRefAt
  rw [componentMask_succ low, privateBit, componentEntry_succ low, componentEntry_succ site]
  exact NormalizedSim.cut ⟨amp, sim, norm⟩ t

theorem exactComponent_succ (cuts : P.ExactCuts R i) (shared : P.ExactShared R i)
    (hj : j < 11) (h : P.ExactComponentSim R i j) :
    P.ExactComponentSim R i (j + 1) := by
  rcases component_cases P R i hj with ⟨p, g, hc⟩ | ⟨bit, p, q, a, b, low, ref⟩
  · exact exactComponent_cut hc (cuts hc) h
  · unfold ExactComponentSim exactRawAt exactRefAt
    rw [componentMask_succ low, bit, componentEntry_succ low, componentEntry_succ ref]
    exact shared low ref h

theorem exactComponent_body (h : P.ExactComponentSim R i 11) :
    let w := P.window (P.retime R) i
    NormalizedSim (P.componentMask R i w.comps.length)
      (w.bodyX.eval (P.exactLowPrefix R i)) ((R.window i).bodyX.eval (exactRefPrefix R i)) := by
  have finish (w : NWindow) (Ψ : MState Model.qs) :
      w.bodyX.eval Ψ = w.post.toX.eval (componentEntry w w.comps.length Ψ) := by
    unfold componentEntry
    rw [List.take_length]
    rfl
  dsimp only
  rw [finish, finish]
  exact NormalizedSim.hadamards h R.work.qubits

theorem exactPrefix_succ (cuts : P.ExactCuts R i) (shared : P.ExactShared R i)
    (replay : P.ExactReplay R i) (h : P.ExactPrefixSim R i) :
    P.ExactPrefixSim R (i + 1) := by
  have run : ∀ k : ℕ, k ≤ 11 → P.ExactComponentSim R i k := by
    intro k hk
    induction k with
    | zero => exact exactComponent_zero h
    | succ k ih => exact exactComponent_succ cuts shared hk (ih (Nat.le_of_succ_le hk))
  unfold ExactPrefixSim exactLowPrefix exactRefPrefix
  rw [prefixMask_succ, pulseFold_succ, pulseFold_succ, ← componentMask_readout P R i]
  exact replay (exactComponent_body (run 11 le_rfl))

theorem exactPrefix_full (h : P.ExactPrefixSim R R.sched.length) :
    P.ExactEntrySim R := by
  unfold ExactPrefixSim exactLowPrefix exactRefPrefix at h
  rw [prefixMask_full, lowPulse_full, originalPulse_full] at h
  exact h

theorem exactEntrySim_of_components (cuts : ∀ i < R.sched.length, P.ExactCuts R i)
    (shared : ∀ i < R.sched.length, P.ExactShared R i)
    (replay : ∀ i < R.sched.length, P.ExactReplay R i) : P.ExactEntrySim R := by
  have run : ∀ n : ℕ, n ≤ R.sched.length → P.ExactPrefixSim R n := by
    intro n hn
    induction n with
    | zero => exact exactPrefix_zero P R
    | succ i ih =>
      exact exactPrefix_succ (cuts i hn) (shared i hn) (replay i hn) (ih (Nat.le_of_succ_le hn))
  exact exactPrefix_full (run R.sched.length le_rfl)

#print axioms exactSeed_support
#print axioms exactPrefix_zero
#print axioms exactComponent_zero
#print axioms exactComponent_cut
#print axioms exactComponent_succ
#print axioms exactComponent_body
#print axioms exactPrefix_succ
#print axioms exactPrefix_full
#print axioms exactEntrySim_of_components

end Shor.VE2.Native.Installed
