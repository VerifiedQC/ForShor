import ForShor.Extensions.VE2.Windowed.ComponentSteps

namespace Shor.VE2.Native.Installed

open Shor W1

variable {P : Installed} {R : RunLayout} {i j : ℕ}

theorem component_cut_step {p : NProg} {g : LowGate} (hc : CutAt P R i j p g)
    (terms : CutTerms p g (referenceEntry R i j)) (h : P.ComponentSim R i j) :
    P.ComponentSim R i (j + 1) := by
  have low : (P.window (P.retime R) i).comps[j]? = some (.native p R.iface) := by
    cases hc <;> rfl
  have privateBit : (j == 1 || j == 4 || j == 9) = true := by
    cases hc <;> rfl
  obtain ⟨amp, sim, norm⟩ := h
  obtain ⟨wires, summary, price, site⟩ := (installed_cut hc sim terms).2.1
  unfold ComponentSim rawEntry referenceEntry
  rw [componentMask_succ low, privateBit, componentEntry_succ low, componentEntry_succ site]
  exact NormalizedSim.cut ⟨amp, sim, norm⟩ terms

#print axioms component_cut_step

theorem component_step (cuts : P.ComponentCuts R i) (shared : P.SharedComponents R i)
    (hj : j < 11) (h : P.ComponentSim R i j) : P.ComponentSim R i (j + 1) := by
  rcases component_cases P R i hj with ⟨p, g, hc⟩ | ⟨bit, p, q, a, b, low, ref⟩
  · exact component_cut_step hc (cuts hc) h
  · unfold ComponentSim rawEntry referenceEntry
    rw [componentMask_succ low, bit, componentEntry_succ low, componentEntry_succ ref]
    exact shared j p q a b low ref h

#print axioms component_step

theorem component_start (h : P.PrefixSim R i) : P.ComponentSim R i 0 := by
  have start (w : NWindow) (Ψ : MState Model.qs) :
      componentEntry w 0 Ψ = w.pre.toX.eval Ψ := by
    change (MLowGateX.unitary LowGate.id).eval (w.pre.toX.eval Ψ) = w.pre.toX.eval Ψ
    exact funext fun r => LowerGateClass.evalL_id (w.pre.toX.eval Ψ r)
  have emptyMask : P.componentMask R i 0 = P.prefixMask R i := by
    simp [componentMask]
  unfold ComponentSim rawEntry referenceEntry
  rw [emptyMask, start, start]
  exact NormalizedSim.hadamards h ((R.A (R.sched.getD i 0)).qubits ++ R.work.qubits)

#print axioms component_start

theorem component_body (h : P.ComponentSim R i 11) :
    let w := P.window (P.retime R) i
    NormalizedSim (P.componentMask R i w.comps.length)
      (w.bodyX.eval (P.lowPrefix R i)) ((R.window i).bodyX.eval (originalPrefix R i)) := by
  have finish (w : NWindow) (Ψ : MState Model.qs) :
      w.bodyX.eval Ψ = w.post.toX.eval (componentEntry w w.comps.length Ψ) := by
    unfold componentEntry
    rw [List.take_length]
    rfl
  dsimp only
  rw [finish, finish]
  exact NormalizedSim.hadamards h R.work.qubits

#print axioms component_body

theorem componentMask_readout (P : Installed) (R : RunLayout) (i : ℕ) :
    let w := P.window (P.retime R) i
    P.componentMask R i w.comps.length ++ List.replicate w.readout.numMeas false =
      P.prefixMask R i ++ P.windowMask R i := by
  simp only [componentMask, windowMask, List.take_length, List.append_assoc]
  apply congrArg (fun xs : List Bool => P.prefixMask R i ++ xs)
  apply congrArg (fun xs : List Bool => xs ++ List.replicate (P.window (P.retime R) i).readout.numMeas false)
  apply congrArg (fun fn : NComp × ℕ → List Bool => List.flatMap fn (P.window (P.retime R) i).comps.zipIdx)
  funext x
  rcases x with ⟨c, _⟩
  cases c <;> rfl

#print axioms componentMask_readout

theorem windowTransform_of_components (cuts : P.ComponentCuts R i)
    (shared : P.SharedComponents R i) (replay : P.ReplayStep R i) :
    P.WindowTransform R i := by
  intro amp sim norm
  have run : ∀ k : ℕ, k ≤ 11 → P.ComponentSim R i k := by
    intro k hk
    induction k with
    | zero => exact component_start ⟨amp, sim, norm⟩
    | succ k ih => exact component_step cuts shared hk (ih (Nat.le_of_succ_le hk))
  change NormalizedSim (P.prefixMask R i ++ P.windowMask R i)
    ((P.lowPulse R i).eval (P.lowPrefix R i)) ((originalPulse R i).eval (originalPrefix R i))
  rw [← componentMask_readout P R i]
  exact replay (component_body (run 11 le_rfl))

#print axioms windowTransform_of_components

end Shor.VE2.Native.Installed
