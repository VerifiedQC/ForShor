import ForShor.Extensions.VE2.Windowed.ComponentDefs

namespace Shor.VE2.Native.Installed

open Shor W1

theorem NormalizedSim.hadamards {π : List Bool} {Ψ Φ : MState Model.qs}
    (h : NormalizedSim π Ψ Φ) (qs : List ℕ) :
    NormalizedSim π ((NProg.toX (qs.map NOp.h)).eval Ψ) ((NProg.toX (qs.map NOp.h)).eval Φ) := by
  have unitary {A B : MState Model.qs} (s : NormalizedSim π A B) (g : LowGate) :
      NormalizedSim π ((MLowGateX.unitary g).eval A) ((MLowGateX.unitary g).eval B) := by
    obtain ⟨amp, sim, norm⟩ := s
    exact ⟨amp, Sim.map sim (LowerGateClass.evalL g) (LowerGateClass.evalL g)
      (MGate.lowGate_evalL_zero_state g) (MGate.lowGate_evalL_zero_state g)
      (LowerGateClass.evalL_smul g) (fun _ => rfl), norm⟩
  induction qs generalizing Ψ Φ with
  | nil => exact unitary h LowGate.id
  | cons q qs ih => exact ih (unitary h (LowGate.H q))

#print axioms NormalizedSim.hadamards

theorem NormalizedSim.cut {π : List Bool} {Ψ Φ : MState Model.qs}
    {p : NProg} {g : LowGate} (h : NormalizedSim π Ψ Φ) (t : CutTerms p g Φ) :
    NormalizedSim (π ++ List.replicate p.numMeas true)
      (p.toX.eval Ψ) ((MLowGateX.unitary g).eval Φ) := by
  obtain ⟨amp, sim, norm⟩ := h
  exact ⟨_, (sim_cut sim t).2, FiberNorm.pure norm p.numMeas⟩

#print axioms NormalizedSim.cut

theorem componentEntry_succ {w : NWindow} {j : ℕ} {c : NComp}
    (hc : w.comps[j]? = some c) (Ψ : MState Model.qs) :
    componentEntry w (j + 1) Ψ = c.toX.eval (componentEntry w j Ψ) := by
  have walk (cs : List NComp) (A : MState Model.qs) :
      ((cs.map NComp.toX).foldr MLowGateX.seq (.unitary LowGate.id)).eval A =
        cs.foldl (fun state d => d.toX.eval state) A := by
    induction cs generalizing A with
    | nil => simp [MLowGateX.eval, LowerGateClass.evalL_id]
    | cons d ds ih => exact ih _
  unfold componentEntry
  rw [List.take_add_one, hc, Option.toList_some, walk, walk, List.foldl_append]
  rfl

#print axioms componentEntry_succ

variable {P : Installed} {R : RunLayout} {i j : ℕ}

theorem componentMask_succ {p : NProg} {a : Finset ℕ}
    (hc : (P.window (P.retime R) i).comps[j]? = some (.native p a)) :
    P.componentMask R i (j + 1) = P.componentMask R i j ++
      List.replicate p.numMeas (j == 1 || j == 4 || j == 9) := by
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hc
  simp only [componentMask, List.take_succ_eq_append_getElem hj, he,
    List.zipIdx_append, List.length_take, Nat.min_eq_left hj.le, Nat.zero_add,
    Nat.add_zero, List.flatMap_append, List.append_assoc]
  <;> simp

#print axioms componentMask_succ

theorem component_cases (P : Installed) (R : RunLayout) (i : ℕ) (hj : j < 11) :
    (∃ p g, CutAt P R i j p g) ∨
    ((j == 1 || j == 4 || j == 9) = false ∧
      ∃ p q a b, (P.window (P.retime R) i).comps[j]? = some (.native p a) ∧
        (R.window i).comps[j]? = some (.native q b)) := by
  interval_cases j <;> first
    | exact Or.inl ⟨_, _, CutAt.first⟩
    | exact Or.inl ⟨_, _, CutAt.second⟩
    | exact Or.inl ⟨_, _, CutAt.fifth⟩
    | exact Or.inr ⟨rfl, _, _, _, _, rfl, rfl⟩

#print axioms component_cases

end Shor.VE2.Native.Installed
