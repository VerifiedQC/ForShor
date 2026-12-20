import ForShor.Extensions.VE2.LoweredSim
import ForShor.Extensions.VE2.Windowed.SpliceDefs
import ForShor.Extensions.VE2.Windowed.SpanLive

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Installed

open GeneralLeaf
open scoped Classical
noncomputable section

/-- One finite expansion per original record. The same complex coefficients
must reconstruct the actual site output, including its phase. A zero branch
can use a single zero coefficient. -/
def CutTerms (p : NProg) (g : LowGate) (Φ : MState Model.qs) : Prop :=
  ∀ y : Record, ∃ (n : ℕ) (a : ℕ → ℂ) (φ χ : ℕ → Model.qs.State),
    0 < n ∧
    (∀ j < n, MeasuredAction p (φ j) (χ j)) ∧
    Φ y = ∑ j ∈ Finset.range n, a j • φ j ∧
    LowerGateClass.evalL (qs := Model.qs) g (Φ y) =
      ∑ j ∈ Finset.range n, a j • χ j

variable {p : NProg} {g : LowGate} {K : ℕ} {π : List Bool}
  {amp : Record → ℂ} {Ψ Φ : MState Model.qs}

theorem CutTerms.action (terms : CutTerms p g Φ) (y : Record) :
    MeasuredAction p (Φ y) (LowerGateClass.evalL (qs := Model.qs) g (Φ y)) := by
  obtain ⟨n, a, φ, χ, hn, term, input, output⟩ := terms y
  rw [output, input]
  exact measuredAction_linear hn a φ χ term

#print axioms CutTerms.action

/-- The current prefix relation transports legality to the installed input.
Only the new measurements are private; K and the earlier mask are retained. -/
theorem sim_cut (before : Sim K π amp Ψ Φ) (terms : CutTerms p g Φ) :
    (∀ x, AndOK p (Ψ x)) ∧
    Sim K (π ++ List.replicate p.numMeas true)
      (fun x => amp (x.take (K + π.length)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas)
      (p.toX.eval Ψ) (fun y => LowerGateClass.evalL (qs := Model.qs) g (Φ y)) := by
  have hok : ∀ y, AndOK p (Φ y) := fun y => (terms.action y).2.1
  constructor
  · intro x
    by_cases hx : x.length = K + π.length
    · rw [before.rel x hx]
      exact andOK_smul p _ (hok _)
    · rw [before.low x hx, show (0 : Model.qs.State) = (0 : ℂ) • Φ [] by rw [zero_smul]]
      exact andOK_smul p 0 (hok [])
  · exact Sim.pure before p (terms.action []).1 (LowerGateClass.evalL (qs := Model.qs) g)
      (MGate.lowGate_evalL_zero_state g) (fun y => (terms.action y).2.2.2.1) hok

#print axioms sim_cut

/-- Zero-based positions in the two component lists of the same window. -/
inductive CutAt (P : Installed) (R : RunLayout) (i : ℕ) : ℕ → NProg → LowGate → Prop
  | first : CutAt P R i 1 (P.u1 i) (R.site1 i)
  | second : CutAt P R i 4 (P.u2 i) (R.site2 i)
  | fifth : CutAt P R i 9 (P.u5 i) (R.site5 i)

theorem installed_cut {P : Installed} {R : RunLayout} {i pos : ℕ}
    (atSite : CutAt P R i pos p g) (before : Sim K π amp Ψ Φ)
    (terms : CutTerms p g Φ) :
    (P.window R i).comps[pos]? = some (.native p R.iface) ∧
    (∃ wires summary price,
      (R.window i).comps[pos]? = some (.site g wires summary price)) ∧
    (∀ y, MeasuredAction p (Φ y) (LowerGateClass.evalL (qs := Model.qs) g (Φ y))) ∧
    (∀ x, AndOK p (Ψ x)) ∧
    Sim K (π ++ List.replicate p.numMeas true)
      (fun x => amp (x.take (K + π.length)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas)
      (p.toX.eval Ψ) (fun y => LowerGateClass.evalL (qs := Model.qs) g (Φ y)) := by
  refine ⟨?_, ?_, terms.action, sim_cut before terms⟩
  · cases atSite <;> rfl
  · cases atSite
    · exact ⟨(R.data.qubits ++ R.L1 ++ R.work.qubits ++ R.cat.qubits).toFinset,
        RunLayout.siteS1, RunLayout.siteT1, rfl⟩
    · exact ⟨(R.work.qubits ++ R.dc ++ R.cat.qubits).toFinset,
        RunLayout.siteS2, RunLayout.siteT2, rfl⟩
    · exact ⟨(R.dc ++ R.L5 ++ R.work.qubits ++ R.cat.qubits).toFinset,
        RunLayout.siteS5, RunLayout.siteT5, rfl⟩

#print axioms installed_cut

end
end Shor.VE2.Native.Installed
