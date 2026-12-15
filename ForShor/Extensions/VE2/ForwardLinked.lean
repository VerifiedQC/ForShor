import ForShor.Extensions.VE2.ForwardWindow
import ForShor.Extensions.VE2.ForwardSelected
import ForShor.Extensions.VE2.LoweredLayout

namespace Shor.VE2.Native.Forward

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- The counted native prefix at the entrance of window `i`, before its
Hadamards. This uses `prepP.toX`, not a substituted exact catalyst. -/
noncomputable def incoming (R : RunLayout) (i : ℕ) (φ : qs.State) : MState qs :=
  (((List.range i).map (fun j => (R.window j).toX)).foldr MLowGateX.seq (.unitary LowGate.id)).eval
    (R.prepP.toX.eval (MState.init φ))

/-- Integration interface for the Q1 loop. Only window-entrance simulation
is required here; the measured interior leases follow from `window_entries`. -/
def AtWindow {η : ℝ} (R : RunLayout) (s : Setup η) (i : ℕ) (φ : qs.State) : Prop :=
  ∃ (K : ℕ) (π : List Bool) (amp : Record → ℂ) (Φ : MState qs) (H : WinHyp (qs := qs) R i s K π),
    CleanInv H ∧ Sim K π amp (incoming R i φ) Φ ∧ FiberNorm K π amp ∧ ∀ r, H.I 0 (Φ r)

theorem linked {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} (h : R.Linked S) (φ : qs.State)
    (steps : ∀ i < R.sched.length, AtWindow R (S i) i φ) : run R.run (MState.init φ) := by
  apply selected h.shape h.slots
  intro i hi
  obtain ⟨_,_,_,_,H,hz,hs,hn,ha⟩ := steps i hi
  exact window_entries H hz hs hn ha

end Shor.VE2.Native.Forward

#check @Shor.VE2.Native.Forward.linked
#print axioms Shor.VE2.Native.Forward.linked
